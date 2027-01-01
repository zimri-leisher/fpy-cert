# Builds the vellvm modules this project depends on, then this project.

VELLVM_SRC := vellvm/src

# Vellvm modules to build, relative to $(VELLVM_SRC). Add e.g. rocq/Semantics.vo
# here before importing Vellvm.Semantics.
VELLVM_TARGETS := rocq/Syntax.vo \
                  rocq/Semantics.vo \
                  rocq/Semantics/Implementations/ParamsV.vo \
                  rocq/Semantics/Implementations/IPtrInfinite.vo \
                  rocq/Theory/Equational.vo

# vellvm is a submodule at an upstream commit. This patch adds to it the event for a call
# to a function of the host (HostCall).
VELLVM_PATCH := patches/vellvm-host-call.patch

.PHONY: all vellvm fpyc clean

all: vellvm Makefile.rocq src/FpyGrammar.v
	$(MAKE) --no-print-directory -f Makefile.rocq

# Applies the patch unless it is already applied
vellvm:
	git -C vellvm apply --reverse --check ../$(VELLVM_PATCH) 2>/dev/null || git -C vellvm apply ../$(VELLVM_PATCH)
	$(MAKE) --no-print-directory -C $(VELLVM_SRC) RocqMakefile
	$(MAKE) --no-print-directory -C $(VELLVM_SRC) -f RocqMakefile $(VELLVM_TARGETS)

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

# The parser. Needs the opam packages menhir and coq-menhirlib, at the same version.
src/FpyGrammar.v: src/FpyGrammar.vy
	menhir --rocq $<

# The standalone compiler, ./fpyc: src/Compiler.v extracted to OCaml. Needs dune.
fpyc: vellvm Makefile.rocq src/FpyGrammar.v
	$(MAKE) --no-print-directory -f Makefile.rocq extraction/Extract.vo
	dune build --root extraction ./fpyc.exe
	cp -f extraction/_build/default/fpyc.exe fpyc

# A sequence for WasmSequencer: X.wasm from X.ll, which ./fpyc writes. The module imports
# fprime_v1.panic and fprime_v1.tlm and exports main; nothing else is linked in. Needs llc and
# a wasm-ld which has --page-size, such as WASM_LD="python -m ziglang wasm-ld".
WASM_LD ?= wasm-ld

%.wasm: %.ll
	llc -mtriple=wasm32-unknown-unknown -mcpu=mvp -filetype=obj $< -o $*.o
	$(WASM_LD) --no-entry --export=main --page-size=1 -zstack-size=4096 --stack-first $*.o -o $@

# Cleans this project only; vellvm's build is left alone.
clean:
	if [ -f Makefile.rocq ]; then $(MAKE) --no-print-directory -f Makefile.rocq clean; fi
	rm -f Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d src/FpyGrammar.v fpyc
	rm -rf extraction/ocaml extraction/_build
