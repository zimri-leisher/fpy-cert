# Builds the vellvm modules this project depends on, then this project.

VELLVM_SRC := vellvm/src

# Vellvm modules to build, relative to $(VELLVM_SRC). Add e.g. rocq/Semantics.vo
# here before importing Vellvm.Semantics.
VELLVM_TARGETS := rocq/Syntax.vo \
                  rocq/Semantics.vo \
                  rocq/Semantics/Implementations/ParamsV.vo \
                  rocq/Semantics/Implementations/IPtrInfinite.vo

.PHONY: all vellvm fpyc clean

all: vellvm Makefile.rocq src/FpyGrammar.v
	$(MAKE) --no-print-directory -f Makefile.rocq

vellvm:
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

# Cleans this project only; vellvm's build is left alone.
clean:
	if [ -f Makefile.rocq ]; then $(MAKE) --no-print-directory -f Makefile.rocq clean; fi
	rm -f Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d src/FpyGrammar.v fpyc
	rm -rf extraction/ocaml extraction/_build
