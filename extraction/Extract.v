(** Extracts the compiler to OCaml, into extraction/ocaml. [make fpyc] builds it. *)

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlString.
From FpyCert Require Compiler.

Extraction Language OCaml.

(* Rocq modules which would otherwise hide a module of OCaml's library *)
Extraction Blacklist String List Char Int Nat Bool Option.

Set Extraction Output Directory "extraction/ocaml".

Separate Extraction Compiler.compile.
