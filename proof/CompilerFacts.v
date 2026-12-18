(** What [compile] guarantees, from the theorems about the parser and the emitter. *)

From Stdlib Require Import String List.
From FpyCert Require Import Syntax State Denote FpyGrammar Lexer Parser ParserFacts.
From FpyCert Require Import EmitLLVM RelateFpyToLLVM EmitLLVMProof Compiler.

(** If [compile] succeeds, its output is the text of a module which does what the program
    does, where the program is a term that the grammar derives from the source's tokens.

    Not covered: that the lexer and [parse_channels] read the text as intended, and that
    LLVM reads the text of the module back as the same module. *)
Theorem compile_correct : forall channels source llvm,
    compile channels source = Compiled llvm ->
    exists ctx tokens t p,
        parse_channels channels = inr ctx /\
        lex source = inr tokens /\
        derives tokens t /\
        llvm = show_program p /\
        tree_rel ctx p (denote_term t) (denote_llvm p).
Proof.
    intros channels source llvm H. unfold compile in H.
    destruct (parse_channels channels) as [| ctx]; [discriminate |].
    destruct (parse source) as [| t] eqn:Hparse; [discriminate |].
    destruct (emit_program ctx t) as [| p] eqn:Hemit; [discriminate |].
    injection H as <-.
    destruct (parse_sound _ _ Hparse) as (tokens & Hlex & Hderives).
    exists ctx, tokens, t, p. repeat split; try assumption.
    apply emit_program_is_correct, Hemit.
Qed.
