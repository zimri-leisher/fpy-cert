(** The type checker [type_of] agrees with the typing relation [syn_typed]:
    it is sound (every type it returns is derivable) and complete (every
    derivable type is the one it returns).

    Neither proof depends on what [bin_op_result_type] computes. *)

From FpyCert Require Import Syntax State SyntacticTyping.

Theorem type_of_sound : forall ctx term ty,
    type_of ctx term = Some ty -> syn_typed ctx term ty.
Proof.
    intros ctx term.
    induction term as [| | | | | op lhs IHlhs rhs IHrhs | i | cast_ty tm _];
        intros ty H; cbn in H;
        try (injection H as <-; constructor).
    - destruct (type_of ctx lhs) as [lhs_ty |]; [| discriminate].
      destruct (type_of ctx rhs) as [rhs_ty |]; [| discriminate].
      exact (ST_BinOp ctx op lhs rhs lhs_ty rhs_ty ty
                (IHlhs _ eq_refl) (IHrhs _ eq_refl) H).
    - constructor. exact H.
Qed.

Theorem type_of_complete : forall ctx term ty,
    syn_typed ctx term ty -> type_of ctx term = Some ty.
Proof.
    intros ctx term ty H.
    induction H as [| | | | | | op lhs rhs lhs_ty rhs_ty ty _ IHlhs _ IHrhs Hop |];
        cbn; try reflexivity.
    - assumption.
    - rewrite IHlhs, IHrhs. exact Hop.
Qed.
