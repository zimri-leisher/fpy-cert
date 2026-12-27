(** What the LLVM operations used by [EmitLLVM] compute, in terms of the
    integers and floats that the registers represent. *)

From Stdlib Require Import ZArith Bool Lia Eqdep_dec.
From Flocq Require Import IEEE754.Binary.
From Vellvm Require Import Floats IEEE754_extra Integers Syntax Semantics Semantics.VellvmFloats Semantics.Operations.Conversion Params.
From FpyCert Require Import VellvmRun Syntax Denote EmitLLVM EmitFloats.

Local Open Scope Z_scope.

#[local] Existing Instance VellvmRun.Pa.

Notation dvI w x := (DVALUE_Base (DVALUE_I w x)).
Notation dvD f := (DVALUE_Base (DVALUE_Double f)).

(** ** Integers of any width *)

Lemma half_modulus_pow : forall w, @Integers.half_modulus w = 2 ^ (Zpos w - 1).
Proof.
    intros. rewrite half_modulus_def, modulus_def, two_power_pos_equiv.
    replace (Z.pos w) with (1 + (Z.pos w - 1)) at 1 by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. rewrite Z.mul_comm, Z.div_mul; lia.
Qed.

(* The integers which fit in w bits *)
Definition fits (w : positive) (z : Z) : Prop := - 2 ^ (Zpos w - 1) <= z < 2 ^ (Zpos w - 1).

Lemma signed_fits : forall w (x : @bit_int w), fits w (Integers.signed x).
Proof.
    intros. pose proof (signed_range x) as H. unfold min_signed, max_signed in H.
    rewrite half_modulus_pow in H. unfold fits. lia.
Qed.

Lemma signed_repr_fits : forall w z, fits w z -> Integers.signed (@Integers.repr w z) = z.
Proof.
    intros * H. apply signed_repr. unfold min_signed, max_signed. rewrite half_modulus_pow. unfold fits in H. lia.
Qed.

(** ** Operations *)

(* The width check of a binary operation *)
Ltac same_width w :=
    destruct (Pos.eq_dec w w) as [E |]; [| contradiction];
    rewrite (UIP_dec Pos.eq_dec E eq_refl); cbn.

Lemma eval_add : forall w (x y : @Integers.bit_int w),
    eval_iop (LLVMAst.Add false false) (dvI w x) (dvI w y) = raise_ret (dvI w (Integers.add x y)).
Proof. intros. cbn. unfold eval_iop_integer_base. same_width w. reflexivity. Qed.

Lemma int_eq : forall w (x y : @Integers.bit_int w), Integers.eq x y = true -> x = y.
Proof. intros * H. pose proof (Integers.eq_spec x y) as E. rewrite H in E. exact E. Qed.

Lemma eval_and_w : forall w (x y : @Integers.bit_int w),
    eval_iop And (dvI w x) (dvI w y) = raise_ret (dvI w (Integers.and x y)).
Proof. intros. cbn. unfold eval_iop_integer_base. same_width w. reflexivity. Qed.

Lemma eval_and : forall a b, eval_iop And (dvB a) (dvB b) = raise_ret (dvB (a && b)).
Proof.
    intros a b. unfold dvB at 1 2.
    destruct a, b; cbv iota; rewrite eval_and_w; unfold dvB; cbv [andb];
      repeat f_equal; apply int_eq; vm_compute; reflexivity.
Qed.

Lemma eval_slt : forall w (x y : @Integers.bit_int w),
    eval_icmp false Slt (dvI w x) (dvI w y) = raise_ret (dvB (Integers.signed x <? Integers.signed y)).
Proof.
    intros. cbn. same_width w. unfold Integers.lt, dvB.
    destruct (Z.ltb_spec (Integers.signed x) (Integers.signed y));
      match goal with |- context [if ?b then true else false] => destruct b end; try lia; reflexivity.
Qed.

Lemma eval_sge : forall w (x y : @Integers.bit_int w),
    eval_icmp false Sge (dvI w x) (dvI w y) = raise_ret (dvB (Integers.signed y <=? Integers.signed x)).
Proof.
    intros. cbn. same_width w. unfold Integers.lt, dvB.
    destruct (Rocqlib.zlt (Integers.signed x) (Integers.signed y));
      destruct (Z.leb_spec (Integers.signed y) (Integers.signed x)); try lia; reflexivity.
Qed.

Lemma eval_uge : forall w (x y : @Integers.bit_int w),
    eval_icmp false Uge (dvI w x) (dvI w y) = raise_ret (dvB (Integers.unsigned y <=? Integers.unsigned x)).
Proof.
    intros. cbn. same_width w. unfold Integers.ltu, dvB.
    destruct (Rocqlib.zlt (Integers.unsigned x) (Integers.unsigned y));
      destruct (Z.leb_spec (Integers.unsigned y) (Integers.unsigned x)); try lia; reflexivity.
Qed.

Lemma eval_eq : forall w (x y : @Integers.bit_int w),
    eval_icmp false LLVMAst.Eq (dvI w x) (dvI w y) = raise_ret (dvB (Integers.signed x =? Integers.signed y)).
Proof.
    intros. cbn. same_width w. rewrite Integers.eq_signed. unfold dvB.
    destruct (Z.eqb_spec (Integers.signed x) (Integers.signed y));
      match goal with |- context [if ?b then true else false] => destruct b end; try lia; reflexivity.
Qed.

Lemma eval_eq_int : forall s (x y : @Integers.bit_int 64),
    eval_icmp false LLVMAst.Eq (dvI 64 x) (dvI 64 y) = raise_ret (dvB (int_val s x =? int_val s y)).
Proof.
    intros [] x y; [apply eval_eq |]. rewrite eval_eq. do 2 f_equal. cbn [int_val].
    pose proof (Integers.eq_signed x y) as E. unfold Integers.eq in E.
    destruct (Rocqlib.zeq (Integers.unsigned x) (Integers.unsigned y)),
      (Rocqlib.zeq (Integers.signed x) (Integers.signed y)); try discriminate;
      rewrite ?(proj2 (Z.eqb_eq _ _)), ?(proj2 (Z.eqb_neq _ _)) by assumption; reflexivity.
Qed.

Lemma eval_eq_bool : forall a b, eval_icmp false LLVMAst.Eq (dvB a) (dvB b) = raise_ret (dvB (Bool.eqb a b)).
Proof.
    intros a b. unfold dvB at 1 2.
    destruct a, b; cbv iota; rewrite eval_eq; f_equal; f_equal; vm_compute; reflexivity.
Qed.

Lemma eval_int_to_f64 : forall s (x : @Integers.bit_int 64),
    convert_pure (conv_int_to_f64 s) (DTYPE_I 64) (dvI 64 x) (DTYPE_FP FP_double) = raise_ret (dvD (f64_of_Z (int_val s x))).
Proof.
    Local Transparent Float.of_long Float.of_longu.
    intros [] x; cbn; rewrite ?Integers.repr_signed, ?Integers.repr_unsigned;
      unfold Float.of_long, Float.of_longu, f64_of_Z;
      repeat f_equal; apply UIP_dec; decide equality.
Qed.

Lemma eval_f64_to_int : forall s f z, ZofB 53 1024 f = Some z -> int_min s <= z < int_end s ->
    convert_pure (conv_f64_to_int s) (DTYPE_FP FP_double) (dvD f) (DTYPE_I 64) = raise_ret (dvI 64 (Integers.repr z)).
Proof.
    intros [] * Hf Hz; cbn [int_min int_end] in Hz; cbn; unfold convert_pure_base, ZofB_range; rewrite Hf.
    - change (@Integers.min_signed 64) with (- 2 ^ 63). change (@Integers.max_signed 64) with (2 ^ 63 - 1).
      rewrite !(proj2 (Z.leb_le _ _)) by lia. reflexivity.
    - change (@Integers.max_unsigned 64) with (2 ^ 64 - 1).
      rewrite !(proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

(* Out of range, the conversion is poison. Either way it doesn't raise anything. *)
Lemma eval_f64_to_int_any : forall s f, exists d,
    convert_pure (conv_f64_to_int s) (DTYPE_FP FP_double) (dvD f) (DTYPE_I 64) = raise_ret d /\
    (d = DVALUE_Base DVALUE_Poison \/ exists x, d = dvI 64 x).
Proof.
    intros [] f; cbn; unfold convert_pure_base; destruct (ZofB_range _ _ _ _ _); eexists; split; eauto; reflexivity.
Qed.

Lemma eval_fadd : forall f1 f2,
    eval_fop FAdd (dvD f1) (dvD f2) = raise_ret (dvD (Bits.b64_plus FT_Rounding f1 f2)).
Proof. reflexivity. Qed.

(* The ordered comparisons are false on NaNs, and so are [Float.cmp]'s, except for [Cne] *)
Definition cmp_of_fcmp (op : fcmp) : option Integers.comparison :=
    match op with
    | FOeq => Some Integers.Ceq
    | FOgt => Some Integers.Cgt
    | FOge => Some Integers.Cge
    | FOlt => Some Integers.Clt
    | FOle => Some Integers.Cle
    | _ => None
    end.

Lemma cmp_unordered : forall c f1 f2, c <> Integers.Cne ->
    is_nan _ _ f1 = true \/ is_nan _ _ f2 = true -> Float.cmp c f1 f2 = false.
Proof.
    Local Transparent Float.cmp Float.compare.
    intros c f1 f2 Hc H. unfold Float.cmp, Float.compare, Bcompare.
    destruct f1, f2, c; try reflexivity; try contradiction; cbn in H; destruct H; discriminate.
Qed.

Lemma eval_fcmp_ordered : forall op c f1 f2, cmp_of_fcmp op = Some c ->
    eval_fcmp op (dvD f1) (dvD f2) = raise_ret (dvB (Float.cmp c f1 f2)).
Proof.
    intros * Hop.
    transitivity (raise_ret (dvB (ordered64 f1 f2 && Float.cmp c f1 f2)) : EOU dvalue).
    { destruct op; try discriminate; injection Hop as <-; reflexivity. }
    f_equal. f_equal.
    assert (E : (ordered64 f1 f2 && Float.cmp c f1 f2 = Float.cmp c f1 f2)%bool).
    { destruct (ordered64 f1 f2) eqn:Ho; [reflexivity |]. symmetry. apply cmp_unordered.
      - intros ->. destruct op; discriminate.
      - unfold ordered64, not_nan64 in Ho. apply andb_false_iff in Ho.
        rewrite !negb_false_iff in Ho. exact Ho. }
    exact E.
Qed.
