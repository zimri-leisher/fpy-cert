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

Lemma fits_mono : forall w w' z, (w <= w')%positive -> fits w z -> fits w' z.
Proof.
    unfold fits. intros * Hw H.
    assert (2 ^ (Z.pos w - 1) <= 2 ^ (Z.pos w' - 1)) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma fits_add : forall w1 w2 z1 z2, fits w1 z1 -> fits w2 z2 -> fits (Pos.max w1 w2 + 1) (z1 + z2).
Proof.
    intros * H1 H2.
    apply (fits_mono _ (Pos.max w1 w2)) in H1; [| lia]. apply (fits_mono _ (Pos.max w1 w2)) in H2; [| lia].
    unfold fits in *. set (w := Pos.max w1 w2) in *.
    replace (Z.pos (w + 1) - 1) with (1 + (Z.pos w - 1)) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
Qed.

Lemma fits_int_width : forall z, fits (int_width z) z.
Proof.
    intros. unfold fits, int_width.
    assert (H : forall a, 0 < a -> a <= 2 ^ (Z.pos (Z.to_pos (1 + Z.log2_up a)) - 1)).
    { intros a Ha. pose proof (Z.log2_up_nonneg a). rewrite Z2Pos.id by lia.
      replace (1 + Z.log2_up a - 1) with (Z.log2_up a) by lia. apply Z.log2_log2_up_spec. exact Ha. }
    destruct (Z.ltb_spec z 0).
    - specialize (H (- z) ltac:(lia)). lia.
    - specialize (H (z + 1) ltac:(lia)). lia.
Qed.

(** Truncating only looks at the low bits, so it doesn't matter if the operand is signed. *)
Lemma repr_unsigned_signed : forall w w' (x : @bit_int w), (w' <= w)%positive ->
    @Integers.repr w' (Integers.unsigned x) = Integers.repr (Integers.signed x).
Proof.
    intros * Hw. apply eqm_samerepr. unfold eqm.
    apply (eqmod_divides (@Integers.modulus w)).
    - apply eqmod_sym. apply eqm_signed_unsigned.
    - rewrite !modulus_def, !two_power_pos_equiv.
      exists (2 ^ (Z.pos w - Z.pos w')). rewrite <- Z.pow_add_r by lia. f_equal. lia.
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

Lemma eval_eq : forall w (x y : @Integers.bit_int w),
    eval_icmp false LLVMAst.Eq (dvI w x) (dvI w y) = raise_ret (dvB (Integers.signed x =? Integers.signed y)).
Proof.
    intros. cbn. same_width w. rewrite Integers.eq_signed. unfold dvB.
    destruct (Z.eqb_spec (Integers.signed x) (Integers.signed y));
      match goal with |- context [if ?b then true else false] => destruct b end; try lia; reflexivity.
Qed.

Lemma eval_eq_bool : forall a b, eval_icmp false LLVMAst.Eq (dvB a) (dvB b) = raise_ret (dvB (Bool.eqb a b)).
Proof.
    intros a b. unfold dvB at 1 2.
    destruct a, b; cbv iota; rewrite eval_eq; f_equal; f_equal; vm_compute; reflexivity.
Qed.

Lemma eval_sext : forall w w' (x : @Integers.bit_int w), (w < w')%positive ->
    convert_pure Sext (DTYPE_I w) (dvI w x) (DTYPE_I w') = raise_ret (dvI w' (Integers.repr (Integers.signed x))).
Proof.
    intros * H. apply Pos.ltb_lt in H. cbn. unfold convert_pure_base. rewrite Pos.eqb_refl, H. reflexivity.
Qed.

Lemma eval_trunc : forall w w' (x : @Integers.bit_int w), (w' < w)%positive ->
    convert_pure (Trunc false false) (DTYPE_I w) (dvI w x) (DTYPE_I w') = raise_ret (dvI w' (Integers.repr (Integers.signed x))).
Proof.
    intros * H. rewrite <- repr_unsigned_signed by lia. apply Pos.ltb_lt in H.
    cbn. unfold convert_pure_base. rewrite Pos.eqb_refl, H. reflexivity.
Qed.

Lemma eval_sitofp : forall (x : @Integers.bit_int 64),
    convert_pure Sitofp (DTYPE_I 64) (dvI 64 x) (DTYPE_FP FP_double) = raise_ret (dvD (f64_of_Z (Integers.signed x))).
Proof.
    Local Transparent Float.of_long.
    intros. cbn. rewrite Integers.repr_signed. unfold Float.of_long, f64_of_Z.
    repeat f_equal; apply UIP_dec; decide equality.
Qed.

Lemma eval_fptosi : forall w f z, ZofB 53 1024 f = Some z -> fits w z ->
    convert_pure Fptosi (DTYPE_FP FP_double) (dvD f) (DTYPE_I w) = raise_ret (dvI w (Integers.repr z)).
Proof.
    intros * Hf Hz. cbn. unfold convert_pure_base, ZofB_range. rewrite Hf.
    unfold Integers.min_signed, Integers.max_signed. rewrite half_modulus_pow. unfold fits in Hz.
    rewrite !(proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

(* Out of range, the conversion is poison. Either way it doesn't raise anything. *)
Lemma eval_fptosi_any : forall w f, exists d,
    convert_pure Fptosi (DTYPE_FP FP_double) (dvD f) (DTYPE_I w) = raise_ret d /\
    (d = DVALUE_Base DVALUE_Poison \/ exists x, d = dvI w x).
Proof.
    intros. cbn. unfold convert_pure_base. destruct (ZofB_range _ _ _ _ _); eexists; split; eauto; reflexivity.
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
