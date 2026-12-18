(** The emitter's floating point checks compute the same thing as the casts in [Denote].

    Everything here is about [Denote]'s cast functions and Vellvm's float
    library; nothing is about itrees or LLVM programs. *)

From Stdlib Require Import ZArith Bool Lia Reals Lra Eqdep_dec HexadecimalN.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Vellvm Require Import Floats IEEE754_extra Integers Syntax Semantics Semantics.VellvmFloats.
From FpyCert Require Import Syntax Denote EmitLLVM RelateFpyToLLVM.

Local Open Scope Z_scope.

(** The comparisons which the emitted code does. *)
Definition in_i64 (f : float) : bool :=
    Float.cmp Integers.Cge f (f64_of_Z (- 2 ^ 63)) && Float.cmp Integers.Clt f (f64_of_Z (2 ^ 63)).

Definition finite (f : float) : bool :=
    Float.cmp Integers.Cgt f (f64_inf true) && Float.cmp Integers.Clt f (f64_inf false).

(** Whether converting f to an integer and back gives f again. *)
Definition round_trips (f : float) : bool :=
    match ZofB 53 1024 f with
    | Some z => Float.cmp Integers.Ceq (f64_of_Z z) f
    | None => false
    end.

(** ** Helpers *)

(* Floats.v makes these opaque *)
Local Transparent Float.add Float.compare Float.cmp.

Lemma cmp_finite : forall c f g,
    is_finite _ _ f = true -> is_finite _ _ g = true ->
    Float.cmp c f g = cmp_of_comparison c (Some (Rcompare (B2R _ _ f) (B2R _ _ g))).
Proof.
    intros c f g Hf Hg. unfold Float.cmp, Float.compare.
    rewrite Bcompare_correct by assumption. reflexivity.
Qed.

Lemma cmp_nan : forall c f g, c <> Integers.Cne -> is_nan _ _ f = true -> Float.cmp c f g = false.
Proof.
    intros c f g Hc Hf. destruct f; try discriminate Hf.
    destruct c, g; try reflexivity; contradiction.
Qed.

Lemma cmp_eq_sym : forall f g, Float.cmp Integers.Ceq f g = Float.cmp Integers.Ceq g f.
Proof.
    intros f g. unfold Float.cmp, Float.compare. rewrite (Bcompare_swap _ _ g f).
    destruct (Bcompare 53 1024 g f) as [[]|]; reflexivity.
Qed.

Lemma cmp_lt_iff : forall f g,
    is_finite _ _ f = true -> is_finite _ _ g = true ->
    (Float.cmp Integers.Clt f g = true <-> (B2R _ _ f < B2R _ _ g)%R).
Proof.
    intros f g Hf Hg. rewrite cmp_finite by assumption.
    cbn [cmp_of_comparison]. destruct (Rcompare_spec (B2R _ _ f) (B2R _ _ g)); split; intros; trivial; try discriminate; lra.
Qed.

Lemma cmp_ge_iff : forall f g,
    is_finite _ _ f = true -> is_finite _ _ g = true ->
    (Float.cmp Integers.Cge f g = true <-> (B2R _ _ g <= B2R _ _ f)%R).
Proof.
    intros f g Hf Hg. rewrite cmp_finite by assumption.
    cbn [cmp_of_comparison]. destruct (Rcompare_spec (B2R _ _ f) (B2R _ _ g)); split; intros; trivial; try discriminate; lra.
Qed.

Lemma cmp_eq_iff : forall f g,
    is_finite _ _ f = true -> is_finite _ _ g = true ->
    (Float.cmp Integers.Ceq f g = true <-> B2R _ _ f = B2R _ _ g).
Proof.
    intros f g Hf Hg. rewrite cmp_finite by assumption.
    cbn [cmp_of_comparison]. destruct (Rcompare_spec (B2R _ _ f) (B2R _ _ g)); split; intros; trivial; try discriminate; lra.
Qed.

Lemma ZofB_finite : forall f, is_finite _ _ f = true -> ZofB 53 1024 f = Some (Ztrunc (B2R _ _ f)).
Proof.
    intros f Hf. rewrite ZofB_correct, Hf. reflexivity.
Qed.

Lemma ZofB_not_finite : forall f, is_finite _ _ f = false -> ZofB 53 1024 f = None.
Proof.
    intros f Hf. rewrite ZofB_correct, Hf. reflexivity.
Qed.

Lemma Ztrunc_ge : forall n x, (IZR n <= x)%R -> n <= Ztrunc x.
Proof.
    intros n x H. rewrite <- (Ztrunc_IZR n). apply Ztrunc_le, H.
Qed.

Lemma Ztrunc_le_IZR : forall n x, (x <= IZR n)%R -> Ztrunc x <= n.
Proof.
    intros n x H. rewrite <- (Ztrunc_IZR n). apply Ztrunc_le, H.
Qed.

Lemma Ztrunc_lt : forall n x, 0 < n -> (x < IZR n)%R -> Ztrunc x < n.
Proof.
    intros n x Hn H. destruct (Rle_or_lt 0 x) as [H0|H0].
    - rewrite Ztrunc_floor by assumption. apply lt_IZR.
      apply Rle_lt_trans with x; [apply Zfloor_lb | assumption].
    - apply Z.le_lt_trans with 0; [|assumption]. apply Ztrunc_le_IZR. lra.
Qed.

Lemma pow2_representable : forall p, 0 <= p <= 1023 ->
    B2R _ _ (f64_of_Z (2 ^ p)) = IZR (2 ^ p) /\ is_finite _ _ (f64_of_Z (2 ^ p)) = true.
Proof.
    intros p Hp. unfold f64_of_Z.
    destruct (BofZ_representable 53 1024 eq_refl eq_refl (2 ^ p)) as (A & B & _); [|now split].
    apply integer_representable_2p; [reflexivity | reflexivity | lia].
Qed.

Lemma opp_pow2_representable : forall p, 0 <= p <= 1023 ->
    B2R _ _ (f64_of_Z (- 2 ^ p)) = IZR (- 2 ^ p) /\ is_finite _ _ (f64_of_Z (- 2 ^ p)) = true.
Proof.
    intros p Hp. unfold f64_of_Z.
    destruct (BofZ_representable 53 1024 eq_refl eq_refl (- 2 ^ p)) as (A & B & _); [|now split].
    apply integer_representable_opp. apply integer_representable_2p; [reflexivity | reflexivity | lia].
Qed.

Lemma in_i64_true : forall f, in_i64 f = true ->
    is_finite _ _ f = true /\ (IZR (- 2 ^ 63) <= B2R _ _ f < IZR (2 ^ 63))%R.
Proof.
    intros f H. unfold in_i64 in H. apply andb_true_iff in H as [Hge Hlt].
    destruct (pow2_representable 63) as [P1 P2]; [lia|].
    destruct (opp_pow2_representable 63) as [N1 N2]; [lia|].
    assert (Hf : is_finite _ _ f = true).
    { clear P1 N1. revert Hge Hlt P2 N2.
      generalize (f64_of_Z (2 ^ 63)) as hi, (f64_of_Z (- 2 ^ 63)) as lo. intros.
      destruct f as [s|s|s m Hm|s m e He]; try reflexivity.
      - destruct s; [destruct lo as [?|?|? ? ?|[] ? ? ?] | destruct hi as [?|?|? ? ?|[] ? ? ?]]; discriminate.
      - destruct lo; discriminate. }
    split; [assumption|].
    rewrite <- P1, <- N1. split; [apply cmp_ge_iff | apply cmp_lt_iff]; assumption.
Qed.

Lemma in_i64_false : forall f, in_i64 f = false -> is_finite _ _ f = true ->
    (B2R _ _ f < IZR (- 2 ^ 63) \/ IZR (2 ^ 63) <= B2R _ _ f)%R.
Proof.
    intros f H Hf.
    destruct (pow2_representable 63) as [P1 P2]; [lia|].
    destruct (opp_pow2_representable 63) as [N1 N2]; [lia|].
    rewrite <- P1, <- N1.
    destruct (Rlt_or_le (B2R _ _ f) (B2R _ _ (f64_of_Z (- 2 ^ 63)))) as [?|Hge]; [now left|].
    destruct (Rlt_or_le (B2R _ _ f) (B2R _ _ (f64_of_Z (2 ^ 63)))) as [Hlt|?]; [|now right].
    apply cmp_ge_iff in Hge; [|assumption..]. apply cmp_lt_iff in Hlt; [|assumption..].
    unfold in_i64 in H. rewrite Hge, Hlt in H. discriminate H.
Qed.

Lemma finite_is_finite : forall f, finite f = is_finite _ _ f.
Proof.
    intros [[]|[]|s m Hm|[] m e He]; reflexivity.
Qed.

(** The mantissa has 53 bits, so there is nothing after the point in a double this large. *)
Lemma big_is_integer : forall f : float, (IZR (2 ^ 63) <= Rabs (B2R _ _ f))%R ->
    exists z, B2R _ _ f = IZR z.
Proof.
    intros f H. destruct (FLT_format_B2R 53 1024 eq_refl f) as [[m e] Hf Hm _].
    cbn [Fnum] in Hm. change (Zpower radix2 53) with (2 ^ 53) in Hm.
    destruct (Z_lt_le_dec e 0) as [He|He].
    - exfalso. rewrite Hf in H. unfold F2R in H. cbn [Fnum Fexp] in H.
      rewrite Rabs_mult, <- abs_IZR, (Rabs_pos_eq (bpow radix2 e)) in H by apply bpow_ge_0.
      assert (Hb : (bpow radix2 e <= 1)%R) by (apply (bpow_le radix2 e 0); lia).
      pose proof (bpow_ge_0 radix2 e) as Hb'.
      assert (Hm' : (IZR (Z.abs m) <= IZR (2 ^ 53))%R) by (apply IZR_le; lia).
      assert (H63 : (IZR (2 ^ 53) < IZR (2 ^ 63))%R) by (apply IZR_lt; reflexivity).
      assert (Hm0 : (0 <= IZR (Z.abs m))%R) by (apply IZR_le; lia).
      assert (IZR (Z.abs m) * bpow radix2 e <= IZR (Z.abs m) * 1)%R by (apply Rmult_le_compat_l; assumption).
      lra.
    - exists (m * 2 ^ e). rewrite Hf. unfold F2R. cbn [Fnum Fexp].
      rewrite mult_IZR. f_equal. symmetry. apply (IZR_Zpower radix2 e He).
Qed.

(** If a double is an integer, then converting it to an integer and back does not change it. *)
Lemma integer_round_trip : forall (f : float) z, B2R _ _ f = IZR z ->
    B2R _ _ (f64_of_Z z) = IZR z /\ is_finite _ _ (f64_of_Z z) = true.
Proof.
    intros f z Hz. unfold f64_of_Z.
    destruct (BofZ_representable 53 1024 eq_refl eq_refl z) as (A & B & _); [|now split].
    split.
    - pose proof (abs_B2R_le_emax_minus_prec 53 1024 eq_refl f) as B.
      rewrite <- !(IZR_Zpower radix2) in B by lia.
      rewrite <- minus_IZR, Hz, <- abs_IZR in B. apply le_IZR in B. exact B.
    - rewrite <- Hz. apply generic_format_B2R.
Qed.

Lemma int_to_i64_in_range : forall z, - 2 ^ 63 <= z <= 2 ^ 63 - 1 ->
    int_to_i64 z = Some (Integers.repr z).
Proof.
    intros z Hz. unfold int_to_i64.
    rewrite Integers.signed_repr, Z.eqb_refl; [reflexivity|].
    change (@Integers.min_signed 64) with (- 2 ^ 63).
    change (@Integers.max_signed 64) with (2 ^ 63 - 1). assumption.
Qed.

Lemma int_to_i64_out_of_range : forall z, z < - 2 ^ 63 \/ 2 ^ 63 - 1 < z -> int_to_i64 z = None.
Proof.
    intros z Hz. unfold int_to_i64.
    destruct (Z.eqb_spec (Integers.signed (@Integers.repr 64 z)) z) as [E|_]; [|reflexivity].
    pose proof (Integers.signed_range (@Integers.repr 64 z)) as R.
    change (@Integers.min_signed 64) with (- 2 ^ 63) in R.
    change (@Integers.max_signed 64) with (2 ^ 63 - 1) in R.
    rewrite E in R. lia.
Qed.

Lemma f64_to_int_round_trips : forall f,
    f64_to_int f = if round_trips f then ZofB 53 1024 f else None.
Proof.
    intros f. unfold f64_to_int, round_trips, f64_of_Z.
    destruct (ZofB 53 1024 f) as [z|]; [|reflexivity]. rewrite cmp_eq_sym. reflexivity.
Qed.

(** Converting an i64 to a double rounds it, but the bounds themselves are doubles. *)
Lemma i64_to_f64_bounds : forall z, - 2 ^ 63 <= z <= 2 ^ 63 - 1 ->
    is_finite _ _ (f64_of_Z z) = true /\
    (IZR (- 2 ^ 63) <= B2R _ _ (f64_of_Z z) <= IZR (2 ^ 63))%R.
Proof.
    intros z Hz. unfold f64_of_Z.
    destruct (BofZ_finite 53 1024 eq_refl eq_refl z) as (A & B & _).
    { transitivity (2 ^ 63); [lia|]. apply Z.leb_le. reflexivity. }
    split; [assumption|]. rewrite A.
    destruct (integer_representable_2p 53 1024 eq_refl eq_refl 63) as [_ G]; [lia|].
    assert (V : Valid_exp (SpecFloat.fexp 53 1024)) by (apply FLT_exp_valid; reflexivity).
    split.
    - apply round_ge_generic; [exact V | apply valid_rnd_N | | apply IZR_le; lia].
      rewrite opp_IZR. apply generic_format_opp, G.
    - apply round_le_generic; [exact V | apply valid_rnd_N | exact G | apply IZR_le; lia].
Qed.

(** ** Literals and NaNs *)

Lemma hex_round_trip : forall x : @Integers.bit_int 64,
    hexadecimal_uint_to_bit_int (N.to_hex_uint (Z.to_N (Integers.unsigned x))) = Some x.
Proof.
    intros x. pose proof (Integers.unsigned_range x) as R.
    assert (E : Z.of_hex_uint (N.to_hex_uint (Z.to_N (Integers.unsigned x))) = Integers.unsigned x).
    { change (Z.of_N (N.of_hex_uint (N.to_hex_uint (Z.to_N (Integers.unsigned x)))) = Integers.unsigned x).
      rewrite HexadecimalN.Unsigned.of_to. apply Z2N.id, R. }
    unfold hexadecimal_uint_to_bit_int.
    destruct (ZArith_dec.Z_lt_dec _ _) as [L|L]; [|exfalso; apply L; rewrite E; apply R].
    f_equal. destruct x as [x Hx]. apply Integers.mkint_eq. exact E.
Qed.

Lemma f64_lit_correct : forall f,
    float_of_float_syntax
      (LLVMAst.FS_hex LLVMAst.FH_X (N.to_hex_uint (Z.to_N (Integers.unsigned (Float.to_bits f))))) = Some f.
Proof.
    intros f. cbn [float_of_float_syntax]. unfold hexadecimal_uint_to_float.
    rewrite hex_round_trip, Float.of_to_bits. reflexivity.
Qed.

Lemma nan_f64_to_int : forall f, is_nan _ _ f = true -> f64_to_int f = None.
Proof.
    intros f H. destruct f; try discriminate H. reflexivity.
Qed.

Lemma comparison_eq_irrelevant : forall (a b : Datatypes.comparison) (p q : a = b), p = q.
Proof.
    intros a b. apply UIP_dec. decide equality.
Qed.

Lemma plus_nan_l : forall H1 H2 nan m (x y : float), is_nan _ _ x = true ->
    is_nan _ _ (Bplus 53 1024 H1 H2 nan m x y) = true.
Proof.
    intros H1 H2 nan m x y H. destruct x; try discriminate H. apply is_nan_build_nan.
Qed.

Lemma plus_nan_r : forall H1 H2 nan m (x y : float), is_nan _ _ y = true ->
    is_nan _ _ (Bplus 53 1024 H1 H2 nan m x y) = true.
Proof.
    intros H1 H2 nan m x y H. destruct y; try discriminate H. destruct x; apply is_nan_build_nan.
Qed.

Lemma add_same : forall f1 f1' f2 f2',
    same_f64 f1 f1' -> same_f64 f2 f2' ->
    same_f64 (Float.add f1 f2) (Bits.b64_plus DynamicValues.FT_Rounding f1' f2').
Proof.
    intros f1 f1' f2 f2' [E1|[N1 N1']] [E2|[N2 N2']].
    - subst. unfold Float.add, b64_plus, Bplus, DynamicValues.FT_Rounding.
      (* the two sides have different proofs of 0 < 53 and 53 < 1024 *)
      match goal with
      | |- same_f64 (BSN2B _ _ _ (@BinarySingleNaN.Bplus _ _ ?p ?q _ _ _))
                    (BSN2B _ _ _ (@BinarySingleNaN.Bplus _ _ ?p' ?q' _ _ _)) =>
          replace p' with p by apply comparison_eq_irrelevant;
          replace q' with q by apply comparison_eq_irrelevant
      end.
      destruct (@BinarySingleNaN.Bplus _ _ _ _ _ _ _); [left; reflexivity..| |left; reflexivity].
      right. split; apply is_nan_build_nan.
    - right. split; apply plus_nan_r; assumption.
    - right. split; apply plus_nan_l; assumption.
    - right. split; apply plus_nan_l; assumption.
Qed.

(** ** Float to integer *)

Lemma in_i64_ZofB : forall f, in_i64 f = true ->
    exists z, ZofB 53 1024 f = Some z /\ - 2 ^ 63 <= z <= 2 ^ 63 - 1.
Proof.
    intros f H. apply in_i64_true in H as (Hf & Hlo & Hhi).
    exists (Ztrunc (B2R _ _ f)). split; [apply ZofB_finite, Hf|].
    apply Ztrunc_ge in Hlo. apply Ztrunc_lt in Hhi; [lia | reflexivity].
Qed.

Lemma finite_ZofB : forall f, finite f = true ->
    exists z, ZofB 53 1024 f = Some z /\ - 2 ^ 1024 <= z <= 2 ^ 1024 - 1.
Proof.
    intros f H. rewrite finite_is_finite in H.
    exists (Ztrunc (B2R _ _ f)). split; [apply ZofB_finite, H|].
    pose proof (abs_B2R_lt_emax 53 1024 f) as B.
    rewrite <- (IZR_Zpower radix2 1024) in B by lia. change (Zpower radix2 1024) with (2 ^ 1024) in B.
    apply Rabs_lt_inv in B as [Hlo Hhi]. rewrite <- opp_IZR in Hlo.
    apply Rlt_le, Ztrunc_ge in Hlo. apply Ztrunc_lt in Hhi; [lia | reflexivity].
Qed.

Lemma f64_to_i64_correct : forall f,
    match f64_to_int f with Some z => int_to_i64 z | None => None end
    = if (if in_i64 f then round_trips f else false)
      then option_map Integers.repr (ZofB 53 1024 f)
      else None.
Proof.
    intros f. rewrite f64_to_int_round_trips. destruct (in_i64 f) eqn:R.
    - destruct (in_i64_ZofB f R) as (z & -> & Hz).
      destruct (round_trips f); [|reflexivity]. apply int_to_i64_in_range, Hz.
    - destruct (round_trips f) eqn:T; [|reflexivity]. unfold round_trips in T.
      destruct (is_finite _ _ f) eqn:Hf; [|rewrite ZofB_not_finite by assumption; reflexivity].
      rewrite ZofB_finite in * by assumption.
      apply int_to_i64_out_of_range.
      destruct (in_i64_false f R Hf) as [H|H]; [left | right; apply Ztrunc_ge in H; lia].
      pose proof (Ztrunc_le_IZR _ _ (Rlt_le _ _ H)) as L.
      destruct (Z.eq_dec (Ztrunc (B2R _ _ f)) (- 2 ^ 63)) as [E|]; [exfalso | lia].
      (* -2^63 is a double, and f is less than it *)
      rewrite E in T. destruct (opp_pow2_representable 63) as [N1 N2]; [lia|].
      apply cmp_eq_iff in T; [|assumption..]. rewrite <- T, N1 in H. exact (Rlt_irrefl _ H).
Qed.

Lemma f64_to_int_correct : forall f,
    f64_to_int f
    = if (if in_i64 f then round_trips f else finite f)
      then ZofB 53 1024 f
      else None.
Proof.
    intros f. rewrite f64_to_int_round_trips. destruct (in_i64 f) eqn:R; [reflexivity|].
    rewrite finite_is_finite.
    destruct (is_finite _ _ f) eqn:Hf; [|rewrite ZofB_not_finite by assumption; now destruct (round_trips f)].
    replace (round_trips f) with true; [reflexivity|]. symmetry.
    destruct (big_is_integer f) as [z Hz].
    { assert (H0 : (0 < IZR (2 ^ 63))%R) by (apply IZR_lt; reflexivity).
      destruct (in_i64_false f R Hf) as [H|H].
      - rewrite opp_IZR in H. rewrite Rabs_left; lra.
      - rewrite Rabs_pos_eq; lra. }
    unfold round_trips. rewrite ZofB_finite, Hz, Ztrunc_IZR by assumption.
    destruct (integer_round_trip f z Hz) as [A B].
    apply cmp_eq_iff; [assumption..|]. rewrite A, Hz. reflexivity.
Qed.

(** ** Integer to float *)

Lemma i64_to_f64_ZofB : forall z, - 2 ^ 63 <= z <= 2 ^ 63 - 1 ->
    Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (2 ^ 63)) = true ->
    exists z', ZofB 53 1024 (f64_of_Z z) = Some z' /\ - 2 ^ 63 <= z' <= 2 ^ 63 - 1.
Proof.
    intros z Hz Hlt. destruct (i64_to_f64_bounds z Hz) as (Hf & Hlo & _).
    destruct (pow2_representable 63) as [P1 P2]; [lia|].
    apply cmp_lt_iff in Hlt; [|assumption..]. rewrite P1 in Hlt.
    exists (Ztrunc (B2R _ _ (f64_of_Z z))). split; [apply ZofB_finite, Hf|].
    apply Ztrunc_ge in Hlo. apply Ztrunc_lt in Hlt; [lia | reflexivity].
Qed.

Lemma i64_to_f64_correct : forall z, - 2 ^ 63 <= z <= 2 ^ 63 - 1 ->
    int_to_f64 z
    = if (if Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (2 ^ 63))
          then match ZofB 53 1024 (f64_of_Z z) with Some z' => z' =? z | None => false end
          else false)
      then Some (f64_of_Z z)
      else None.
Proof.
    intros z Hz. unfold int_to_f64. cbv zeta. fold (f64_of_Z z).
    destruct (Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (2 ^ 63))) eqn:C;
        [destruct (ZofB 53 1024 (f64_of_Z z)); reflexivity|].
    (* z is rounded up to 2^63, so converting it back does not give z *)
    destruct (i64_to_f64_bounds z Hz) as (Hf & _ & _).
    destruct (pow2_representable 63) as [P1 P2]; [lia|].
    rewrite ZofB_finite by assumption.
    destruct (Z.eqb_spec (Ztrunc (B2R _ _ (f64_of_Z z))) z) as [E|]; [exfalso | reflexivity].
    destruct (Rlt_or_le (B2R _ _ (f64_of_Z z)) (B2R _ _ (f64_of_Z (2 ^ 63)))) as [H|H].
    - apply cmp_lt_iff in H; [|assumption..]. congruence.
    - rewrite P1 in H. apply Ztrunc_ge in H. lia.
Qed.
