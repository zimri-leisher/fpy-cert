(** The emitter's floating point checks compute the same thing as the casts in [Denote].

    Everything here is about [Denote]'s cast functions and Vellvm's float
    library; nothing is about itrees or LLVM programs. *)

From Stdlib Require Import ZArith Bool Lia Reals Lra Eqdep_dec HexadecimalN.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Vellvm Require Import Floats IEEE754_extra Integers Syntax Semantics Semantics.VellvmFloats.
From FpyCert Require Import Syntax Denote EmitLLVM RelateFpyToLLVM.

Local Open Scope Z_scope.

(** The comparisons which the emitted code does. *)
Definition in_range (s : Sign) (f : float) : bool :=
    Float.cmp Integers.Cge f (f64_of_Z (int_min s)) && Float.cmp Integers.Clt f (f64_of_Z (int_end s)).

(** Whether converting f to an integer and back gives f again. *)
Definition round_trips (f : float) : bool :=
    match ZofB 53 1024 f with
    | Some z => Float.cmp Integers.Ceq (f64_of_Z z) f
    | None => false
    end.

(** The integer which x represents. *)
Definition int_val (s : Sign) (x : @Integers.bit_int 64) : Z :=
    match s with
    | Signed => Integers.signed x
    | Unsigned => Integers.unsigned x
    end.

(** [Denote]'s conversion from an integer. *)
Definition int_of_Z (s : Sign) (z : Z) : option (@Integers.bit_int 64) :=
    match s with
    | Signed => int_to_i64 z
    | Unsigned => int_to_u64 z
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

Lemma int_min_representable : forall s,
    B2R _ _ (f64_of_Z (int_min s)) = IZR (int_min s) /\ is_finite _ _ (f64_of_Z (int_min s)) = true.
Proof.
    intros []; [apply opp_pow2_representable; lia | split; reflexivity].
Qed.

Lemma int_end_representable : forall s,
    B2R _ _ (f64_of_Z (int_end s)) = IZR (int_end s) /\ is_finite _ _ (f64_of_Z (int_end s)) = true.
Proof.
    intros []; apply pow2_representable; lia.
Qed.

Lemma in_range_true : forall s f, in_range s f = true ->
    is_finite _ _ f = true /\ (IZR (int_min s) <= B2R _ _ f < IZR (int_end s))%R.
Proof.
    intros s f H. unfold in_range in H. apply andb_true_iff in H as [Hge Hlt].
    destruct (int_end_representable s) as [P1 P2].
    destruct (int_min_representable s) as [N1 N2].
    assert (Hf : is_finite _ _ f = true).
    { clear P1 N1. revert Hge Hlt P2 N2.
      generalize (f64_of_Z (int_end s)) as hi, (f64_of_Z (int_min s)) as lo. intros.
      destruct f as [b|b|b m Hm|b m e He]; try reflexivity.
      - destruct b; [destruct lo as [?|?|? ? ?|[] ? ? ?] | destruct hi as [?|?|? ? ?|[] ? ? ?]]; discriminate.
      - destruct lo; discriminate. }
    split; [assumption|].
    rewrite <- P1, <- N1. split; [apply cmp_ge_iff | apply cmp_lt_iff]; assumption.
Qed.

Lemma in_range_false : forall s f, in_range s f = false -> is_finite _ _ f = true ->
    (B2R _ _ f < IZR (int_min s) \/ IZR (int_end s) <= B2R _ _ f)%R.
Proof.
    intros s f H Hf.
    destruct (int_end_representable s) as [P1 P2].
    destruct (int_min_representable s) as [N1 N2].
    rewrite <- P1, <- N1.
    destruct (Rlt_or_le (B2R _ _ f) (B2R _ _ (f64_of_Z (int_min s)))) as [?|Hge]; [now left|].
    destruct (Rlt_or_le (B2R _ _ f) (B2R _ _ (f64_of_Z (int_end s)))) as [Hlt|?]; [|now right].
    apply cmp_ge_iff in Hge; [|assumption..]. apply cmp_lt_iff in Hlt; [|assumption..].
    unfold in_range in H. rewrite Hge, Hlt in H. discriminate H.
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

Lemma int_val_range : forall s x, int_min s <= int_val s x < int_end s.
Proof.
    intros [] x; cbn [int_min int_end int_val].
    - pose proof (Integers.signed_range x) as R.
      change (@Integers.min_signed 64) with (- 2 ^ 63) in R.
      change (@Integers.max_signed 64) with (2 ^ 63 - 1) in R. lia.
    - exact (Integers.unsigned_range x).
Qed.

Lemma int_val_repr : forall s z, int_min s <= z < int_end s -> int_val s (Integers.repr z) = z.
Proof.
    intros [] z Hz; cbn [int_min int_end int_val] in *.
    - apply Integers.signed_repr.
      change (@Integers.min_signed 64) with (- 2 ^ 63).
      change (@Integers.max_signed 64) with (2 ^ 63 - 1). lia.
    - apply Integers.unsigned_repr. change (@Integers.max_unsigned 64) with (2 ^ 64 - 1). lia.
Qed.

Lemma int_of_Z_val : forall s z,
    int_of_Z s z = if int_val s (Integers.repr z) =? z then Some (Integers.repr z) else None.
Proof. intros [] z; reflexivity. Qed.

Lemma int_of_Z_in_range : forall s z, int_min s <= z < int_end s -> int_of_Z s z = Some (Integers.repr z).
Proof.
    intros s z Hz. rewrite int_of_Z_val, int_val_repr, Z.eqb_refl by assumption. reflexivity.
Qed.

Lemma int_of_Z_out_of_range : forall s z, z < int_min s \/ int_end s <= z -> int_of_Z s z = None.
Proof.
    intros s z Hz. rewrite int_of_Z_val.
    destruct (Z.eqb_spec (int_val s (Integers.repr z)) z) as [E|_]; [|reflexivity].
    pose proof (int_val_range s (Integers.repr z)) as R. rewrite E in R. lia.
Qed.

Lemma f64_to_int_round_trips : forall f,
    f64_to_int f = if round_trips f then ZofB 53 1024 f else None.
Proof.
    intros f. unfold f64_to_int, round_trips, f64_of_Z.
    destruct (ZofB 53 1024 f) as [z|]; [|reflexivity]. rewrite cmp_eq_sym. reflexivity.
Qed.

(** Converting an integer to a double rounds it, but the bounds themselves are doubles. *)
Lemma int_to_f64_bounds : forall s z, int_min s <= z < int_end s ->
    is_finite _ _ (f64_of_Z z) = true /\
    (IZR (int_min s) <= B2R _ _ (f64_of_Z z) <= IZR (int_end s))%R.
Proof.
    intros s z Hz.
    destruct (BofZ_finite 53 1024 eq_refl eq_refl z) as (A & B & _).
    { transitivity (2 ^ 64); [destruct s; cbn [int_min int_end] in Hz; lia|]. apply Z.leb_le. reflexivity. }
    fold (f64_of_Z z) in A, B. split; [assumption|]. rewrite A.
    assert (V : Valid_exp (SpecFloat.fexp 53 1024)) by (apply FLT_exp_valid; reflexivity).
    split.
    - apply round_ge_generic; [exact V | apply valid_rnd_N | | apply IZR_le; lia].
      rewrite <- (proj1 (int_min_representable s)). apply generic_format_B2R.
    - apply round_le_generic; [exact V | apply valid_rnd_N | | apply IZR_le; lia].
      rewrite <- (proj1 (int_end_representable s)). apply generic_format_B2R.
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

Lemma in_range_ZofB : forall s f, in_range s f = true ->
    exists z, ZofB 53 1024 f = Some z /\ int_min s <= z < int_end s.
Proof.
    intros s f H. apply in_range_true in H as (Hf & Hlo & Hhi).
    exists (Ztrunc (B2R _ _ f)). split; [apply ZofB_finite, Hf|].
    split; [apply Ztrunc_ge, Hlo | apply Ztrunc_lt; [destruct s; reflexivity | exact Hhi]].
Qed.

Lemma f64_to_int_correct : forall s f,
    match f64_to_int f with Some z => int_of_Z s z | None => None end
    = if (if in_range s f then round_trips f else false)
      then option_map Integers.repr (ZofB 53 1024 f)
      else None.
Proof.
    intros s f. rewrite f64_to_int_round_trips. destruct (in_range s f) eqn:R.
    - destruct (in_range_ZofB s f R) as (z & -> & Hz).
      destruct (round_trips f); [|reflexivity]. apply int_of_Z_in_range, Hz.
    - destruct (round_trips f) eqn:T; [|reflexivity]. unfold round_trips in T.
      destruct (is_finite _ _ f) eqn:Hf; [|rewrite ZofB_not_finite by assumption; reflexivity].
      rewrite ZofB_finite in * by assumption.
      apply int_of_Z_out_of_range.
      destruct (in_range_false s f R Hf) as [H|H]; [left | right; apply Ztrunc_ge, H].
      pose proof (Ztrunc_le_IZR _ _ (Rlt_le _ _ H)) as L.
      destruct (Z.eq_dec (Ztrunc (B2R _ _ f)) (int_min s)) as [E|]; [exfalso | lia].
      (* int_min is a double, and f is less than it *)
      rewrite E in T. destruct (int_min_representable s) as [N1 N2].
      apply cmp_eq_iff in T; [|assumption..]. rewrite <- T, N1 in H. exact (Rlt_irrefl _ H).
Qed.

(** ** Integer to float *)

Lemma int_to_f64_ZofB : forall s z, int_min s <= z < int_end s ->
    Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (int_end s)) = true ->
    exists z', ZofB 53 1024 (f64_of_Z z) = Some z' /\ int_min s <= z' < int_end s.
Proof.
    intros s z Hz Hlt. destruct (int_to_f64_bounds s z Hz) as (Hf & Hlo & _).
    destruct (int_end_representable s) as [P1 P2].
    apply cmp_lt_iff in Hlt; [|assumption..]. rewrite P1 in Hlt.
    exists (Ztrunc (B2R _ _ (f64_of_Z z))). split; [apply ZofB_finite, Hf|].
    split; [apply Ztrunc_ge, Hlo | apply Ztrunc_lt; [destruct s; reflexivity | exact Hlt]].
Qed.

Lemma int_to_f64_correct : forall s z, int_min s <= z < int_end s ->
    int_to_f64 z
    = if (if Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (int_end s))
          then match ZofB 53 1024 (f64_of_Z z) with Some z' => z' =? z | None => false end
          else false)
      then Some (f64_of_Z z)
      else None.
Proof.
    intros s z Hz. unfold int_to_f64. cbv zeta. fold (f64_of_Z z).
    destruct (Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (int_end s))) eqn:C;
        [destruct (ZofB 53 1024 (f64_of_Z z)); reflexivity|].
    (* z is rounded up to int_end, so converting it back does not give z *)
    destruct (int_to_f64_bounds s z Hz) as (Hf & _ & _).
    destruct (int_end_representable s) as [P1 P2].
    rewrite ZofB_finite by assumption.
    destruct (Z.eqb_spec (Ztrunc (B2R _ _ (f64_of_Z z))) z) as [E|]; [exfalso | reflexivity].
    destruct (Rlt_or_le (B2R _ _ (f64_of_Z z)) (B2R _ _ (f64_of_Z (int_end s)))) as [H|H].
    - apply cmp_lt_iff in H; [|assumption..]. congruence.
    - rewrite P1 in H. apply Ztrunc_ge in H. lia.
Qed.
