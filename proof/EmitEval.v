(** What the LLVM operations used by [EmitLLVM] compute, in terms of the
    integers and floats that the registers represent. *)

From Stdlib Require Import ZArith NArith Bool Lia Eqdep_dec List.
From Flocq Require Import IEEE754.Binary.
From Vellvm Require Import Floats IEEE754_extra Integers Syntax Semantics Semantics.VellvmFloats Semantics.Operations.Conversion Params.
From FpyCert Require Import VellvmRun Syntax Denote HostInterface EmitLLVM EmitFloats.

Import ListNotations.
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

Lemma eval_ult : forall w (x y : @Integers.bit_int w),
    eval_icmp false Ult (dvI w x) (dvI w y) = raise_ret (dvB (Integers.unsigned x <? Integers.unsigned y)).
Proof.
    intros. cbn. same_width w. unfold Integers.ltu, dvB.
    destruct (Rocqlib.zlt (Integers.unsigned x) (Integers.unsigned y));
      destruct (Z.ltb_spec (Integers.unsigned x) (Integers.unsigned y)); try lia; reflexivity.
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

(** ** Structs and arrays *)

Notation POISON := (DVALUE_Base DVALUE_Poison).

(* Vellvm's [split] finds a position of a list *)
Lemma split_h_app : forall A (l1 : list A) x l2 pre,
    split_h pre (Z.of_nat (length l1)) (l1 ++ x :: l2) = Some (pre ++ l1, x, l2).
Proof.
    induction l1 as [| a l1 IH]; intros x l2 pre.
    - cbn. rewrite app_nil_r. reflexivity.
    - cbn [length app split_h].
      replace (Z.of_nat (S (length l1)) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.of_nat (S (length l1)) - 1) with (Z.of_nat (length l1)) by lia.
      rewrite IH, <- app_assoc. reflexivity.
Qed.

Lemma split_app : forall A (l1 : list A) x l2,
    split [] (Z.of_nat (length l1)) (l1 ++ x :: l2) = Some (l1, x, l2).
Proof.
    intros. unfold split.
    replace (Z.of_nat (length l1) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    apply split_h_app.
Qed.

Lemma split_nth : forall A (l : list A) n x, nth_error l n = Some x ->
    exists pre post, split [] (Z.of_nat n) l = Some (pre, x, post).
Proof.
    intros * H. destruct (nth_error_split l n H) as (l1 & l2 & -> & <-).
    exists l1, l2. apply split_app.
Qed.

(* `extractvalue` reads a position *)
Lemma extract_struct : forall ts ds n d, (n < length ts)%nat -> nth_error ds n = Some d ->
    extract_value (DTYPE_Struct false ts) (DVALUE_Struct false ds) [Z.of_nat n] = raise_ret d.
Proof.
    intros * Hn Hd.
    destruct (nth_error ts n) as [t |] eqn:Ht; [| apply nth_error_None in Ht; lia].
    destruct (split_nth _ _ _ _ Ht) as (pre_t & post_t & Et).
    destruct (split_nth _ _ _ _ Hd) as (pre & post & Ed).
    cbn. rewrite Et. cbn. rewrite Ed. reflexivity.
Qed.

Lemma extract_array : forall sz t ds n d, nth_error ds n = Some d ->
    extract_value (DTYPE_Array false sz t) (DVALUE_Array false ds) [Z.of_nat n] = raise_ret d.
Proof.
    intros * Hd. destruct (split_nth _ _ _ _ Hd) as (pre & post & Ed).
    cbn. rewrite Ed. reflexivity.
Qed.

(* `insertvalue` writes a position. Into poison, it gives a value whose other positions
   are poison. *)
Lemma map_poison : forall A (l : list A), map (fun _ => POISON) l = repeat POISON (length l).
Proof. induction l as [| a l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma repeatN_repeat : forall A (x : A) n, ListUtil.repeatN (N.of_nat n) x = repeat x n.
Proof.
    intros. unfold ListUtil.repeatN. induction n as [| n IH]; [reflexivity |].
    rewrite Nat2N.inj_succ, N.recursion_succ; [| reflexivity | intros ? ? -> ? ? ->; reflexivity].
    rewrite IH. reflexivity.
Qed.

Lemma insert_struct_first : forall t ts d,
    insert_value (DTYPE_Struct false (t :: ts)) POISON d [0]
    = raise_ret (DVALUE_Struct false (d :: repeat POISON (length ts))).
Proof. intros. cbn. rewrite map_poison. reflexivity. Qed.

Lemma insert_struct_at : forall ts pre x post d, (length pre < length ts)%nat ->
    insert_value (DTYPE_Struct false ts) (DVALUE_Struct false (pre ++ x :: post)) d [Z.of_nat (length pre)]
    = raise_ret (DVALUE_Struct false (pre ++ d :: post)).
Proof.
    intros * Hn.
    destruct (nth_error ts (length pre)) as [t |] eqn:Ht; [| apply nth_error_None in Ht; lia].
    destruct (split_nth _ _ _ _ Ht) as (pre_t & post_t & Et).
    cbn. rewrite Et. cbn. rewrite split_app. reflexivity.
Qed.

Lemma insert_array_first : forall t n d,
    insert_value (DTYPE_Array false (N.of_nat (S n)) t) POISON d [0]
    = raise_ret (DVALUE_Array false (d :: repeat POISON n)).
Proof.
    intros. cbn [insert_value]. unfold split_indices.
    replace (0 <? Z.of_N (N.of_nat (S n))) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (Z.to_N (Z.of_N (N.of_nat (S n)) - (0 + 1))) with (N.of_nat n) by lia.
    cbn. rewrite repeatN_repeat. reflexivity.
Qed.

Lemma insert_array_at : forall sz t pre x post d,
    insert_value (DTYPE_Array false sz t) (DVALUE_Array false (pre ++ x :: post)) d [Z.of_nat (length pre)]
    = raise_ret (DVALUE_Array false (pre ++ d :: post)).
Proof. intros. cbn. rewrite split_app. reflexivity. Qed.

(* A struct or an array while it is being built: the positions `done` are written and
   `rest` more are not. mk is [DVALUE_Struct false] or [DVALUE_Array false]. *)
Definition partial (mk : list dvalue -> dvalue) (done : list dvalue) (rest : nat) : dvalue :=
    match done with
    | [] => POISON
    | _ => mk (done ++ repeat POISON rest)
    end.

Lemma insert_struct : forall ts done d rest, length ts = (length done + S rest)%nat ->
    insert_value (DTYPE_Struct false ts) (partial (DVALUE_Struct false) done (S rest)) d [Z.of_nat (length done)]
    = raise_ret (partial (DVALUE_Struct false) (done ++ [d]) rest).
Proof.
    intros * Hlen. destruct done as [| d0 done].
    - destruct ts as [| t ts]; [discriminate |]. cbn [partial length app Z.of_nat].
      rewrite insert_struct_first. cbn in Hlen. injection Hlen as ->. reflexivity.
    - cbn [partial repeat]. rewrite insert_struct_at by lia.
      cbn [partial app]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma insert_array : forall t done d rest,
    insert_value (DTYPE_Array false (N.of_nat (length done + S rest)) t)
        (partial (DVALUE_Array false) done (S rest)) d [Z.of_nat (length done)]
    = raise_ret (partial (DVALUE_Array false) (done ++ [d]) rest).
Proof.
    intros. destruct done as [| d0 done].
    - cbn [partial length app Z.of_nat Nat.add]. apply insert_array_first.
    - cbn [partial repeat]. rewrite insert_array_at.
      cbn [partial app]. rewrite <- app_assoc. reflexivity.
Qed.

(** ** The index of an array element *)

Lemma unsigned_of_signed : forall x : @Integers.bit_int 64,
    Integers.unsigned x = if Integers.signed x <? 0 then Integers.signed x + 2 ^ 64 else Integers.signed x.
Proof.
    intros. pose proof (Integers.unsigned_range x) as Hx. unfold Integers.signed.
    change (@Integers.modulus 64) with (2 ^ 64) in *. change (@Integers.half_modulus 64) with (2 ^ 63).
    destruct (Rocqlib.zlt _ _) as [H | H].
    - rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
    - rewrite (proj2 (Z.ltb_lt _ _)) by lia. lia.
Qed.

(* The emitted bounds check is the one of [eval_array_elim]: pos is the index after an
   index below zero is counted from the end, as the code computes it, and i_pos is the same
   in Z *)
Lemma index_check_correct : forall (x : @Integers.bit_int 64) len, 0 < len < 2 ^ 63 ->
    let pos := if Integers.signed x <? 0 then Integers.add x (Integers.repr len) else x in
    let i_pos := if Integers.signed x <? 0 then Integers.signed x + len else Integers.signed x in
    Integers.signed pos = i_pos /\
    (Integers.unsigned pos <? Integers.unsigned (@Integers.repr 64 len)) = ((0 <=? i_pos) && (i_pos <? len))%bool.
Proof.
    intros x len Hlen pos i_pos.
    pose proof (signed_fits 64 x) as Hx. unfold fits in Hx. change (Z.pos 64 - 1) with 63 in Hx.
    assert (Hs : Integers.signed pos = i_pos).
    { subst pos i_pos. destruct (Z.ltb_spec (Integers.signed x) 0); [| reflexivity].
      rewrite Integers.add_signed, (signed_repr_fits 64 len) by (unfold fits; change (Z.pos 64 - 1) with 63; lia).
      apply signed_repr_fits. unfold fits. change (Z.pos 64 - 1) with 63. lia. }
    split; [exact Hs |].
    pose proof (signed_fits 64 pos) as Hp. unfold fits in Hp. change (Z.pos 64 - 1) with 63 in Hp.
    rewrite (unsigned_of_signed pos), Hs in *.
    rewrite unsigned_repr64 by (unfold two64; lia).
    destruct (Z.ltb_spec i_pos 0).
    - replace (0 <=? i_pos) with false by (symmetry; apply Z.leb_gt; lia). apply Z.ltb_ge. lia.
    - replace (0 <=? i_pos) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

(** ** Reading a value from its bytes *)

Lemma eval_zext8 : forall x : @Integers.bit_int 8,
    convert_pure (Zext false) (DTYPE_I 8) (dvI 8 x) (DTYPE_I 64) = raise_ret (dvI 64 (Integers.repr (Integers.unsigned x))).
Proof. reflexivity. Qed.

Lemma eval_mul64 : forall x y : @Integers.bit_int 64,
    eval_iop (LLVMAst.Mul false false) (dvI 64 x) (dvI 64 y) = raise_ret (dvI 64 (Integers.mul x y)).
Proof. intros. reflexivity. Qed.

Lemma eval_or_w : forall w (x y : @Integers.bit_int w),
    eval_iop (Or false) (dvI w x) (dvI w y) = raise_ret (dvI w (Integers.or x y)).
Proof. intros. cbn. unfold eval_iop_integer_base. same_width w. reflexivity. Qed.

Lemma eval_or : forall a b, eval_iop (Or false) (dvB a) (dvB b) = raise_ret (dvB (a || b)).
Proof.
    intros a b. unfold dvB at 1 2.
    destruct a, b; cbv iota; rewrite eval_or_w; unfold dvB; cbv [orb];
      repeat f_equal; apply int_eq; vm_compute; reflexivity.
Qed.

(* One more byte of a number whose bytes come highest first *)
Lemma big_endian_step : forall a u : Z,
    Integers.add (Integers.mul (@Integers.repr 64 a) (Integers.repr 256)) (Integers.repr u) = Integers.repr (a * 256 + u).
Proof.
    intros. unfold Integers.add, Integers.mul. apply Integers.eqm_samerepr.
    apply Integers.eqm_add; [| apply Integers.eqm_sym, Integers.eqm_unsigned_repr].
    eapply Integers.eqm_trans; [apply Integers.eqm_sym, Integers.eqm_unsigned_repr |].
    apply Integers.eqm_mult; apply Integers.eqm_sym, Integers.eqm_unsigned_repr.
Qed.

(* Which byte a bool is *)
Lemma bool_byte_true : forall b : bool,
    (Integers.signed (@Integers.repr 8 (if b then serialized_true else serialized_false))
       =? Integers.signed (@Integers.repr 8 serialized_true)) = b.
Proof. intros []; vm_compute; reflexivity. Qed.

Lemma bool_byte_false : forall b : bool,
    (Integers.signed (@Integers.repr 8 (if b then serialized_true else serialized_false))
       =? Integers.signed (@Integers.repr 8 serialized_false)) = negb b.
Proof. intros []; vm_compute; reflexivity. Qed.

Lemma add_repr64 : forall a b : Z, Integers.add (@Integers.repr 64 a) (Integers.repr b) = Integers.repr (a + b).
Proof.
    intros. unfold Integers.add. apply Integers.eqm_samerepr.
    apply Integers.eqm_add; apply Integers.eqm_sym, Integers.eqm_unsigned_repr.
Qed.

Lemma shl8_repr64 : forall a : Z, Integers.shl (@Integers.repr 64 a) (Integers.repr 8) = Integers.repr (a * 256).
Proof.
    intros. unfold Integers.shl.
    replace (Integers.unsigned (@Integers.repr 64 8)) with 8 by (vm_compute; reflexivity).
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
    apply Integers.eqm_samerepr. apply Integers.eqm_mult; [| apply Integers.eqm_refl].
    apply Integers.eqm_sym, Integers.eqm_unsigned_repr.
Qed.

(* A byte's value, as a number *)
Lemma byte_mod : forall z, 0 <= z < 256 -> @Integers.Z_mod_modulus 8 z = z.
Proof.
    intros. rewrite Integers.Z_mod_modulus_eq.
    replace (@Integers.modulus 8) with 256 by (vm_compute; reflexivity). apply Z.mod_small. lia.
Qed.
