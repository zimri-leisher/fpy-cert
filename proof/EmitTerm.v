(** The code which [EmitLLVM] emits for a term does what the term does. *)

From Stdlib Require Import ZArith String List Lia Bool Eqdep_dec.
From Flocq Require Import IEEE754.Binary.
From ExtLib Require Import Structures.Maps Structures.Monads.
From ITree Require Import ITree ITreeFacts.
From Vellvm Require Import Floats IEEE754_extra Integers Syntax Utils Params Semantics Semantics.VellvmFloats Interfaces.Memory ParamsV IPtrInfinite.
From Vellvm Require Import Implementations.Memory Semantics.Operations.Conversion Numeric.Rocqlib.
From FpyCert Require Import VellvmRun Syntax State Denote HostInterface EmitLLVM RelateFpyToLLVM EmitFloats EmitEval EmitLogic.
From FpyCert Require SyntacticTypingFacts.
From Stdlib Require Classical_Prop.

Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

#[local] Existing Instance VellvmRun.Pa.
#[local] Existing Instance EmitLLVM.Monad_Emit.

(** ** Integer and float facts about whole values *)

(* The emitted overflow check is the one of [eval_bin_op] *)
Lemma no_overflow_correct : forall x y : @Integers.bit_int 64,
    Integers.eq (Integers.add_overflow x y Integers.zero) Integers.zero
    = Bool.eqb (Integers.signed (Integers.add x y) <? Integers.signed x) (Integers.signed y <? 0).
Proof.
    intros. rewrite Integers.add_signed. unfold Integers.add_overflow. rewrite Integers.signed_zero, Z.add_0_r.
    pose proof (signed_fits 64 x) as Hx. pose proof (signed_fits 64 y) as Hy.
    set (a := Integers.signed x) in *. set (b := Integers.signed y) in *.
    change (@Integers.min_signed 64) with (- 2 ^ 63). change (@Integers.max_signed 64) with (2 ^ 63 - 1).
    unfold fits in Hx, Hy. change (Z.pos 64 - 1) with 63 in *.
    assert (Hwrap : forall k, - 2 ^ 63 <= a + b + k * 2 ^ 64 < 2 ^ 63 ->
                       Integers.signed (@Integers.repr 64 (a + b)) = a + b + k * 2 ^ 64).
    { intros k Hk. rewrite <- (signed_repr_fits 64 (a + b + k * 2 ^ 64)) by exact Hk.
      f_equal. apply Integers.eqm_samerepr. exists (- k). change (@Integers.modulus 64) with (2 ^ 64). lia. }
    destruct (Z_lt_le_dec (a + b) (- 2 ^ 63)) as [H1 | H1]; [| destruct (Z_lt_le_dec (a + b) (2 ^ 63)) as [H2 | H2]].
    - rewrite (Hwrap 1) by lia.
      replace (a + b + 1 * 2 ^ 64 <? a) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (b <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      match goal with |- context [if ?c then _ else _] => replace c with false; [reflexivity |] end.
      symmetry. apply andb_false_iff. left. destruct (Rocqlib.zle _ _); [lia | reflexivity].
    - rewrite (Hwrap 0) by lia.
      match goal with |- context [if ?c then _ else _] => replace c with true end.
      + destruct (Z.ltb_spec (a + b + 0 * 2 ^ 64) a); destruct (Z.ltb_spec b 0); try lia; reflexivity.
      + symmetry. apply andb_true_iff. split; destruct (Rocqlib.zle _ _); try lia; reflexivity.
    - rewrite (Hwrap (-1)) by lia.
      replace (a + b + -1 * 2 ^ 64 <? a) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (b <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      match goal with |- context [if ?c then _ else _] => replace c with false; [reflexivity |] end.
      symmetry. apply andb_false_iff. right. destruct (Rocqlib.zle _ _); [lia | reflexivity].
Qed.

(* The same for the one of U64s *)
Lemma no_carry_correct : forall x y : @Integers.bit_int 64,
    Integers.eq (Integers.add_carry x y Integers.zero) Integers.zero
    = (Integers.unsigned x <=? Integers.unsigned (Integers.add x y)).
Proof.
    intros. rewrite Integers.unsigned_add_carry. unfold Integers.add_carry. rewrite Integers.unsigned_zero, Z.add_0_r.
    pose proof (Integers.unsigned_range x) as Hx. pose proof (Integers.unsigned_range y) as Hy.
    destruct (Rocqlib.zlt _ _) as [H | H]; symmetry.
    - transitivity true; [| reflexivity]. apply Z.leb_le. change (@Integers.unsigned 64 Integers.zero) with 0. lia.
    - transitivity false; [| reflexivity]. apply Z.leb_gt. change (@Integers.unsigned 64 Integers.one) with 1. lia.
Qed.

(* The integers which are both I64s and U64s *)
Lemma change_sign_correct : forall x : @Integers.bit_int 64,
    int_to_i64 (Integers.unsigned x) = (if 0 <=? Integers.signed x then Some x else None) /\
    int_to_u64 (Integers.signed x) = (if 0 <=? Integers.signed x then Some x else None).
Proof.
    intros. unfold int_to_i64, int_to_u64. cbv zeta. rewrite Integers.repr_unsigned, Integers.repr_signed.
    pose proof (Integers.unsigned_range x) as Hx. unfold Integers.signed.
    change (@Integers.modulus 64) with (2 ^ 64) in *. change (@Integers.half_modulus 64) with (2 ^ 63).
    destruct (Rocqlib.zlt _ _) as [H | H].
    - rewrite Z.eqb_refl, (proj2 (Z.leb_le _ _)) by lia. split; reflexivity.
    - rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite !(proj2 (Z.eqb_neq _ _)) by lia. split; reflexivity.
Qed.

Lemma f64_to_int_same : forall f f', same_f64 f f' -> f64_to_int f = f64_to_int f'.
Proof. intros * [-> | [H H']]; [reflexivity |]. rewrite !nan_f64_to_int by assumption. reflexivity. Qed.

Lemma value_rel_bool : forall b, value_rel R_Bool (v_bool b) (dvB b).
Proof. intros []; [exact (VR_Bool true) | exact (VR_Bool false)]. Qed.

Definition v_int (s : Sign) (x : @Integers.bit_int 64) : Value :=
    match s with
    | Signed => v_i64 x
    | Unsigned => v_u64 x
    end.

Lemma value_rel_int : forall s x, value_rel (rep_of_int s) (v_int s x) (dvI 64 x).
Proof. intros [] x; [apply VR_I64 | apply VR_U64]. Qed.

(** ** Structs and arrays as values *)

(* A value is its term: which proof says that the term is a value doesn't matter *)
Lemma value_ext : forall v v' : Value, val_term v = val_term v' -> v = v'.
Proof.
    intros [t H] [t' H'] E. cbn in E. subst t'. f_equal. apply Classical_Prop.proof_irrelevance.
Qed.

(* The first member called x *)
Fixpoint find_value (vs : list (Value * name)) (x : name) : option Value :=
    match vs with
    | [] => None
    | (v, nm) :: vs' => if String.eqb nm x then Some v else find_value vs' x
    end.

Lemma field_value_find : forall vs x H,
    field_value (map (fun '(v, n) => (val_term v, n)) vs) x H = find_value vs x.
Proof.
    induction vs as [| [v nm] vs IH]; intros x H; [reflexivity |].
    cbn. destruct (String.eqb nm x); [f_equal; apply value_ext; reflexivity | apply IH].
Qed.

Lemma get_member_struct : forall vs x, get_member (struct_of_values vs) x = find_value vs x.
Proof. intros. unfold get_member, struct_of_values. cbn. apply field_value_find. Qed.

(* The member which the emitter finds is the one which [get_member] finds *)
Lemma find_member_spec : forall rs vs ds, members_rel rs vs ds -> forall x k0 k r,
    find_member rs x k0 = Some (k, r) ->
    exists i v d, k = k0 + Z.of_nat i /\ (i < length rs)%nat /\ nth_error ds i = Some d /\
                  value_rel r v d /\ find_value vs x = Some v.
Proof.
    induction 1 as [| r0 v0 d0 x0 rs vs ds Hv Hrel IH]; intros x k0 k r Hfind; [discriminate |].
    cbn [find_member find_value] in *. destruct (String.eqb x0 x).
    - injection Hfind as <- <-. exists O, v0, d0. cbn [length nth_error]. repeat split; try lia; assumption.
    - destruct (IH _ _ _ _ Hfind) as (i & v & d & -> & Hi & Hd & Hvr & Hfv).
      exists (S i), v, d. cbn [length nth_error]. repeat split; try lia; assumption.
Qed.

Lemma values_of_terms_map : forall vs H, values_of_terms (map val_term vs) H = vs.
Proof.
    induction vs as [| v vs IH]; intros H; [reflexivity |].
    cbn. f_equal; [apply value_ext; reflexivity | apply IH].
Qed.

Lemma array_elems_array : forall vs, array_elems (array_of_values vs) = Some vs.
Proof. intros. unfold array_elems, array_of_values. cbn. f_equal. apply values_of_terms_map. Qed.

(* A position of two related lists *)
Lemma Forall2_nth : forall A B (R : A -> B -> Prop) l l' n a,
    Forall2 R l l' -> nth_error l n = Some a -> exists b, nth_error l' n = Some b /\ R a b.
Proof.
    intros * H. revert n. induction H as [| x y l l' Hxy _ IH]; intros [| n] Hn; try discriminate.
    - injection Hn as <-. exists y. split; [reflexivity | exact Hxy].
    - apply IH, Hn.
Qed.

(** ** Sequences of instructions *)

Section Terms.
    Variable ctx : tlm_ctx.
    Variable fundefs : IntMap function_denotation.
    Variables (fs : Framestack) (heap : Heap) (stk : stack) (globals : global_env).
    Variable varargs : option ptr.
    Variable check_addr : dvalue.
    Hypothesis check_global : Maps.lookup (Name "check") globals = Some check_addr.
    Hypothesis check_defined : lookup_defn check_addr fundefs = Some (denote_function D_check).
    Variables (panic_addr tlm_addr : dvalue).
    Hypothesis panic_host : is_host_func fundefs globals "panic" host_panic panic_addr.
    Hypothesis tlm_host : is_host_func fundefs globals "tlm" host_tlm tlm_addr.
    (* the buffers which @tlm writes to *)
    Variables (time_addr : Z) (time_id : N) (value_addr : Z) (value_id : N) (cap : Z).

    Notation emits := (emits ctx fundefs fs heap stk globals varargs time_addr time_id value_addr value_id cap).
    Notation has := (has fundefs stk globals).
    Notation locals := (rmap dvalue).

    Lemma emits_ext : forall A B (m m' : Emit A) (t : itree AllE B) n env Q,
        (forall n, m n = m' n) -> emits m' t n env Q -> emits m t n env Q.
    Proof. intros * E H a c n' mem p Hm. rewrite E in Hm. exact (H a c n' mem p Hm). Qed.

    Lemma emits_assoc : forall A1 A2 A B (m : Emit A1) (f : A1 -> Emit A2) (g : A2 -> Emit A) (t : itree AllE B) n env Q,
        emits (bind m (fun a => bind (f a) g)) t n env Q -> emits (bind (bind m f) g) t n env Q.
    Proof.
        intros * H. eapply emits_ext; [| exact H]. intros n0. cbn.
        destruct (m n0) as [| [[a1 c1] n1]]; [reflexivity |].
        destruct (f a1 n1) as [| [[a2 c2] n2]]; [reflexivity |].
        destruct (g a2 n2) as [| [[a3 c3] n3]]; [reflexivity |].
        rewrite app_assoc. reflexivity.
    Qed.

    Lemma emits_ret_bind : forall A1 A B (a : A1) (k : A1 -> Emit A) (t : itree AllE B) n env Q,
        emits (k a) t n env Q -> emits (bind (ret a) k) t n env Q.
    Proof.
        intros * H. eapply emits_ext; [| exact H]. intros n0. cbn.
        destruct (k a n0) as [| [[a' c] n']]; reflexivity.
    Qed.

    (** *** Operands *)

    Lemma has_int : forall n env w z, has n env (Some (DTYPE_I w : dtyp)) (int_lit z) (dvI w (Integers.repr z)).
    Proof. intros * p env' _. apply ev_int. Qed.

    Lemma has_bool : forall n env top b, has n env top (EXP_Bool b) (dvB b).
    Proof. intros * p env' _. apply ev_bool. Qed.

    Lemma has_f64 : forall n env f, has n env (Some (DTYPE_FP FP_double : dtyp)) (f64_lit f) (dvD f).
    Proof. intros * p env' _. apply ev_double. apply f64_lit_correct. Qed.

    Lemma has_ibinop : forall n env top op t dt a b va vb v, typ_to_dtyp [] t = dt ->
        has n env (Some dt) a va -> has n env (Some dt) b vb -> eval_iop op va vb = raise_ret v ->
        has n env top (OP_IBinop op t a b) v.
    Proof. intros * <- Ha Hb Hv p env' H. eapply ev_ibinop; [apply Ha, H | apply Hb, H | exact Hv]. Qed.

    Lemma has_icmp : forall n env top op t dt a b va vb v, typ_to_dtyp [] t = dt ->
        has n env (Some dt) a va -> has n env (Some dt) b vb -> eval_icmp false op va vb = raise_ret v ->
        has n env top (OP_ICmp false op t a b) v.
    Proof. intros * <- Ha Hb Hv p env' H. eapply ev_icmp; [apply Ha, H | apply Hb, H | exact Hv]. Qed.

    Lemma has_fbinop : forall n env top op t dt a b va vb v, typ_to_dtyp [] t = dt ->
        has n env (Some dt) a va -> has n env (Some dt) b vb -> eval_fop op va vb = raise_ret v ->
        has n env top (OP_FBinop op [] t a b) v.
    Proof. intros * <- Ha Hb Hv p env' H. eapply ev_fbinop; [apply Ha, H | apply Hb, H | exact Hv]. Qed.

    Lemma has_fcmp : forall n env top op t dt a b va vb v, typ_to_dtyp [] t = dt ->
        has n env (Some dt) a va -> has n env (Some dt) b vb -> eval_fcmp op va vb = raise_ret v ->
        has n env top (OP_FCmp op t a b) v.
    Proof. intros * <- Ha Hb Hv p env' H. eapply ev_fcmp; [apply Ha, H | apply Hb, H | exact Hv]. Qed.

    Lemma has_conv : forall n env top op t dt t' dt' a va v, typ_to_dtyp [] t = dt -> typ_to_dtyp [] t' = dt' ->
        has n env (Some dt) a va -> convert_pure op dt va dt' = raise_ret v ->
        has n env top (OP_Conversion (CONV_Pure op) t a t') v.
    Proof. intros * <- <- Ha Hv p env' H. eapply ev_conv; [apply Ha, H | exact Hv]. Qed.

    Lemma has_select : forall n env top c a b (vc : bool) va vb,
        has n env (Some (DTYPE_I 1 : dtyp)) c (dvB vc) ->
        has n env (Some (DTYPE_I 1 : dtyp)) a va -> has n env (Some (DTYPE_I 1 : dtyp)) b vb ->
        has n env top (OP_Select (i1, c) (i1, a) (i1, b)) (if vc then va else vb).
    Proof.
        intros * Hc Ha Hb p env' H.
        change (cv_exp (OP_Select (i1, c) (i1, a) (i1, b)))
          with (OP_Select (typ_to_dtyp [] i1, cv_exp c) (typ_to_dtyp [] i1, cv_exp a) (typ_to_dtyp [] i1, cv_exp b)).
        unfold i1. rewrite !typ_to_dtyp_I.
        apply ev_select; [apply Hc, H | apply Ha, H | apply Hb, H].
    Qed.

    Lemma has_poison : forall n env top, has n env top EXP_Poison POISON.
    Proof. intros * p env' _. apply ev_poison. Qed.

    Lemma has_empty_struct : forall n env top, has n env top (EXP_Struct []) (DVALUE_Struct false []).
    Proof. intros * p env' _. apply ev_empty_struct. Qed.

    Lemma has_extractvalue : forall n env top t dt a k va v, typ_to_dtyp [] t = dt ->
        has n env (Some dt) a va -> extract_value dt va [k] = raise_ret v ->
        has n env top (OP_ExtractValue (t, a) [Z.to_num_int k]) v.
    Proof.
        intros * <- Ha Hv p env' H.
        change (cv_exp (OP_ExtractValue (t, a) [Z.to_num_int k]))
          with (OP_ExtractValue (typ_to_dtyp [] t, cv_exp a) [Z.to_num_int k] : exp dtyp).
        eapply ev_extractvalue; [apply Ha, H |].
        cbn [map]. unfold denote_int_syntax. rewrite of_to_num_int. exact Hv.
    Qed.

    Lemma has_insertvalue : forall n env top t dt te dte a e k va ve v,
        typ_to_dtyp [] t = dt -> typ_to_dtyp [] te = dte ->
        has n env (Some dt) a va -> has n env (Some dte) e ve ->
        insert_value dt va ve [k] = raise_ret v ->
        has n env top (OP_InsertValue (t, a) (te, e) [Z.to_num_int k]) v.
    Proof.
        intros * <- <- Ha He Hv p env' H.
        change (cv_exp (OP_InsertValue (t, a) (te, e) [Z.to_num_int k]))
          with (OP_InsertValue (typ_to_dtyp [] t, cv_exp a) (typ_to_dtyp [] te, cv_exp e) [Z.to_num_int k] : exp dtyp).
        eapply ev_insertvalue; [apply Ha, H | apply He, H |].
        cbn [map]. unfold denote_int_syntax. rewrite of_to_num_int. exact Hv.
    Qed.

    (* A select between values of any type *)
    Lemma has_select_at : forall n env top t dt c a b (vc : bool) va vb, typ_to_dtyp [] t = dt ->
        has n env (Some (DTYPE_I 1 : dtyp)) c (dvB vc) ->
        has n env (Some dt) a va -> has n env (Some dt) b vb ->
        has n env top (OP_Select (i1, c) (t, a) (t, b)) (if vc then va else vb).
    Proof.
        intros * <- Hc Ha Hb p env' H.
        change (cv_exp (OP_Select (i1, c) (t, a) (t, b)))
          with (OP_Select (typ_to_dtyp [] i1, cv_exp c) (typ_to_dtyp [] t, cv_exp a) (typ_to_dtyp [] t, cv_exp b)).
        unfold i1. rewrite typ_to_dtyp_I.
        apply ev_select; [apply Hc, H | apply Ha, H | apply Hb, H].
    Qed.

    (** *** Tactics *)

    (* Everything which is known about operands still holds after more instructions *)
    Ltac shift n' Ha :=
        match type of Ha with agree ?n ?env ?env' =>
          let Hn := fresh in
          assert (Hn : n <= n') by lia;
          repeat match goal with
          | H : has n env ?top ?e ?v |- _ =>
              let H' := fresh in
              assert (H' : has n' env' top e v) by (eapply has_mono; [exact Hn | exact Ha | exact H]);
              clear H; rename H' into H
          | H : forall top, has n env top ?e ?v |- _ =>
              let H' := fresh in
              assert (H' : forall top, has n' env' top e v) by (intros top; eapply has_mono; [exact Hn | exact Ha | apply H]);
              clear H; rename H' into H
          end;
          clear Hn
        end.

    (* The temporaries from before a sequence of instructions are the same after it *)
    Ltac agrees :=
        repeat match goal with
        | |- agree _ ?env ?env => apply agree_refl
        | H : agree _ _ ?env' |- agree _ _ ?env' => eapply agree_trans; [| | exact H]; [lia |]
        end.

    (* (looks at the operand first: trying a rule for another literal would compute f64_lit's bits) *)
    Ltac operand :=
        lazymatch goal with
        | |- has _ _ _ (int_lit _) _ => apply has_int
        | |- has _ _ _ (f64_lit _) _ => apply has_f64
        | |- has _ _ _ (EXP_Bool _) _ => apply has_bool
        | H : has _ _ _ ?e _ |- has _ _ _ ?e _ => exact H
        | H : forall top, has _ _ top ?e _ |- has _ _ _ ?e _ => apply H
        end.

    Ltac typ_eq := first [apply typ_to_dtyp_I | apply typ_to_dtyp_double].

    (* One instruction: x is the temporary, and H is what is known about it *)
    Tactic Notation "op" uconstr(rule) uconstr(eval) "as" ident(x) ident(H) :=
        eapply emits_op;
        [ eapply rule; [typ_eq | operand | operand | eapply eval; try reflexivity; try eassumption]
        | let env' := fresh "env" in let Ha := fresh "Ha" in
          intros x env' Ha H; match type of H with forall top, has ?n' _ _ _ _ => shift n' Ha end ].

    Tactic Notation "conv" uconstr(eval) "as" ident(x) ident(H) :=
        eapply emits_op;
        [ eapply has_conv; [typ_eq | typ_eq | operand | eapply eval; try eassumption]
        | let env' := fresh "env" in let Ha := fresh "Ha" in
          intros x env' Ha H; match type of H with forall top, has ?n' _ _ _ _ => shift n' Ha end ].

    Tactic Notation "select" constr(Hc) constr(Ht) constr(Hf) "as" ident(x) ident(H) :=
        eapply emits_op;
        [ apply has_select; [apply Hc | apply Ht | apply Hf]
        | let env' := fresh "env" in let Ha := fresh "Ha" in
          intros x env' Ha H; match type of H with forall top, has ?n' _ _ _ _ => shift n' Ha end ].

    (* One instruction, given the proof of what it computes *)
    Tactic Notation "step" tactic3(tac) "as" ident(x) ident(H) :=
        eapply emits_op;
        [ tac
        | let env' := fresh "env" in let Ha := fresh "Ha" in
          intros x env' Ha H; match type of H with forall top, has ?n' _ _ _ _ => shift n' Ha end ].

    (* A check: one goal for the case where it succeeds, and one for the panic *)
    Ltac check event H E :=
        eapply emits_check;
        [ exact check_global | exact check_defined | exact panic_host | apply H
        | apply event
        | intros E; try rewrite E
        | intros E; try rewrite E ].

    (** *** The emitter's helper functions *)

    (* What is known about the result of a term *)
    Definition repr_ok (v : Value) (re : Rep * exp typ) (n : Z) (env : locals) : Prop :=
        exists d, value_rel (fst re) v d /\
                  (fst re <> R_Unit -> has n env (Some (dtyp_of_rep (fst re))) (snd re) d).

    Lemma repr_ok_mono : forall v re n n' env env',
        n <= n' -> agree n env env' -> repr_ok v re n env -> repr_ok v re n' env'.
    Proof. intros * Hn Ha (d & Hd & H). exists d. split; [exact Hd |]. intros Hr. eapply has_mono; eauto. Qed.

    Lemma emits_result : forall r e v d n env,
        value_rel r v d -> has n env (Some (dtyp_of_rep r)) e d ->
        emits (ret (r, e)) (Ret v) n env repr_ok.
    Proof. intros * Hd He. apply emits_ret. exists d. split; [exact Hd |]. intros _. exact He. Qed.

    Lemma emits_bin_op : forall op v1 r1 e1 v2 r2 e2 n env,
        repr_ok v1 (r1, e1) n env -> repr_ok v2 (r2, e2) n env ->
        emits (emit_bin_op op r1 e1 r2 e2) (denote_bin_op op v1 v2) n env repr_ok.
    Proof.
        intros [] * (d1 & Hv1 & He1) (d2 & Hv2 & He2). cbn [fst snd emit_bin_op] in *.
        inversion Hv1; subst; inversion Hv2; subst; try apply emits_error;
          specialize (He1 ltac:(discriminate)); specialize (He2 ltac:(discriminate)); cbn [dtyp_of_rep] in *;
          unfold denote_bin_op; cbn [eval_bin_op val_term emit_add].
        - (* I64 *)
          op has_ibinop eval_add as sum Hsum.
          op has_icmp eval_slt as less Hless.
          op has_icmp eval_slt as neg Hneg.
          op has_icmp eval_eq_bool as ok Hok.
          rewrite (signed_repr_fits 64 0), <- no_overflow_correct in Hok by (unfold fits; lia).
          check ER_Overflow Hok E.
          + eapply emits_result; [apply VR_I64 | apply Hsum].
          + eexists. cbn. unfold ITree.trigger. rewrite Eqit.bind_vis. reflexivity.
        - (* U64 *)
          op has_ibinop eval_add as sum Hsum.
          op has_icmp eval_uge as ok Hok.
          rewrite <- no_carry_correct in Hok.
          check ER_Overflow Hok E.
          + eapply emits_result; [apply VR_U64 | apply Hsum].
          + eexists. cbn. unfold ITree.trigger. rewrite Eqit.bind_vis. reflexivity.
        - (* F64 *)
          op has_fbinop eval_fadd as sum Hsum.
          eapply emits_result; [| apply Hsum].
          apply VR_F64, add_same; assumption.
    Qed.

    (** *** Casts *)

    Lemma emits_f64_in_range : forall A B s e f (k : exp typ -> Emit A) (t : itree AllE B) n env Q,
        has n env (Some (DTYPE_FP FP_double : dtyp)) e (dvD f) ->
        (forall x n' env', n <= n' -> agree n env env' -> (forall top, has n' env' top x (dvB (in_range s f))) ->
            emits (k x) t n' env' Q) ->
        emits (bind (emit_f64_in_range s e) k) t n env Q.
    Proof.
        intros * He Hk. unfold emit_f64_in_range.
        apply emits_assoc. op has_fcmp (eval_fcmp_ordered FOge Integers.Cge) as ge Hge.
        apply emits_assoc. op has_fcmp (eval_fcmp_ordered FOlt Integers.Clt) as lt Hlt.
        op has_ibinop eval_and as x Hx.
        eapply Hk; [| | exact Hx]; [lia | agrees].
    Qed.

    Lemma emits_f64_round_trip : forall A B s e f (k : exp typ * exp typ -> Emit A) (t : itree AllE B) n env Q,
        has n env (Some (DTYPE_FP FP_double : dtyp)) e (dvD f) ->
        (forall i same di dsame n' env', n <= n' -> agree n env env' ->
            (forall top, has n' env' top i di) -> (forall top, has n' env' top same dsame) ->
            (in_range s f = true -> exists z, ZofB 53 1024 f = Some z /\ int_min s <= z < int_end s /\
                                          di = dvI 64 (Integers.repr z) /\ dsame = dvB (round_trips f)) ->
            emits (k (i, same)) t n' env' Q) ->
        emits (bind (emit_f64_round_trip s e) k) t n env Q.
    Proof.
        intros * He Hk. unfold emit_f64_round_trip.
        destruct (eval_f64_to_int_any s f) as (di & Hdi & Hdi').
        assert (Hback : exists db, convert_pure (conv_int_to_f64 s) (DTYPE_I 64) di (DTYPE_FP FP_double) = raise_ret db /\
                          ((di = DVALUE_Base DVALUE_Poison /\ db = DVALUE_Base DVALUE_Poison) \/
                           exists x, di = dvI 64 x /\ db = dvD (f64_of_Z (int_val s x)))).
        { destruct Hdi' as [-> | [x ->]].
          - eexists. split; [destruct s; reflexivity | left; split; reflexivity].
          - eexists. split; [apply eval_int_to_f64 | right; exists x; split; reflexivity]. }
        destruct Hback as (db & Hdb & Hdb').
        assert (Hsame : exists ds, eval_fcmp FOeq db (dvD f) = raise_ret ds /\
                          forall x, di = dvI 64 x -> ds = dvB (Float.cmp Integers.Ceq (f64_of_Z (int_val s x)) f)).
        { destruct Hdb' as [[-> ->] | (x & -> & ->)].
          - eexists. split; [reflexivity | intros x E; discriminate].
          - eexists. split; [apply (eval_fcmp_ordered FOeq Integers.Ceq); reflexivity |].
            intros x' E. assert (x = x') by (injection E; intros; apply (inj_pair2_eq_dec _ Pos.eq_dec) in H; exact H).
            subst x'. reflexivity. }
        destruct Hsame as (ds & Hds & Hds').
        apply emits_assoc. conv Hdi as i Hi.
        apply emits_assoc. conv Hdb as back Hb.
        apply emits_assoc. op has_fcmp Hds as same Hs.
        apply emits_ret_bind.
        eapply (Hk i same di ds); [| | exact Hi | exact Hs |]; [lia | agrees |].
        intros Hin. destruct (in_range_ZofB s f Hin) as (z & Hz & Hrange).
          rewrite (eval_f64_to_int s f z Hz Hrange) in Hdi. injection Hdi as Hdi.
          exists z. split; [exact Hz |]. split; [exact Hrange |]. split; [symmetry; exact Hdi |].
          rewrite (Hds' _ (Logic.eq_sym Hdi)), int_val_repr by exact Hrange. unfold round_trips. rewrite Hz. reflexivity.
    Qed.

    (* The result of a cast which may be inexact *)
    Lemma inexact_vis : exists k', denote_eval_result EvalInexact ≈ Vis (inl1 (inl1 Inexact)) k'.
    Proof. eexists. cbn. unfold ITree.trigger. rewrite Eqit.bind_vis. reflexivity. Qed.

    Lemma emits_f64_to_int : forall s f f' e n env,
        same_f64 f f' ->
        has n env (Some (DTYPE_FP FP_double : dtyp)) e (dvD f') ->
        emits (emit_f64_to_int s e)
            (denote_eval_result
                match f64_to_int f with
                | Some z => match int_of_Z s z with Some i => EvalOk (v_int s i) | None => EvalInexact end
                | None => EvalInexact
                end) n env repr_ok.
    Proof.
        intros * Hf He. unfold emit_f64_to_int.
        rewrite (f64_to_int_same Hf).
        pose proof (f64_to_int_correct s f') as Hcast.
        apply emits_f64_in_range with (f := f'); [exact He |]. intros in_range n1 env1 Hn1 Ha1 Hr. shift n1 Ha1.
        apply emits_f64_round_trip with (f := f'); [exact He |]. intros i same di ds n2 env2 Hn2 Ha2 Hi Hs Hspec. shift n2 Ha2.
        cbv beta iota.
        select Hr Hs has_bool as ok Hok.
        assert (Hok' : (if EmitFloats.in_range s f' then ds else dvB false)
                       = dvB (if EmitFloats.in_range s f' then round_trips f' else false)).
        { destruct (EmitFloats.in_range s f'); [| reflexivity].
          destruct (Hspec eq_refl) as (z & _ & _ & _ & ->). reflexivity. }
        rewrite Hok' in Hok.
        check ER_Inexact Hok E; rewrite E in Hcast.
        - destruct (EmitFloats.in_range s f'); [| discriminate]. destruct (Hspec eq_refl) as (z & Hz & _ & -> & _).
          rewrite Hz in Hcast. cbn [option_map] in Hcast.
          destruct (f64_to_int f') as [z' |]; [| discriminate]. rewrite Hcast.
          eapply emits_result; [apply value_rel_int | apply Hi].
        - destruct (f64_to_int f') as [z' |]; [rewrite Hcast |]; apply inexact_vis.
    Qed.

    Lemma emits_int_to_f64 : forall s (x : @Integers.bit_int 64) e n env,
        has n env (Some (DTYPE_I 64 : dtyp)) e (dvI 64 x) ->
        emits (emit_int_to_f64 s e)
            (denote_eval_result match int_to_f64 (int_val s x) with Some f => EvalOk (v_f64 f) | None => EvalInexact end)
            n env repr_ok.
    Proof.
        intros * He. unfold emit_int_to_f64.
        pose proof (int_val_range s x) as Hz.
        conv eval_int_to_f64 as f Hf.
        set (z := int_val s x) in *.
        op has_fcmp (eval_fcmp_ordered FOlt Integers.Clt) as in_range Hr.
        destruct (eval_f64_to_int_any s (f64_of_Z z)) as (db & Hdb & Hdb').
        conv Hdb as back Hback.
        assert (Hsame : exists ds, eval_icmp false LLVMAst.Eq db (dvI 64 x) = raise_ret ds /\
                          forall y, db = dvI 64 y -> ds = dvB (int_val s y =? z)).
        { destruct Hdb' as [-> | [y ->]].
          - eexists. split; [reflexivity | intros y E; discriminate].
          - eexists. split; [apply (eval_eq_int s) |].
            intros y' E. assert (y = y') by (injection E; intros E'; apply (inj_pair2_eq_dec _ Pos.eq_dec) in E'; exact E').
            subst y'. reflexivity. }
        destruct Hsame as (ds & Hds & Hds').
        op has_icmp Hds as same Hs.
        select Hr Hs has_bool as ok Hok.
        pose proof (int_to_f64_correct s z Hz) as Hcast.
        assert (Hok' : (if Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (int_end s)) then ds else dvB false)
                       = dvB (if Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (int_end s))
                              then match ZofB 53 1024 (f64_of_Z z) with Some z' => z' =? z | None => false end
                              else false)).
        { destruct (Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (int_end s))) eqn:Hlt; [| reflexivity].
          destruct (int_to_f64_ZofB s z Hz Hlt) as (z' & Hz' & Hrange').
          rewrite (eval_f64_to_int s _ z' Hz' Hrange') in Hdb. injection Hdb as Hdb.
          rewrite (Hds' _ (Logic.eq_sym Hdb)), int_val_repr, Hz' by exact Hrange'. reflexivity. }
        rewrite Hok' in Hok.
        check ER_Inexact Hok E; rewrite E in Hcast; rewrite Hcast.
        - eapply emits_result; [apply VR_F64; left; reflexivity | apply Hf].
        - apply inexact_vis.
    Qed.

    Lemma emits_change_sign : forall s (x : @Integers.bit_int 64) e i n env,
        i = (if 0 <=? Integers.signed x then Some x else None) ->
        has n env (Some (DTYPE_I 64 : dtyp)) e (dvI 64 x) ->
        emits (emit_change_sign (rep_of_int s) e)
            (denote_eval_result match i with Some y => EvalOk (v_int s y) | None => EvalInexact end) n env repr_ok.
    Proof.
        intros * -> He. unfold emit_change_sign.
        op has_icmp eval_sge as ok Hok.
        rewrite (signed_repr_fits 64 0) in Hok by (unfold fits; lia).
        check ER_Inexact Hok E.
        - eapply emits_result; [apply value_rel_int |]. destruct s; exact He.
        - apply inexact_vis.
    Qed.

    Lemma emits_cast : forall ty v r e n env,
        repr_ok v (r, e) n env -> emits (emit_cast ty r e) (denote_cast ty v) n env repr_ok.
    Proof.
        intros * (d & Hv & He). cbn [fst snd] in *.
        inversion Hv; subst; destruct ty; try apply emits_error; try specialize (He ltac:(discriminate)); cbn [dtyp_of_rep] in *.
        - (* unit to unit *)
          apply emits_ret. exists (DVALUE_Base DVALUE_None). split; [apply VR_Unit | intros H; contradiction H; reflexivity].
        - (* bool to bool *)
          eapply emits_result; [exact Hv | exact He].
        - (* I64 to F64 *)
          apply (emits_int_to_f64 (s := Signed)), He.
        - (* I64 to I64 *)
          eapply emits_result; [exact Hv | exact He].
        - (* I64 to U64 *)
          exact (emits_change_sign Unsigned (proj2 (change_sign_correct x)) He).
        - (* U64 to F64 *)
          apply (emits_int_to_f64 (s := Unsigned)), He.
        - (* U64 to I64 *)
          exact (emits_change_sign Signed (proj1 (change_sign_correct x)) He).
        - (* U64 to U64 *)
          eapply emits_result; [exact Hv | exact He].
        - (* F64 to F64 *)
          eapply emits_result; [exact Hv | exact He].
        - (* F64 to I64 *)
          match goal with H : same_f64 _ _ |- _ => exact (emits_f64_to_int (s := Signed) H He) end.
        - (* F64 to U64 *)
          match goal with H : same_f64 _ _ |- _ => exact (emits_f64_to_int (s := Unsigned) H He) end.
    Qed.

    (** *** Structs and arrays *)

    (* What is known about operands still holds after more instructions *)
    Lemma has_all_mono : forall n n' env env' (elems : list (typ * exp typ)) ds, n <= n' -> agree n env env' ->
        Forall2 (fun el d => has n env (Some (typ_to_dtyp [] (fst el))) (snd el) d) elems ds ->
        Forall2 (fun el d => has n' env' (Some (typ_to_dtyp [] (fst el))) (snd el) d) elems ds.
    Proof. intros * Hn Ha H. eapply Forall2_impl; [| exact H]. intros el d Hd. eapply has_mono; eauto. Qed.

    (* The inserts which build a struct or an array. mk is [DVALUE_Struct false] or
       [DVALUE_Array false], and the hypothesis about [insert_value] is [insert_struct] or
       [insert_array]. *)
    Lemma emits_inserts : forall A B (kont : exp typ -> Emit A) (u : itree AllE B) Q t dt (mk : list dvalue -> dvalue) total,
        typ_to_dtyp [] t = dt ->
        (forall done d rest, (length done + S rest)%nat = total ->
            insert_value dt (partial mk done (S rest)) d [Z.of_nat (length done)]
            = raise_ret (partial mk (done ++ [d]) rest)) ->
        forall elems ds done agg k n env,
        k = Z.of_nat (length done) ->
        (length done + length elems)%nat = total ->
        has n env (Some dt) agg (partial mk done (length elems)) ->
        Forall2 (fun el d => has n env (Some (typ_to_dtyp [] (fst el))) (snd el) d) elems ds ->
        (forall x n' env', n <= n' -> agree n env env' ->
            has n' env' (Some dt) x (partial mk (done ++ ds) 0) -> emits (kont x) u n' env' Q) ->
        emits (bind (emit_inserts t agg k elems) kont) u n env Q.
    Proof.
        intros * Hdt Hins. induction elems as [| [te e] elems IH]; intros ds done agg k n env Hk Htotal Hagg Hds Hkont;
          inversion Hds as [| ? d ? ds' Hd Hds']; subst; cbn [emit_inserts length] in *.
        - apply emits_ret_bind. apply Hkont; [lia | apply agree_refl |]. rewrite app_nil_r. exact Hagg.
        - apply emits_assoc. eapply emits_op.
          + eapply has_insertvalue; [reflexivity | reflexivity | exact Hagg | exact Hd |].
            apply Hins. reflexivity.
          + intros x env' Ha Hx.
            eapply IH with (done := (done ++ [d])%list).
            * rewrite length_app. cbn [length]. lia.
            * rewrite length_app. cbn [length]. lia.
            * apply Hx.
            * eapply has_all_mono; [| exact Ha | exact Hds']. lia.
            * intros x' n' env'' Hn' Ha' Hx'.
              apply Hkont; [lia | eapply agree_trans; [| exact Ha | exact Ha']; lia |].
              rewrite <- app_assoc in Hx'. exact Hx'.
    Qed.

    (* What is known about the members of a struct, and about the elements of an array,
       after the code which computes them *)
    Definition members_ok (vs : list (Value * name)) (ms : list (Rep * exp typ * name)) (n : Z) (env : locals) : Prop :=
        Forall2 (fun (v : Value * name) (m : Rep * exp typ * name) => snd v = snd m /\ repr_ok (fst v) (fst m) n env) vs ms.

    Definition elems_ok (vs : list Value) (es : list (Rep * exp typ)) (n : Z) (env : locals) : Prop :=
        Forall2 (fun v re => repr_ok v re n env) vs es.

    Lemma members_values : forall vs ms n env,
        members_ok vs ms n env -> existsb (fun m => is_unit (fst (fst m))) ms = false ->
        exists ds, members_rel (map (fun m => (fst (fst m), snd m)) ms) vs ds /\
                   Forall2 (fun el d => has n env (Some (typ_to_dtyp [] (fst el))) (snd el) d)
                       (map (fun m => (typ_of_rep (fst (fst m)), snd (fst m))) ms) ds.
    Proof.
        intros * H. induction H as [| [v x] [[r e] x'] vs ms [Hx (d & Hd & He)] _ IH]; intros Hunit.
        - exists []. split; constructor.
        - cbn [existsb fst snd] in *. apply orb_false_iff in Hunit as [Hr Hunit].
          destruct (IH Hunit) as (ds & Hrel & Hhas). subst x'.
          exists (d :: ds). split; [constructor; assumption |].
          cbn [map fst snd]. constructor; [| exact Hhas]. cbn [fst snd]. rewrite typ_to_dtyp_rep.
          apply He. intros ->. discriminate.
    Qed.

    Lemma emits_struct : forall vs ms n env,
        members_ok vs ms n env -> emits (emit_struct ms) (Ret (struct_of_values vs)) n env repr_ok.
    Proof.
        intros * H. unfold emit_struct.
        destruct (negb _); [apply emits_error |].
        destruct (existsb _ ms) eqn:Hunit; [apply emits_error |].
        destruct (members_values H Hunit) as (ds & Hrel & Hhas). cbv zeta.
        destruct ms as [| m ms0]; cbv iota.
        - inversion Hrel; subst. eapply emits_result; [apply VR_Struct; constructor | apply has_empty_struct].
        - remember (m :: ms0) as ms eqn:Ems in *.
          assert (Hds : ds <> []) by (intros ->; subst ms; inversion Hhas).
          unfold emit_aggregate.
          eapply emits_inserts with (mk := DVALUE_Struct false) (done := []) (ds := ds) (total := length ms);
            [apply typ_to_dtyp_rep | | reflexivity | | apply has_poison | exact Hhas |].
          + intros done d rest Hlen. cbn [dtyp_of_rep]. apply insert_struct.
            rewrite !length_map. symmetry. exact Hlen.
          + cbn [length]. rewrite length_map. reflexivity.
          + intros x n' env' Hn' Ha' Hx. destruct ds as [| d ds]; [contradiction |].
            cbn [app partial] in Hx. rewrite app_nil_r in Hx.
            eapply emits_result; [apply VR_Struct; exact Hrel | exact Hx].
    Qed.

    Lemma elems_values : forall r vs es n env,
        elems_ok vs es n env -> r <> R_Unit -> Forall (fun el : Rep * exp typ => fst el = r) es ->
        exists ds, Forall2 (value_rel r) vs ds /\
                   Forall2 (fun el d => has n env (Some (typ_to_dtyp [] (fst el))) (snd el) d)
                       (map (fun el : Rep * exp typ => (typ_of_rep r, snd el)) es) ds.
    Proof.
        intros * H Hr. induction H as [| v [r' e] vs es (d & Hd & He) _ IH]; intros Hsame.
        - exists []. split; constructor.
        - apply Forall_cons_iff in Hsame as [Hr' Hsame']. cbn [fst snd] in *. subst r'.
          destruct (IH Hsame') as (ds & Hrel & Hhas).
          exists (d :: ds). split; [constructor; assumption |].
          cbn [map]. constructor; [| exact Hhas]. cbn [fst snd]. rewrite typ_to_dtyp_rep. apply He, Hr.
    Qed.

    Lemma emits_array : forall vs es n env,
        elems_ok vs es n env -> emits (emit_array es) (Ret (array_of_values vs)) n env repr_ok.
    Proof.
        intros * H. unfold emit_array.
        destruct es as [| [r e0] es0]; [apply emits_error |]. cbv beta iota.
        destruct (is_unit r) eqn:Hunit; [apply emits_error |].
        destruct (forallb _ _) eqn:Hsame; [| apply emits_error].
        remember ((r, e0) :: es0) as es eqn:Ees in *.
        assert (Hr : r <> R_Unit) by (intros ->; discriminate).
        assert (Hall : Forall (fun el : Rep * exp typ => fst el = r) es).
        { apply Forall_forall. intros el Hin. rewrite forallb_forall in Hsame. specialize (Hsame el Hin).
          destruct (Rep_eq_dec (fst el) r); [assumption | discriminate]. }
        destruct (elems_values H Hr Hall) as (ds & Hrel & Hhas).
        assert (Hlen : length vs = length es) by (eapply Forall2_length; exact H).
        cbv zeta. unfold emit_aggregate.
        eapply emits_inserts with (mk := DVALUE_Array false) (done := []) (ds := ds) (total := length es);
          [apply typ_to_dtyp_rep | | reflexivity | | apply has_poison | exact Hhas |].
        + intros done d rest Hl. cbn [dtyp_of_rep]. rewrite <- Hl. apply insert_array.
        + cbn [length]. rewrite length_map. reflexivity.
        + intros x n' env' Hn' Ha' Hx. destruct ds as [| d ds]; [subst es; inversion Hhas |].
          cbn [app partial] in Hx. rewrite app_nil_r in Hx.
          eapply emits_result; [| exact Hx]. rewrite <- Hlen. apply VR_Array, Hrel.
    Qed.

    Lemma emits_struct_elim : forall v r e x n env,
        repr_ok v (r, e) n env ->
        emits (emit_struct_elim r e x)
            (match get_member v x with Some v' => Ret v' | None => denote_eval_result EvalIllTyped end)
            n env repr_ok.
    Proof.
        intros * (d & Hv & He). cbn [fst snd] in *.
        destruct r as [| | | | | rs | r len]; try apply emits_error.
        cbn [emit_struct_elim].
        destruct (find_member rs x 0) as [[k r'] |] eqn:Hfind; [| apply emits_error].
        specialize (He ltac:(discriminate)).
        inversion Hv; subst.
        match goal with Hrel : members_rel _ _ _ |- _ =>
          destruct (find_member_spec Hrel _ _ Hfind) as (i & v' & d' & -> & Hi & Hd' & Hv' & Hfv)
        end.
        rewrite get_member_struct, Hfv.
        eapply emits_op.
        - eapply has_extractvalue; [apply typ_to_dtyp_rep | exact He |].
          cbn [dtyp_of_rep]. rewrite Z.add_0_l. apply extract_struct; [rewrite length_map; exact Hi | exact Hd'].
        - intros y env' Ha Hy. eapply emits_result; [exact Hv' | apply Hy].
    Qed.

    (* The selects which find an element: afterwards, if the index is from k to k + m, then
       the result is the element at the index *)
    Lemma emits_select_elem : forall A B (u : itree AllE B) Q r len arr idx ds (x : @Integers.bit_int 64) m
          (kont : exp typ -> Emit A) k n env,
        has n env (Some (dtyp_of_rep (R_Array r len))) arr (DVALUE_Array false ds) ->
        has n env (Some (DTYPE_I 64 : dtyp)) idx (dvI 64 x) ->
        0 <= k -> k + Z.of_nat m < 2 ^ 63 -> Z.of_nat (length ds) = k + Z.of_nat m + 1 ->
        (forall e v n' env', n <= n' -> agree n env env' -> (forall top, has n' env' top e v) ->
            (k <= Integers.signed x <= k + Z.of_nat m -> nth_error ds (Z.to_nat (Integers.signed x)) = Some v) ->
            emits (kont e) u n' env' Q) ->
        emits (bind (emit_select_elem (typ_of_rep (R_Array r len)) (typ_of_rep r) arr idx k m) kont) u n env Q.
    Proof.
        intros A B u Q r len arr idx ds x m.
        induction m as [| m IH]; intros kont k n env Harr Hidx Hk Hmax Hlen Hkont; cbn [emit_select_elem].
        all: assert (Hdk : exists dk, nth_error ds (Z.to_nat k) = Some dk)
               by (destruct (nth_error ds (Z.to_nat k)) eqn:E; [eauto | apply nth_error_None in E; lia]).
        all: destruct Hdk as [dk Hdk].
        all: assert (Hextract : extract_value (dtyp_of_rep (R_Array r len)) (DVALUE_Array false ds) [k] = raise_ret dk)
               by (cbn [dtyp_of_rep]; rewrite <- (Z2Nat.id k) by exact Hk; apply extract_array; exact Hdk).
        - apply emits_assoc. eapply emits_op.
          + eapply has_extractvalue; [apply typ_to_dtyp_rep | exact Harr | exact Hextract].
          + intros here env' Ha Hhere. apply emits_ret_bind.
            apply (Hkont here dk); [lia | exact Ha | exact Hhere |].
            intros Hr. replace (Integers.signed x) with k by lia. exact Hdk.
        - apply emits_assoc.
          step (eapply has_extractvalue; [apply typ_to_dtyp_rep | exact Harr | exact Hextract]) as here Hhere.
          apply emits_assoc. eapply IH; [exact Harr | exact Hidx | lia | lia | lia |].
          intros later vl n1 env1 Hn1 Ha1 Hlater Hvl. shift n1 Ha1.
          apply emits_assoc.
          step (eapply has_icmp; [apply typ_to_dtyp_I | apply Hidx | apply has_int | apply eval_eq]) as is_here His.
          rewrite (signed_repr_fits 64 k) in His by (unfold fits; change (Z.pos 64 - 1) with 63; lia).
          eapply emits_op.
          + eapply has_select_at; [apply typ_to_dtyp_rep | apply His | apply Hhere | apply Hlater].
          + intros e env3 Ha3 He.
            apply (Hkont e (if Integers.signed x =? k then dk else vl)); [lia | agrees | exact He |].
            intros Hr. destruct (Z.eqb_spec (Integers.signed x) k) as [-> | Hne]; [exact Hdk | apply Hvl; lia].
    Qed.

    Lemma out_of_bounds_vis : exists k', denote_eval_result EvalOutOfBounds ≈ Vis (inl1 (inl1 OutOfBounds)) k'.
    Proof. eexists. cbn. unfold ITree.trigger. rewrite Eqit.bind_vis. reflexivity. Qed.

    Lemma emits_array_elim : forall va ra ea vi ri ei n env,
        repr_ok va (ra, ea) n env -> repr_ok vi (ri, ei) n env ->
        emits (emit_array_elim ra ea ri ei) (denote_eval_result (eval_array_elim va vi)) n env repr_ok.
    Proof.
        intros * (da & Hva & Hea) (di & Hvi & Hei). cbn [fst snd] in *.
        destruct ra as [| | | | | rs | r len]; try apply emits_error.
        destruct len as [| m]; destruct ri; try apply emits_error.
        specialize (Hea ltac:(discriminate)). specialize (Hei ltac:(discriminate)).
        inversion Hva; subst. inversion Hvi; subst.
        match goal with H : Forall2 (value_rel r) _ _ |- _ => rename H into Hrel end.
        match goal with H : length _ = S m |- _ => rename H into Hlen end.
        rewrite Hlen. cbn [emit_array_elim dtyp_of_rep] in *.
        destruct (fits_i64 (Z.of_nat (S m))) eqn:Hfits; [| apply emits_error].
        assert (Hm : 0 < Z.of_nat (S m) < 2 ^ 63).
        { unfold fits_i64 in Hfits. apply andb_true_iff in Hfits as [_ Hhi]. apply Z.ltb_lt in Hhi. lia. }
        unfold eval_array_elim. rewrite array_elems_array. cbn [val_term]. cbv zeta. rewrite Hlen.
        pose proof (index_check_correct x _ Hm) as Hc. cbv zeta in Hc. destruct Hc as [Hsigned Hcheck].
        op has_icmp eval_slt as neg Hneg.
        rewrite (signed_repr_fits 64 0) in Hneg by (unfold fits; lia).
        op has_ibinop eval_add as from_end Hfe.
        step (eapply has_select_at; [apply typ_to_dtyp_I | apply Hneg | apply Hfe | apply Hei]) as pos Hpos.
        match type of Hpos with forall top, has ?n' ?env' top _ _ =>
          assert (Hpx : forall top, has n' env' top pos
                          (dvI 64 (if Integers.signed x <? 0 then Integers.add x (Integers.repr (Z.of_nat (S m))) else x)))
            by (intros top; specialize (Hpos top); destruct (Integers.signed x <? 0); exact Hpos)
        end.
        clear Hpos.
        op has_icmp eval_ult as ok Hok.
        rewrite Hcheck in Hok.
        check ER_OutOfBounds Hok E.
        - apply andb_true_iff in E as [Elo Ehi]. apply Z.leb_le in Elo. apply Z.ltb_lt in Ehi.
          match goal with |- context [nth_error vs ?i] =>
            destruct (nth_error vs i) as [v |] eqn:Hv; [| apply nth_error_None in Hv; lia]
          end.
          destruct (Forall2_nth _ Hrel Hv) as (d & Hd & Hvd).
          cbn [denote_eval_result].
          eapply emits_select_elem with (ds := ds); [exact Hea | apply Hpx | lia | lia | |].
          + transitivity (Z.of_nat (length vs)); [f_equal; symmetry; exact (Forall2_length Hrel) | lia].
          + intros e v' n' env' Hn' Ha' He' Hnth. rewrite Hsigned in Hnth. specialize (Hnth ltac:(lia)).
            assert (Ev : Some v' = Some d) by exact (Logic.eq_trans (Logic.eq_sym Hnth) Hd).
            injection Ev as ->.
            eapply emits_result; [exact Hvd | apply He'].
        - apply out_of_bounds_vis.
    Qed.

    (** *** Telemetry values *)

    (* The temporaries xs have the bytes which a telemetry read loaded *)
    Definition has_bytes (n : Z) (env : locals) (xs : list (exp typ)) (bytes : list (@Integers.bit_int 8)) : Prop :=
        Forall2 (fun x b => forall top, has n env top x (dv_byte b)) xs bytes.

    Lemma has_bytes_mono : forall n n' env env' xs bytes,
        n <= n' -> agree n env env' -> has_bytes n env xs bytes -> has_bytes n' env' xs bytes.
    Proof.
        intros * Hn Ha H. induction H as [| x b xs bytes Hx _ IH]; constructor; [| exact IH].
        intros top. eapply has_mono; [exact Hn | exact Ha | apply Hx].
    Qed.

    (* What is known about the bytes still holds after one more instruction *)
    Ltac shift_bytes :=
        match goal with
        | Ha : agree ?n ?env ?env', H : has_bytes ?n ?env ?xs ?bytes |- emits _ _ ?n' ?env' _ =>
            let H' := fresh in
            assert (H' : has_bytes n' env' xs bytes) by (eapply has_bytes_mono; [| exact Ha | exact H]; lia);
            clear H; rename H' into H
        end.

    (* The number whose bytes, highest first, are the temporaries xs *)
    Lemma emits_big_endian : forall xs bytes acc a n env,
        has_bytes n env xs bytes ->
        has n env (Some (DTYPE_I 64 : dtyp)) acc (dvI 64 (Integers.repr a)) ->
        emits (emit_big_endian acc xs) (Ret tt : itree AllE unit) n env
            (fun _ x n' env' =>
                has n' env' (Some (DTYPE_I 64 : dtyp)) x
                    (dvI 64 (Integers.repr (fold_left (fun z b => z * 256 + Integers.unsigned b) bytes a)))).
    Proof.
        induction xs as [| x xs IH]; intros bytes acc a n env Hxs Hacc;
          inversion Hxs as [| x' b xs' bytes' Hx Hrest]; subst; cbn [emit_big_endian fold_left].
        - apply emits_ret. exact Hacc.
        - change (has_bytes n env xs bytes') in Hrest.
          conv eval_zext8 as low Hlow. shift_bytes.
          op has_ibinop eval_mul64 as high Hhigh. shift_bytes.
          op has_ibinop eval_add as acc' Hacc'. shift_bytes.
          rewrite big_endian_step in Hacc'.
          apply IH; [exact Hrest | apply Hacc'].
    Qed.

    Lemma has_bits_to_f64 : forall n env top a x,
        has n env (Some (DTYPE_I 64 : dtyp)) a (dvI 64 x) ->
        has n env top (OP_Conversion CONV_Bitcast i64 a double) (dvD (Float.of_bits x)).
    Proof.
        intros * Ha p env' H. destruct (bitcast_i64_double x) as (bytes & Hb & Hv).
        change (cv_exp (OP_Conversion CONV_Bitcast i64 a double))
          with (OP_Conversion CONV_Bitcast (typ_to_dtyp [] i64) (cv_exp a) (typ_to_dtyp [] double) : exp dtyp).
        unfold i64, double. rewrite typ_to_dtyp_I, typ_to_dtyp_double.
        eapply ev_bitcast; [apply Ha, H | reflexivity | reflexivity | exact Hb | exact Hv].
    Qed.

    (* The tree `Ret v`, as a tree which returns nothing and then returns v *)
    Ltac split_ret :=
        match goal with |- emits _ (Ret ?v) _ _ _ =>
          apply emits_eutt with (t' := ITree.bind (Ret tt : itree AllE unit) (fun _ => Ret v));
            [rewrite Eqit.bind_ret_l; reflexivity |]
        end.

    (* The value whose serialization the temporaries xs have *)
    Lemma emits_deserialize : forall ty v bytes xs n env,
        serializes ty v bytes ->
        has_bytes n env xs bytes ->
        emits (emit_deserialize ty xs) (Ret v : itree AllE Value) n env repr_ok.
    Proof.
        intros * Hser Hxs. destruct Hser as [b | x | x | f].
        - (* a bool is the true byte or the false byte, so the check of the byte passes *)
          inversion Hxs as [| x b' xs' bytes' Hx Hnil]; subst. inversion Hnil; subst. cbn [emit_deserialize].
          op has_icmp eval_eq as is_true Htrue. rewrite bool_byte_true in Htrue.
          op has_icmp eval_eq as is_false Hfalse. rewrite bool_byte_false in Hfalse.
          op has_ibinop eval_or as ok Hok. rewrite orb_negb_r in Hok.
          eapply emits_check_true; [exact check_global | exact check_defined | apply Hok |].
          eapply emits_result; [apply value_rel_bool | apply Htrue].
        - pose proof (Integers.unsigned_range x) as Hr.
          replace (@Integers.modulus 64) with two64 in Hr by (vm_compute; reflexivity).
          cbn [emit_deserialize].
          split_ret.
          eapply emits_bind; [apply emits_big_endian with (a := 0); [exact Hxs | apply has_int] |].
          intros u e n1 env1 _ _ He. cbv beta in He. rewrite (big_endian_value Hr), Integers.repr_unsigned in He.
          eapply emits_result; [apply VR_I64 | exact He].
        - pose proof (Integers.unsigned_range x) as Hr.
          replace (@Integers.modulus 64) with two64 in Hr by (vm_compute; reflexivity).
          cbn [emit_deserialize].
          split_ret.
          eapply emits_bind; [apply emits_big_endian with (a := 0); [exact Hxs | apply has_int] |].
          intros u e n1 env1 _ _ He. cbv beta in He. rewrite (big_endian_value Hr), Integers.repr_unsigned in He.
          eapply emits_result; [apply VR_U64 | exact He].
        - (* the bits of the double, which the bitcast reads as a double *)
          pose proof (Integers.unsigned_range (Float.to_bits f)) as Hr.
          replace (@Integers.modulus 64) with two64 in Hr by (vm_compute; reflexivity).
          cbn [emit_deserialize].
          split_ret.
          eapply emits_bind; [apply emits_big_endian with (a := 0); [exact Hxs | apply has_int] |].
          intros u e n1 env1 _ _ He. cbv beta in He. rewrite (big_endian_value Hr), Integers.repr_unsigned in He.
          step (apply has_bits_to_f64; exact He) as fv Hf. rewrite Float.of_to_bits in Hf.
          eapply emits_result; [apply VR_F64; left; reflexivity | apply Hf].
    Qed.

    (* The members of a struct and the elements of an array, one after the other *)
    Lemma emits_members : forall ms,
        Forall (fun m => forall n env, emits (emit_term ctx (fst m)) (denote_term (fst m)) n env repr_ok) ms ->
        forall n env, emits (emit_members (emit_term ctx) ms) (denote_members denote_term ms) n env members_ok.
    Proof.
        induction 1 as [| [tm x] ms Hm _ IH]; intros n env.
        - apply emits_ret. constructor.
        - change (emit_members (emit_term ctx) ((tm, x) :: ms))
            with (bind (emit_term ctx tm) (fun re : Rep * exp typ =>
                    let '(r, e) := re in
                    bind (emit_members (emit_term ctx) ms) (fun rest => ret ((r, e, x) :: rest)))).
          change (denote_members denote_term ((tm, x) :: ms))
            with (ITree.bind (denote_term tm) (fun v =>
                    ITree.bind (denote_members denote_term ms) (fun vs => Ret ((v, x) :: vs)))).
          eapply emits_bind; [apply Hm |]. intros v [r e] n1 env1 Hn1 Ha1 H1.
          eapply emits_bind; [apply IH |]. intros vs rest n2 env2 Hn2 Ha2 H2.
          apply emits_ret. constructor; [| exact H2].
          split; [reflexivity | eapply repr_ok_mono; [exact Hn2 | exact Ha2 | exact H1]].
    Qed.

    Lemma emits_elems : forall es,
        Forall (fun tm => forall n env, emits (emit_term ctx tm) (denote_term tm) n env repr_ok) es ->
        forall n env, emits (emit_elems (emit_term ctx) es) (denote_elems denote_term es) n env elems_ok.
    Proof.
        induction 1 as [| tm es Hm _ IH]; intros n env.
        - apply emits_ret. constructor.
        - change (emit_elems (emit_term ctx) (tm :: es))
            with (bind (emit_term ctx tm) (fun re =>
                    bind (emit_elems (emit_term ctx) es) (fun rest => ret (re :: rest)))).
          change (denote_elems denote_term (tm :: es))
            with (ITree.bind (denote_term tm) (fun v =>
                    ITree.bind (denote_elems denote_term es) (fun vs => Ret (v :: vs)))).
          eapply emits_bind; [apply Hm |]. intros v re n1 env1 Hn1 Ha1 H1.
          eapply emits_bind; [apply IH |]. intros vs rest n2 env2 Hn2 Ha2 H2.
          apply emits_ret. constructor; [| exact H2].
          eapply repr_ok_mono; [exact Hn2 | exact Ha2 | exact H1].
    Qed.

    (** *** Terms *)

    (* A property of the elements whose sizes are within a bound on the largest size *)
    Lemma Forall_max : forall A (f : A -> Z) (P : A -> Prop) (l : list A) bound,
        fold_right (fun a size => Z.max (f a) size) 0 l <= bound ->
        Forall (fun a => f a <= bound -> P a) l -> Forall P l.
    Proof.
        intros * Hb H. induction H as [| a l Ha _ IH]; constructor; cbn [fold_right] in Hb.
        - apply Ha. lia.
        - apply IH. lia.
    Qed.

    (** The buffer for values has to be as big as the largest value which the term reads *)
    Theorem emits_term : forall t, max_tlm_size ctx t <= cap ->
        forall n env, emits (emit_term ctx t) (denote_term t) n env repr_ok.
    Proof.
        induction t as [| b | f | b | b | op t1 IHt1 t2 IHt2 | z | ty t IHt | ms IHms | es IHes | t IHt x | t IHt idx IHidx]
          using SyntacticTypingFacts.Term_ind'; intros Hcap n0 env; cbn [emit_term denote_term]; cbn [max_tlm_size] in Hcap.
        - apply emits_ret. exists (DVALUE_Base DVALUE_None). split; [apply VR_Unit | intros H; contradiction H; reflexivity].
        - eapply emits_result; [apply value_rel_bool | apply has_bool].
        - eapply emits_result; [apply VR_F64; left; reflexivity | apply has_f64].
        - eapply emits_result; [apply VR_I64 |]. rewrite <- (Integers.repr_signed b) at 2. apply has_int.
        - eapply emits_result; [apply VR_U64 |]. rewrite <- (Integers.repr_unsigned b) at 2. apply has_int.
        - specialize (IHt1 ltac:(lia)). specialize (IHt2 ltac:(lia)).
          eapply emits_bind; [apply IHt1 |]. intros v1 [r1 e1] n1 env1 Hn1 Ha1 H1.
          eapply emits_bind; [apply IHt2 |]. intros v2 [r2 e2] n2 env2 Hn2 Ha2 H2.
          apply emits_bin_op; [eapply repr_ok_mono; [exact Hn2 | exact Ha2 | exact H1] | exact H2].
        - (* a telemetry read: the bytes of the value, and then the value *)
          destruct (fits_i64 z) eqn:Hw; [| apply emits_error].
          destruct (ctx z) as [ty |] eqn:Hctx; [| apply emits_error].
          destruct (serialized_size ty) as [size |] eqn:Hsize; [| apply emits_error].
          assert (Hz : Integers.signed (@Integers.repr 64 z) = z).
          { apply andb_true_iff in Hw as [Hlo Hhi]. apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi.
            apply signed_repr_fits. unfold fits. change (Z.pos 64 - 1) with 63. lia. }
          apply emits_eutt with (t' := ITree.bind (ITree.trigger (inr1 (GetTlm z))) (fun v : Value => Ret v));
            [rewrite Eqit.bind_ret_r; reflexivity |].
          eapply emits_bind;
            [eapply emits_tlm_read; [exact check_global | exact check_defined | exact tlm_host | exact Hz | exact Hctx | exact Hsize | exact Hcap] |].
          intros v xs n1 env1 _ _ (bytes & Hser & Hxs). eapply emits_deserialize; [exact Hser | exact Hxs].
        - specialize (IHt ltac:(lia)).
          eapply emits_bind; [apply IHt |]. intros v [r e] n1 env1 _ _ H. apply emits_cast, H.
        - (* struct *)
          eapply emits_bind; [apply emits_members; exact (Forall_max (fun m : Term * name => max_tlm_size ctx (fst m)) _ Hcap IHms) |].
          intros vs ms' n1 env1 _ _ H. apply emits_struct, H.
        - (* array *)
          eapply emits_bind; [apply emits_elems; exact (Forall_max (max_tlm_size ctx) _ Hcap IHes) |].
          intros vs es' n1 env1 _ _ H. apply emits_array, H.
        - (* member of a struct *)
          specialize (IHt ltac:(lia)).
          eapply emits_bind; [apply IHt |]. intros v [r e] n1 env1 _ _ H. apply emits_struct_elim, H.
        - (* element of an array *)
          specialize (IHt ltac:(lia)). specialize (IHidx ltac:(lia)).
          eapply emits_bind; [apply IHt |]. intros va [ra ea] n1 env1 Hn1 Ha1 H1.
          eapply emits_bind; [apply IHidx |]. intros vi [ri ei] n2 env2 Hn2 Ha2 H2.
          apply emits_array_elim; [eapply repr_ok_mono; [exact Hn2 | exact Ha2 | exact H1] | exact H2].
    Qed.
End Terms.
