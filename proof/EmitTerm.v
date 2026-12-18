(** The code which [EmitLLVM] emits for a term does what the term does. *)

From Stdlib Require Import ZArith String List Lia Bool Eqdep_dec.
From Flocq Require Import IEEE754.Binary.
From ExtLib Require Import Structures.Maps Structures.Monads.
From ITree Require Import ITree ITreeFacts.
From Vellvm Require Import Floats IEEE754_extra Integers Syntax Utils Params Semantics Semantics.VellvmFloats Interfaces.Memory ParamsV IPtrInfinite.
From Vellvm Require Import Implementations.Memory Semantics.Operations.Conversion Numeric.Rocqlib.
From FpyCert Require Import VellvmRun Syntax State Denote EmitLLVM RelateFpyToLLVM EmitFloats EmitEval EmitLogic.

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

Lemma int_to_i64_fits : forall z, fits 64 z -> int_to_i64 z = Some (Integers.repr z).
Proof. intros * H. unfold int_to_i64. rewrite signed_repr_fits, Z.eqb_refl by exact H. reflexivity. Qed.

Lemma f64_to_int_same : forall f f', same_f64 f f' -> f64_to_int f = f64_to_int f'.
Proof. intros * [-> | [H H']]; [reflexivity |]. rewrite !nan_f64_to_int by assumption. reflexivity. Qed.

Lemma value_rel_bool : forall b, value_rel R_Bool (v_bool b) (dvB b).
Proof. intros []; [exact (VR_Bool true) | exact (VR_Bool false)]. Qed.

Lemma value_rel_int : forall w z, fits w z -> value_rel (R_Int w) (v_int z) (dvI w (Integers.repr z)).
Proof. intros * H. pose proof (VR_Int w (Integers.repr z)) as V. rewrite signed_repr_fits in V by exact H. exact V. Qed.

(** ** Sequences of instructions *)

Section Terms.
    Variable ctx : tlm_ctx.
    Variable prog : LLVMProgram.
    Variable fundefs : IntMap function_denotation.
    Variables (mem : memory) (fs : Framestack) (heap : Heap) (stk : stack) (globals : global_env).
    Variable varargs : option ptr.
    Variable check_addr : dvalue.
    Hypothesis check_global : Maps.lookup (Name "check") globals = Some check_addr.
    Hypothesis check_defined : lookup_defn check_addr fundefs = Some (denote_function D_check).
    Variable panic_addr : dvalue.
    Hypothesis panic_host : is_host_func prog fundefs globals "panic" panic_addr.
    Hypothesis tlm_host : forall ty name r, tlm_func ty = Some (name, r) -> exists f, is_host_func prog fundefs globals name f.

    Notation emits := (emits ctx prog fundefs mem fs heap stk globals varargs).
    Notation has := (has fundefs mem fs heap stk globals).
    Notation locals := (rmap dvalue).

    Lemma emits_ext : forall A B (m m' : Emit A) (t : itree AllE B) n env Q,
        (forall n, m n = m' n) -> emits m' t n env Q -> emits m t n env Q.
    Proof. intros * E H a c n' p Hm. rewrite E in Hm. exact (H a c n' p Hm). Qed.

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

    (* A check: one goal for the case where it succeeds, and one for the panic *)
    Ltac check event H E :=
        eapply emits_check;
        [ exact check_global | exact check_defined | exact panic_host | apply H
        | intros ? ?; apply event; assumption
        | intros E; try rewrite E
        | intros E; try rewrite E ].

    (** *** The emitter's helper functions *)

    Lemma emits_widen : forall A B from to e (x : @Integers.bit_int from) (k : exp typ -> Emit A) (t : itree AllE B) n env Q,
        (from <= to)%positive ->
        has n env (Some (DTYPE_I from : dtyp)) e (dvI from x) ->
        (forall a n' env', n <= n' -> agree n env env' ->
            has n' env' (Some (DTYPE_I to : dtyp)) a (dvI to (Integers.repr (Integers.signed x))) -> emits (k a) t n' env' Q) ->
        emits (bind (emit_widen from to e) k) t n env Q.
    Proof.
        intros * Hw He Hk. unfold emit_widen. destruct (Pos.ltb_spec from to).
        - eapply emits_op.
          + eapply has_conv; [apply typ_to_dtyp_I | apply typ_to_dtyp_I | exact He | apply eval_sext; assumption].
          + intros a env' Ha Hx. apply (Hk a (n + 1) env'); [lia | exact Ha | apply Hx].
        - assert (from = to) by lia. subst to. apply emits_ret_bind.
          apply (Hk e n env); [lia | apply agree_refl |]. rewrite Integers.repr_signed. exact He.
    Qed.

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
        - (* Int *)
          eapply emits_widen; [| exact He1 |]; [lia |]. intros a n1 env1 Hn1 Ha1 Hwa. shift n1 Ha1.
          eapply emits_widen; [| exact He2 |]; [lia |]. intros b n2 env2 Hn2 Ha2 Hwb. shift n2 Ha2.
          op has_ibinop eval_add as sum Hsum.
          eapply emits_result; [| apply Hsum].
          pose proof (signed_fits _ x) as Hx. pose proof (signed_fits _ x0) as Hy.
          rewrite Integers.add_signed, !signed_repr_fits
            by first [ eapply fits_mono; [| exact Hx]; lia | eapply fits_mono; [| exact Hy]; lia ].
          apply value_rel_int, fits_add; assumption.
        - (* I64 *)
          op has_ibinop eval_add as sum Hsum.
          op has_icmp eval_slt as less Hless.
          op has_icmp eval_slt as neg Hneg.
          op has_icmp eval_eq_bool as ok Hok.
          rewrite (signed_repr_fits 64 0), <- no_overflow_correct in Hok by (unfold fits; lia).
          check ER_Overflow Hok E.
          + eapply emits_result; [apply VR_I64 | apply Hsum].
          + eexists. cbn. unfold ITree.trigger. rewrite Eqit.bind_vis. reflexivity.
        - (* F64 *)
          op has_fbinop eval_fadd as sum Hsum.
          eapply emits_result; [| apply Hsum].
          apply VR_F64, add_same; assumption.
    Qed.

    (** *** Casts *)

    Lemma emits_f64_in_i64 : forall A B e f (k : exp typ -> Emit A) (t : itree AllE B) n env Q,
        has n env (Some (DTYPE_FP FP_double : dtyp)) e (dvD f) ->
        (forall x n' env', n <= n' -> agree n env env' -> (forall top, has n' env' top x (dvB (in_i64 f))) ->
            emits (k x) t n' env' Q) ->
        emits (bind (emit_f64_in_i64 e) k) t n env Q.
    Proof.
        intros * He Hk. unfold emit_f64_in_i64.
        apply emits_assoc. op has_fcmp (eval_fcmp_ordered FOge Integers.Cge) as ge Hge.
        apply emits_assoc. op has_fcmp (eval_fcmp_ordered FOlt Integers.Clt) as lt Hlt.
        op has_ibinop eval_and as x Hx.
        eapply Hk; [| | exact Hx]; [lia | agrees].
    Qed.

    Lemma emits_f64_to_i64 : forall A B e f (k : exp typ * exp typ -> Emit A) (t : itree AllE B) n env Q,
        has n env (Some (DTYPE_FP FP_double : dtyp)) e (dvD f) ->
        (forall i same di dsame n' env', n <= n' -> agree n env env' ->
            (forall top, has n' env' top i di) -> (forall top, has n' env' top same dsame) ->
            (in_i64 f = true -> exists z, ZofB 53 1024 f = Some z /\ fits 64 z /\
                                          di = dvI 64 (Integers.repr z) /\ dsame = dvB (round_trips f)) ->
            emits (k (i, same)) t n' env' Q) ->
        emits (bind (emit_f64_to_i64 e) k) t n env Q.
    Proof.
        intros * He Hk. unfold emit_f64_to_i64.
        destruct (eval_fptosi_any 64 f) as (di & Hdi & Hdi').
        assert (Hback : exists db, convert_pure Sitofp (DTYPE_I 64) di (DTYPE_FP FP_double) = raise_ret db /\
                          ((di = DVALUE_Base DVALUE_Poison /\ db = DVALUE_Base DVALUE_Poison) \/
                           exists x, di = dvI 64 x /\ db = dvD (f64_of_Z (Integers.signed x)))).
        { destruct Hdi' as [-> | [x ->]].
          - eexists. split; [reflexivity | left; split; reflexivity].
          - eexists. split; [apply eval_sitofp | right; exists x; split; reflexivity]. }
        destruct Hback as (db & Hdb & Hdb').
        assert (Hsame : exists ds, eval_fcmp FOeq db (dvD f) = raise_ret ds /\
                          forall x, di = dvI 64 x -> ds = dvB (Float.cmp Integers.Ceq (f64_of_Z (Integers.signed x)) f)).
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
        intros Hin. destruct (in_i64_ZofB f Hin) as (z & Hz & Hrange).
          assert (Hfits : fits 64 z) by (unfold fits; change (Z.pos 64 - 1) with 63; lia).
          rewrite (eval_fptosi 64 f z Hz Hfits) in Hdi. injection Hdi as Hdi.
          exists z. split; [exact Hz |]. split; [exact Hfits |]. split; [symmetry; exact Hdi |].
          rewrite (Hds' _ (Logic.eq_sym Hdi)), signed_repr_fits by exact Hfits. unfold round_trips. rewrite Hz. reflexivity.
    Qed.

    (* The result of a cast which may be inexact *)
    Lemma inexact_vis : exists k', denote_op_result OpInexact ≈ Vis (inl1 (inl1 Inexact)) k'.
    Proof. eexists. cbn. unfold ITree.trigger. rewrite Eqit.bind_vis. reflexivity. Qed.

    Lemma emits_int_to_i64 : forall w (x : @Integers.bit_int w) e n env,
        has n env (Some (DTYPE_I w : dtyp)) e (dvI w x) ->
        emits (emit_cast T_I64 (R_Int w) e) (denote_cast T_I64 (v_int (Integers.signed x))) n env repr_ok.
    Proof.
        intros * He. unfold denote_cast. cbn [emit_cast eval_cast val_term].
        pose proof (signed_fits _ x) as Hx.
        destruct (Pos.leb_spec w 64).
        - eapply emits_widen; [| exact He |]; [assumption |]. intros i n1 env1 Hn1 Ha1 Hi.
          rewrite int_to_i64_fits by (eapply fits_mono; eassumption).
          eapply emits_result; [apply VR_I64 | exact Hi].
        - conv eval_trunc as i Hi.
          eapply emits_widen; [| apply Hi |]; [lia |]. intros back n1 env1 Hn1 Ha1 Hback. shift n1 Ha1.
          op has_icmp eval_eq as ok Hok.
          pose proof (signed_fits _ (@Integers.repr 64 (Integers.signed x))) as Hi64.
          rewrite signed_repr_fits in Hok by (eapply fits_mono; [| exact Hi64]; lia).
          unfold int_to_i64.
          check ER_Inexact Hok E.
          + eapply emits_result; [apply VR_I64 | apply Hi].
          + apply inexact_vis.
    Qed.

    Lemma emits_f64_to_i64_cast : forall f f' e n env,
        same_f64 f f' ->
        has n env (Some (DTYPE_FP FP_double : dtyp)) e (dvD f') ->
        emits (emit_cast T_I64 R_F64 e) (denote_cast T_I64 (v_f64 f)) n env repr_ok.
    Proof.
        intros * Hf He. unfold denote_cast. cbn [emit_cast eval_cast val_term].
        rewrite (f64_to_int_same Hf).
        pose proof (f64_to_i64_correct f') as Hcast.
        apply emits_f64_in_i64 with (f := f'); [exact He |]. intros in_range n1 env1 Hn1 Ha1 Hr. shift n1 Ha1.
        apply emits_f64_to_i64 with (f := f'); [exact He |]. intros i same di ds n2 env2 Hn2 Ha2 Hi Hs Hspec. shift n2 Ha2.
        cbv beta iota.
        select Hr Hs has_bool as ok Hok.
        assert (Hok' : (if in_i64 f' then ds else dvB false) = dvB (if in_i64 f' then round_trips f' else false)).
        { destruct (in_i64 f'); [| reflexivity]. destruct (Hspec eq_refl) as (z & _ & _ & _ & ->). reflexivity. }
        rewrite Hok' in Hok.
        check ER_Inexact Hok E; rewrite E in Hcast.
        - destruct (in_i64 f'); [| discriminate]. destruct (Hspec eq_refl) as (z & Hz & _ & -> & _).
          rewrite Hz in Hcast. cbn [option_map] in Hcast.
          destruct (f64_to_int f') as [z' |]; [| discriminate]. rewrite Hcast.
          eapply emits_result; [apply VR_I64 | apply Hi].
        - destruct (f64_to_int f') as [z' |]; [rewrite Hcast |]; apply inexact_vis.
    Qed.

    Lemma emits_f64_to_int_cast : forall f f' e n env,
        same_f64 f f' ->
        has n env (Some (DTYPE_FP FP_double : dtyp)) e (dvD f') ->
        emits (emit_cast T_Int R_F64 e) (denote_cast T_Int (v_f64 f)) n env repr_ok.
    Proof.
        intros * Hf He. unfold denote_cast. cbn [emit_cast eval_cast val_term].
        rewrite (f64_to_int_same Hf).
        pose proof (f64_to_int_correct f') as Hcast.
        apply emits_f64_in_i64 with (f := f'); [exact He |]. intros in_range n1 env1 Hn1 Ha1 Hr. shift n1 Ha1.
        apply emits_f64_to_i64 with (f := f'); [exact He |]. intros i same di ds n2 env2 Hn2 Ha2 Hi Hs Hspec. shift n2 Ha2.
        cbv beta iota.
        op has_fcmp (eval_fcmp_ordered FOgt Integers.Cgt) as gt Hgt.
        op has_fcmp (eval_fcmp_ordered FOlt Integers.Clt) as lt Hlt.
        op has_ibinop eval_and as fin Hfin.
        change (Float.cmp Integers.Cgt f' (f64_inf true) && Float.cmp Integers.Clt f' (f64_inf false))%bool
          with (finite f') in Hfin.
        select Hr Hs Hfin as ok Hok.
        assert (Hok' : (if in_i64 f' then ds else dvB (finite f')) = dvB (if in_i64 f' then round_trips f' else finite f')).
        { destruct (in_i64 f'); [| reflexivity]. destruct (Hspec eq_refl) as (z & _ & _ & _ & ->). reflexivity. }
        rewrite Hok' in Hok.
        check ER_Inexact Hok E; rewrite E in Hcast; rewrite Hcast.
        - assert (Hz : exists z, ZofB 53 1024 f' = Some z /\ fits 1025 z).
          { unfold fits. change (Z.pos 1025 - 1) with 1024. destruct (in_i64 f') eqn:Hin.
            - destruct (in_i64_ZofB f' Hin) as (z & Hz & Hrange). exists z. split; [exact Hz |].
              assert (2 ^ 63 <= 2 ^ 1024) by (apply Z.pow_le_mono_r; lia). lia.
            - destruct (finite_ZofB f' E) as (z & Hz & Hrange). exists z. split; [exact Hz |]. lia. }
          destruct Hz as (z & Hz & Hfits). rewrite Hz.
          conv eval_fptosi as j Hj.
          eapply emits_result; [apply value_rel_int, Hfits | apply Hj].
        - apply inexact_vis.
    Qed.

    Lemma emits_int_to_f64 : forall w (x : @Integers.bit_int w) e n env,
        has n env (Some (DTYPE_I w : dtyp)) e (dvI w x) ->
        emits (emit_cast T_F64 (R_Int w) e) (denote_cast T_F64 (v_int (Integers.signed x))) n env repr_ok.
    Proof.
        intros * He. unfold denote_cast. cbn [emit_cast eval_cast val_term].
        destruct (Pos.leb_spec w 64); [| apply emits_error].
        assert (Hz : fits 64 (Integers.signed x)) by (eapply fits_mono; [| apply signed_fits]; assumption).
        set (z := Integers.signed x) in *.
        eapply emits_widen; [| exact He |]; [assumption |]. intros i n1 env1 Hn1 Ha1 Hi. fold z in Hi.
        conv eval_sitofp as f Hf. rewrite signed_repr_fits in Hf by exact Hz.
        op has_fcmp (eval_fcmp_ordered FOlt Integers.Clt) as in_range Hr.
        destruct (eval_fptosi_any 64 (f64_of_Z z)) as (db & Hdb & Hdb').
        conv Hdb as back Hback.
        assert (Hsame : exists ds, eval_icmp false LLVMAst.Eq db (dvI 64 (Integers.repr z)) = raise_ret ds /\
                          forall x, db = dvI 64 x -> ds = dvB (Integers.signed x =? z)).
        { destruct Hdb' as [-> | [y ->]].
          - eexists. split; [reflexivity | intros y E; discriminate].
          - eexists. split; [apply eval_eq |]. rewrite signed_repr_fits by exact Hz.
            intros y' E. assert (y = y') by (injection E; intros E'; apply (inj_pair2_eq_dec _ Pos.eq_dec) in E'; exact E').
            subst y'. reflexivity. }
        destruct Hsame as (ds & Hds & Hds').
        op has_icmp Hds as same Hs.
        select Hr Hs has_bool as ok Hok.
        assert (Hrange : - 2 ^ 63 <= z <= 2 ^ 63 - 1) by (unfold fits in Hz; change (Z.pos 64 - 1) with 63 in Hz; lia).
        pose proof (i64_to_f64_correct z Hrange) as Hcast.
        assert (Hok' : (if Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (2 ^ 63)) then ds else dvB false)
                       = dvB (if Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (2 ^ 63))
                              then match ZofB 53 1024 (f64_of_Z z) with Some z' => z' =? z | None => false end
                              else false)).
        { destruct (Float.cmp Integers.Clt (f64_of_Z z) (f64_of_Z (2 ^ 63))) eqn:Hlt; [| reflexivity].
          destruct (i64_to_f64_ZofB z Hrange Hlt) as (z' & Hz' & Hrange').
          assert (Hfits' : fits 64 z') by (unfold fits; change (Z.pos 64 - 1) with 63; lia).
          rewrite (eval_fptosi 64 _ z' Hz' Hfits') in Hdb. injection Hdb as Hdb.
          rewrite (Hds' _ (Logic.eq_sym Hdb)), signed_repr_fits, Hz' by exact Hfits'. reflexivity. }
        rewrite Hok' in Hok.
        check ER_Inexact Hok E; rewrite E in Hcast; rewrite Hcast.
        - eapply emits_result; [apply VR_F64; left; reflexivity | apply Hf].
        - apply inexact_vis.
    Qed.

    Lemma emits_cast : forall ty v r e n env,
        repr_ok v (r, e) n env -> emits (emit_cast ty r e) (denote_cast ty v) n env repr_ok.
    Proof.
        intros * (d & Hv & He). cbn [fst snd] in *.
        inversion Hv; subst; destruct ty; try apply emits_error; try specialize (He ltac:(discriminate)); cbn [dtyp_of_rep] in *;
          first [ apply emits_int_to_i64; exact He
                | apply emits_int_to_f64; exact He
                | eapply emits_f64_to_i64_cast; eassumption
                | eapply emits_f64_to_int_cast; eassumption
                | unfold denote_cast; cbn [emit_cast eval_cast val_term denote_op_result] ].
        (* casts which do nothing *)
        - apply emits_ret. exists (DVALUE_Base DVALUE_None). split; [apply VR_Unit | intros H; contradiction H; reflexivity].
        - eapply emits_result; [exact Hv | exact He].
        - eapply emits_result; [exact Hv | exact He].
        - eapply emits_result; [apply (VR_Int 64) | exact He].
        - eapply emits_result; [exact Hv | exact He].
        - eapply emits_result; [exact Hv | exact He].
    Qed.

    (** *** Terms *)

    Theorem emits_term : forall t n env, emits (emit_term ctx t) (denote_term t) n env repr_ok.
    Proof.
        induction t; intros n0 env; cbn [emit_term denote_term].
        - apply emits_ret. exists (DVALUE_Base DVALUE_None). split; [apply VR_Unit | intros H; contradiction H; reflexivity].
        - eapply emits_result; [apply value_rel_bool | apply has_bool].
        - eapply emits_result; [apply value_rel_int, fits_int_width | apply has_int].
        - eapply emits_result; [apply VR_F64; left; reflexivity | apply has_f64].
        - eapply emits_result; [apply VR_I64 |]. rewrite <- (Integers.repr_signed b) at 2. apply has_int.
        - eapply emits_bind; [apply IHt1 |]. intros v1 [r1 e1] n1 env1 Hn1 Ha1 H1.
          eapply emits_bind; [apply IHt2 |]. intros v2 [r2 e2] n2 env2 Hn2 Ha2 H2.
          apply emits_bin_op; [eapply repr_ok_mono; [exact Hn2 | exact Ha2 | exact H1] | exact H2].
        - destruct (Pos.leb_spec (int_width z) 64) as [Hw |]; [| apply emits_error].
          destruct (ctx z) as [ty |] eqn:Hctx; [| apply emits_error].
          destruct (tlm_func ty) as [[func r] |] eqn:Hfunc; [| apply emits_error].
          assert (Hz : Integers.signed (@Integers.repr 64 z) = z)
            by (apply signed_repr_fits; eapply fits_mono; [exact Hw | apply fits_int_width]).
          apply emits_eutt with (t' := ITree.bind (ITree.trigger (inr1 (GetTlm z))) (fun v : Value => Ret v));
            [rewrite Eqit.bind_ret_r; reflexivity |].
          eapply emits_bind; [eapply emits_tlm; [exact tlm_host | exact Hz | exact Hctx | exact Hfunc] |].
          intros v x n1 env1 _ _ (d & Hd & Hx). eapply emits_result; [exact Hd | apply Hx].
        - eapply emits_bind; [apply IHt |]. intros v [r e] n1 env1 _ _ H. apply emits_cast, H.
    Qed.
End Terms.
