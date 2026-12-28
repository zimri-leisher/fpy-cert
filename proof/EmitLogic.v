(** A program logic for the code which [EmitLLVM] emits.

    The emitter only emits straight-line code, so all of it runs in one
    stack frame of Vellvm's interpreter. This file provides:
    - [ev_*]: evaluation of the LLVM expressions the emitter uses, in any
      type (the ones in [VellvmRun] are for i64);
    - the behavior of calls to the host's functions and to @check;
    - [emits]: the specification of an emitter computation. It says that the
      instructions it emits do the same as a given Fpy tree, and what is
      known about the result. There is one rule for each emitter primitive. *)

From Stdlib Require Import ZArith String List Lia Bool Morphisms.
From Stdlib Require Import Numbers.DecimalZ.
From ExtLib Require Import Structures.Maps Structures.Monads.
From ITree Require Import ITree ITreeFacts Events.StateFacts Interp.RecursionFacts.
From ITree Require Import Basics.HeterogeneousRelations Eq.Rutt Eq.RuttFacts.
From Paco Require Import paco.
From Vellvm Require Import Floats Syntax Utils Params Semantics Interfaces.Memory ParamsV IPtrInfinite Theory.Equational.
From Vellvm Require Import Implementations.Memory Semantics.Libraries Semantics.VellvmFloats.
From FpyCert Require Import VellvmRun Syntax State Denote EmitLLVM RelateFpyToLLVM.

Import ListNotations ITreeNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

(* The parameters in terms of which [VellvmRun] is stated. [RelateFpyToLLVM.Pa] is convertible. *)
#[local] Existing Instance VellvmRun.Pa.
#[local] Existing Instance EmitLLVM.Monad_Emit.

(** * Conversion from [typ] to [dtyp] *)

Definition cv_exp (e : exp typ) : exp dtyp := convert_typ [] e.
Definition cv_code (c : code typ) : code dtyp := convert_typ [] c.

Lemma typ_to_dtyp_I : forall env w, typ_to_dtyp env (TYPE_I w) = DTYPE_I w.
Proof. intros. rewrite typ_to_dtyp_equation, typ_to_dtyp_base_option_equation. reflexivity. Qed.

Lemma typ_to_dtyp_fn : forall env r a v, typ_to_dtyp env (TYPE_Function r a v) = DTYPE_Pointer.
Proof. intros. rewrite typ_to_dtyp_equation, typ_to_dtyp_base_option_equation. reflexivity. Qed.

Lemma typ_to_dtyp_void : forall env, typ_to_dtyp env TYPE_Void = DTYPE_Void.
Proof. intros. rewrite typ_to_dtyp_equation, typ_to_dtyp_base_option_equation. reflexivity. Qed.

Lemma typ_to_dtyp_double : forall env, typ_to_dtyp env (TYPE_FP FP_double) = DTYPE_FP FP_double.
Proof. intros. rewrite typ_to_dtyp_equation, typ_to_dtyp_base_option_equation. reflexivity. Qed.

Lemma map_In_map : forall A B (f : A -> B) l, map_In l (fun x _ => f x) = map f l.
Proof. induction l as [| a l IH]; [reflexivity |]. cbn. f_equal. exact IH. Qed.

Lemma typ_to_dtyp_struct : forall env ts,
    typ_to_dtyp env (TYPE_Struct ts) = DTYPE_Struct false (map (typ_to_dtyp env) ts).
Proof.
    intros. rewrite typ_to_dtyp_equation, typ_to_dtyp_base_option_equation. cbv zeta.
    rewrite map_In_map. reflexivity.
Qed.

Lemma typ_to_dtyp_array : forall env n t,
    typ_to_dtyp env (TYPE_Array n t) = DTYPE_Array false n (typ_to_dtyp env t).
Proof. intros. rewrite typ_to_dtyp_equation, typ_to_dtyp_base_option_equation. reflexivity. Qed.

(* Struct members sit inside a list, so the induction principle Rocq generates for [Rep]
   has no hypothesis for them. This one does. *)
Lemma Rep_ind' (P : Rep -> Prop) :
    P R_Unit -> P R_Bool -> P R_I64 -> P R_U64 -> P R_F64 ->
    (forall ms, Forall (fun m => P (fst m)) ms -> P (R_Struct ms)) ->
    (forall r len, P r -> P (R_Array r len)) ->
    forall r, P r.
Proof.
    intros Hunit Hbool Hi64 Hu64 Hf64 Hstruct Harray.
    fix IH 1. destruct r as [| | | | | ms | r len].
    - exact Hunit.
    - exact Hbool.
    - exact Hi64.
    - exact Hu64.
    - exact Hf64.
    - apply Hstruct. induction ms as [| [r x] ms IHms]; constructor; [apply IH | exact IHms].
    - apply Harray, IH.
Qed.

Lemma typ_to_dtyp_rep : forall env r, typ_to_dtyp env (typ_of_rep r) = dtyp_of_rep r.
Proof.
    intros env r. induction r as [| | | | | ms IH | r len IH] using Rep_ind'; cbn [typ_of_rep dtyp_of_rep];
      try first [apply typ_to_dtyp_void | apply typ_to_dtyp_I | apply typ_to_dtyp_double].
    - rewrite typ_to_dtyp_struct, map_map. f_equal.
      induction IH as [| m ms Hm _ IHms]; [reflexivity |]. cbn [map]. rewrite Hm, IHms. reflexivity.
    - rewrite typ_to_dtyp_array, IH. reflexivity.
Qed.

Lemma cv_code_app : forall c1 c2, cv_code (c1 ++ c2) = cv_code c1 ++ cv_code c2.
Proof. intros. apply convert_typ_code_app. Qed.

(** * Expressions *)

Section Exps.
    Variable fundefs : IntMap function_denotation.
    Notation runX := (runX fundefs).

    (* e evaluates to v without changing the state *)
    Definition evals (top : option dtyp) (e : exp dtyp) (s : FusedS) (v : dvalue) : Prop :=
        runX (denote_exp' top e) s ≈ Ret (s, inr v).

    Lemma ev_int : forall w z s,
        evals (Some (DTYPE_I w : dtyp)) (EXP_Integer (Z.to_num_int z)) s (dv_i w z).
    Proof.
        intros. unfold evals, denote_exp'. cbn. rewrite DecimalZ.of_to.
        unfold withCall. rewrite translate_ret. apply runX_ret.
    Qed.

    Lemma ev_bool : forall top b s, evals top (EXP_Bool b) s (dvB b).
    Proof.
        intros. unfold evals, denote_exp'.
        destruct b; cbn; unfold withCall; rewrite translate_ret; apply runX_ret.
    Qed.

    Lemma ev_double : forall x f s,
        float_of_float_syntax x = Some f ->
        evals (Some (DTYPE_FP FP_double : dtyp)) (EXP_Float x) s (DVALUE_Base (DVALUE_Double f)).
    Proof.
        intros. unfold evals, denote_exp'. cbn. rewrite H. cbn.
        unfold withCall. rewrite translate_ret. apply runX_ret.
    Qed.

    Ltac ev_binary H H0 H1 :=
        intros; unfold evals, denote_exp' in *; cbn; unfold withCall in *;
        rewrite translate_bind; eapply runX_bind_step; [exact H |];
        rewrite translate_bind; eapply runX_bind_step; [exact H0 |];
        rewrite H1; cbn; rewrite translate_ret; apply runX_ret.

    Lemma ev_ibinop : forall top op dt a b s va vb v,
        evals (Some dt) a s va -> evals (Some dt) b s vb ->
        eval_iop op va vb = raise_ret v ->
        evals top (OP_IBinop op dt a b) s v.
    Proof. ev_binary H H0 H1. Qed.

    Lemma ev_icmp : forall top op dt a b s va vb v,
        evals (Some dt) a s va -> evals (Some dt) b s vb ->
        eval_icmp false op va vb = raise_ret v ->
        evals top (OP_ICmp false op dt a b) s v.
    Proof. ev_binary H H0 H1. Qed.

    Lemma ev_fbinop : forall top op dt a b s va vb v,
        evals (Some dt) a s va -> evals (Some dt) b s vb ->
        eval_fop op va vb = raise_ret v ->
        evals top (OP_FBinop op [] dt a b) s v.
    Proof. ev_binary H H0 H1. Qed.

    Lemma ev_fcmp : forall top op dt a b s va vb v,
        evals (Some dt) a s va -> evals (Some dt) b s vb ->
        eval_fcmp op va vb = raise_ret v ->
        evals top (OP_FCmp op dt a b) s v.
    Proof. ev_binary H H0 H1. Qed.

    Lemma ev_conv : forall top op from a to s va v,
        evals (Some from) a s va ->
        convert_pure op from va to = raise_ret v ->
        evals top (OP_Conversion (CONV_Pure op) from a to) s v.
    Proof.
        intros. unfold evals, denote_exp' in *. cbn. unfold withCall in *.
        rewrite translate_bind. eapply runX_bind_step; [exact H |].
        rewrite H0. cbn. rewrite translate_ret. apply runX_ret.
    Qed.

    Lemma ev_select : forall top t1 t2 c a b s (vc : bool) va vb,
        evals (Some (DTYPE_I 1 : dtyp)) c s (dvB vc) -> evals (Some t1) a s va -> evals (Some t2) b s vb ->
        evals top (OP_Select (DTYPE_I 1 : dtyp, c) (t1, a) (t2, b)) s (if vc then va else vb).
    Proof.
        intros. unfold evals, denote_exp' in *. cbn. unfold withCall in *.
        rewrite translate_bind. eapply runX_bind_step; [exact H |].
        rewrite translate_bind. eapply runX_bind_step; [exact H0 |].
        rewrite translate_bind. eapply runX_bind_step; [exact H1 |].
        destruct vc; cbn; rewrite translate_ret; apply runX_ret.
    Qed.

    Lemma ev_poison : forall top s, evals top EXP_Poison s (DVALUE_Base DVALUE_Poison).
    Proof. intros. unfold evals, denote_exp'. cbn. unfold withCall. rewrite translate_ret. apply runX_ret. Qed.

    Lemma ev_empty_struct : forall top s, evals top (EXP_Struct []) s (DVALUE_Struct false []).
    Proof.
        intros. unfold evals, denote_exp'. cbn. unfold withCall.
        rewrite Eqit.bind_ret_l, translate_ret. apply runX_ret.
    Qed.

    Lemma ev_extractvalue : forall top dt a idxs s va v,
        evals (Some dt) a s va ->
        extract_value dt va (map denote_int_syntax idxs) = raise_ret v ->
        evals top (OP_ExtractValue (dt, a) idxs) s v.
    Proof.
        intros. unfold evals, denote_exp' in *. cbn. unfold withCall in *.
        rewrite translate_bind. eapply runX_bind_step; [exact H |].
        rewrite H0. cbn. rewrite translate_ret. apply runX_ret.
    Qed.

    Lemma ev_insertvalue : forall top dt a dte e idxs s va ve v,
        evals (Some dt) a s va -> evals (Some dte) e s ve ->
        insert_value dt va ve (map denote_int_syntax idxs) = raise_ret v ->
        evals top (OP_InsertValue (dt, a) (dte, e) idxs) s v.
    Proof. ev_binary H H0 H1. Qed.
End Exps.

(** * Calls *)

Notation NONE := (DVALUE_Base DVALUE_None).

(** [@check] as Vellvm's interpreter sees it. *)
Definition D_block (name : string) (c : code dtyp) (t : terminator dtyp) : LLVMAst.block dtyp :=
    {| blk_id := Name name; blk_phis := []; blk_code := c; blk_term := (IVoid 0, t, []); blk_comments := None |}.

Definition D_func (name : string) (args : list string) (attrs : list (list param_attr)) (blocks : list (LLVMAst.block dtyp))
    : definition dtyp (cfg dtyp) :=
    {| df_prototype := {| dc_name := Name name; dc_type := DTYPE_Pointer : dtyp; dc_param_attrs := ([], attrs);
                          dc_attrs := []; dc_annotations := [] |};
       df_args := map Name args;
       df_instrs := {| init := Name "entry"; blks := blocks; CFG.args := map Name args |} |}.

Definition D_call (ret : dtyp) (func : string) (args : list (texp dtyp)) : instr dtyp :=
    INSTR_Call (ret, EXP_Ident (ID_Global (Name func))) (map (fun arg => (arg, [])) args) [] [].

Definition check_entry : LLVMAst.block dtyp :=
    D_block "entry" [] (TERM_Br (DTYPE_I 1 : dtyp, EXP_Ident (ID_Local (Name "ok"))) (Name "pass") (Name "fail")).
Definition check_pass : LLVMAst.block dtyp := D_block "pass" [] TERM_Ret_void.
Definition check_fail : LLVMAst.block dtyp :=
    D_block "fail"
      [(IVoid 0, D_call DTYPE_Void "panic" [(DTYPE_I 32 : dtyp, EXP_Ident (ID_Local (Name "code")))], [])]
      TERM_Unreachable.
Definition D_check : definition dtyp (cfg dtyp) :=
    D_func "check" ["ok"; "code"] [[]; []] [check_entry; check_pass; check_fail].

Section Calls.
    Variable fundefs : IntMap function_denotation.
    Notation runX := (runX fundefs).
    Notation runF := (runF fundefs).

    (** Nothing after a visible event matters in the proofs about panics. *)
    Lemma runF_bind_vis : forall A B X (e : MCFGEbot X) k (t : CFGtop A) (f : A -> CFGtop B) s,
        runF t s ≈ Vis e k -> exists k', runF (ITree.bind t f) s ≈ Vis e k'.
    Proof. intros. eexists. rewrite runF_bind, H, Eqit.bind_vis. reflexivity. Qed.

    Lemma runX_bind_vis : forall A B X (e : MCFGEbot X) k (t : CFGtop A) (f : A -> CFGtop B) s,
        runX t s ≈ Vis e k -> exists k', runX (ITree.bind t f) s ≈ Vis e k'.
    Proof. intros. eexists. rewrite runX_bind, H, Eqit.bind_vis. reflexivity. Qed.

    Lemma runF_bind_step_vis : forall A B X (e : MCFGEbot X) (t : CFGtop A) (f : A -> CFGtop B) s s' a,
        runF t s ≈ Ret (s', a) -> (exists k, runF (f a) s' ≈ Vis e k) ->
        exists k, runF (ITree.bind t f) s ≈ Vis e k.
    Proof. intros * H [k Hk]. exists k. rewrite runF_bind, H, Eqit.bind_ret_l. exact Hk. Qed.

    Lemma runX_bind_step_vis : forall A B X (e : MCFGEbot X) (t : CFGtop A) (f : A -> CFGtop B) s s' a,
        runX t s ≈ Ret (s', inr a) -> (exists k, runX (f a) s' ≈ Vis e k) ->
        exists k, runX (ITree.bind t f) s ≈ Vis e k.
    Proof. intros * H [k Hk]. exists k. rewrite (runX_bind_ok _ _ _ _ _ _ _ _ H). exact Hk. Qed.

    (** A call to a function which the module only declares is an event. *)
    Lemma runF_call_host : forall dt f args s,
        lookup_defn f fundefs = None ->
        runF (LLVMEvents.call dt f args) s ≈ Vis (inl1 (ExternalCall dt f args)) (fun d => Ret (s, inr d)).
    Proof.
        intros.
        transitivity (runF (ITree.bind (external_call dt f args) (fun d => Ret (inr d : exc + dvalue))) s).
        - unfold VellvmRun.runF, interp_mcfg, interp_intrinsics, LLVMEvents.call.
          Opaque lookup_defn. rewrite interp_mrec_trigger. cbn. unfold mrec. cbn. rewrite H. reflexivity.
          Transparent lookup_defn.
        - rewrite runF_bind. unfold external_call, VellvmRun.runF, interp_mcfg, interp_intrinsics.
          rewrite interp_mrec_trigger. cbn. rewrite interp_trigger. cbn. unfold F_trigger, E_trigger.
          rewrite interp_state_trigger. cbn.
          repeat (first [rewrite Eqit.bind_bind | rewrite Eqit.bind_trigger | rewrite Eqit.bind_vis]; cbn).
          apply eqit_Vis. intros d. repeat (rewrite Eqit.bind_ret_l; cbn). apply runF_ret.
    Qed.

    Lemma runX_call_host : forall dt f args s,
        lookup_defn f fundefs = None ->
        runX (LLVMEvents.call dt f args) s
          ≈ Vis (inl1 (ExternalCall dt f args)) (fun d => Ret (s, inr (inr d))).
    Proof.
        intros. etransitivity; [apply runX_trigger_bind; reflexivity |].
        pose proof (runF_call_host dt f args s H) as C. unfold LLVMEvents.call in C. rewrite C.
        rewrite Eqit.bind_vis. apply eqit_Vis. intros d. rewrite Eqit.bind_ret_l. reflexivity.
    Qed.

    Lemma runX_bind_vis_ex : forall A B X (e : MCFGEbot X) (t : CFGtop A) (f : A -> CFGtop B) s,
        (exists k, runX t s ≈ Vis e k) -> exists k, runX (ITree.bind t f) s ≈ Vis e k.
    Proof. intros * [k H]. eapply runX_bind_vis. exact H. Qed.

    (** The arguments of a call *)
    Definition eval_args (args : list (texp dtyp)) : CFGtop (list dvalue) :=
        map_monad (fun '(t, e) => denote_exp' (Some t) e) args.

    (** A call to a host function whose result is not used *)
    Lemma runX_instr_call_host_vis : forall dt func args vs f va s,
        intrinsic_exp (EXP_Ident (ID_Global (Name func)) : exp dtyp) = None ->
        runX (eval_args args) s ≈ Ret (s, inr vs) ->
        Maps.lookup (Name func) (snd (snd s)) = Some f ->
        lookup_defn f fundefs = None ->
        exists k, runX (denote_instr (IVoid 0, D_call dt func args, []) va) s
                    ≈ Vis (inl1 (ExternalCall dt f vs)) k.
    Proof.
        intros * Hi Ha Hg Hf. destruct s as [m [ls g]]. cbn in Hg.
        unfold D_call.
        Opaque intrinsic_exp map_monad. cbn. cbn in Hi. rewrite Hi. Transparent intrinsic_exp map_monad.
        rewrite map_map. cbn. rewrite map_id.
        eapply runX_bind_step_vis; [exact Ha |].
        eapply runX_bind_vis_ex.
        eapply runX_bind_step_vis; [apply runX_exp_global; exact Hg |].
        eapply runX_bind_vis_ex.
        eexists. apply runX_call_host. exact Hf.
    Qed.

    (** A call to a host function whose result goes in a temporary *)
    Lemma runX_instr_call_host : forall dt func args vs f va x m env exc loc stk g,
        intrinsic_exp (EXP_Ident (ID_Global (Name func)) : exp dtyp) = None ->
        runX (eval_args args) (ST m env exc loc stk g) ≈ Ret (ST m env exc loc stk g, inr vs) ->
        Maps.lookup (Name func) g = Some f ->
        lookup_defn f fundefs = None ->
        runX (denote_instr (IId x, D_call dt func args, []) va) (ST m env exc loc stk g)
          ≈ Vis (inl1 (ExternalCall dt f vs)) (fun d => Ret (ST m (Maps.add x d env) exc loc stk g, inr tt)).
    Proof.
        intros * Hi Ha Hg Hf. unfold D_call.
        Opaque intrinsic_exp map_monad. cbn. cbn in Hi. rewrite Hi. Transparent intrinsic_exp map_monad.
        rewrite map_map. cbn. rewrite map_id.
        eapply runX_bind_step; [exact Ha |].
        match goal with |- VellvmRun.runX _ (ITree.bind ?t _) ?s ≈ _ =>
          assert (E : runX t s ≈ Vis (inl1 (ExternalCall dt f vs)) (fun d => Ret (s, inr d)))
        end.
        { eapply runX_bind_step; [apply runX_exp_global; exact Hg |].
          rewrite runX_bind, (runX_call_host _ _ _ _ Hf), Eqit.bind_vis.
          apply eqit_Vis. intros d. rewrite Eqit.bind_ret_l. cbn. apply runX_ret. }
        rewrite runX_bind, E, Eqit.bind_vis. apply eqit_Vis. intros d. rewrite Eqit.bind_ret_l. cbn. apply runX_lwrite.
    Qed.

    (** A call to a function of the module, whose result is not used *)
    Lemma runX_instr_call_void : forall dt func args vs f fden va s s' v,
        intrinsic_exp (EXP_Ident (ID_Global (Name func)) : exp dtyp) = None ->
        runX (eval_args args) s ≈ Ret (s, inr vs) ->
        Maps.lookup (Name func) (snd (snd s)) = Some f ->
        lookup_defn f fundefs = Some fden ->
        runF (fden vs) s ≈ Ret (s', inr v) ->
        runX (denote_instr (IVoid 0, D_call dt func args, []) va) s ≈ Ret (s', inr tt).
    Proof.
        intros * Hi Ha Hg Hf Hr. destruct s as [m [ls g]]. cbn in Hg. unfold D_call.
        Opaque intrinsic_exp map_monad. cbn. cbn in Hi. rewrite Hi. Transparent intrinsic_exp map_monad.
        rewrite map_map. cbn. rewrite map_id.
        eapply runX_bind_step; [exact Ha |].
        match goal with |- VellvmRun.runX _ (ITree.bind ?t _) ?s ≈ _ =>
          assert (E : runX t s ≈ Ret (s', inr v))
        end.
        { eapply runX_bind_step; [apply runX_exp_global; exact Hg |].
          rewrite runX_bind, (runX_call _ _ _ _ _ _ Hf), Hr. repeat (rewrite Eqit.bind_ret_l; cbn). apply runX_ret. }
        rewrite runX_bind, E, Eqit.bind_ret_l. cbn. apply runX_ret.
    Qed.

    Lemma runX_instr_call_void_vis : forall X (e : MCFGEbot X) dt func args vs f fden va s,
        intrinsic_exp (EXP_Ident (ID_Global (Name func)) : exp dtyp) = None ->
        runX (eval_args args) s ≈ Ret (s, inr vs) ->
        Maps.lookup (Name func) (snd (snd s)) = Some f ->
        lookup_defn f fundefs = Some fden ->
        (exists k, runF (fden vs) s ≈ Vis e k) ->
        exists k, runX (denote_instr (IVoid 0, D_call dt func args, []) va) s ≈ Vis e k.
    Proof.
        intros * Hi Ha Hg Hf [k Hr]. destruct s as [m [ls g]]. cbn in Hg. unfold D_call.
        Opaque intrinsic_exp map_monad. cbn. cbn in Hi. rewrite Hi. Transparent intrinsic_exp map_monad.
        rewrite map_map. cbn. rewrite map_id.
        eapply runX_bind_step_vis; [exact Ha |].
        eapply runX_bind_vis_ex.
        eapply runX_bind_step_vis; [apply runX_exp_global; exact Hg |].
        eapply runX_bind_vis_ex.
        eexists. rewrite (runX_call _ _ _ _ _ _ Hf), Hr, Eqit.bind_vis. reflexivity.
    Qed.

    Lemma runX_ocfg_jump_vis : forall X (e : MCFGEbot X) bks va from src bk s s' tgt,
        RM.find src (ocfg_map bks) = Some bk ->
        runX (denote_block bk from va) s ≈ Ret (s', inr (inl tgt)) ->
        (exists k, runX (denote_ocfg bks va (src, tgt)) s' ≈ Vis e k) ->
        exists k, runX (denote_ocfg bks va (from, src)) s ≈ Vis e k.
    Proof. intros * Hf Hb [k Hk]. exists k. rewrite (runX_ocfg_jump fundefs _ _ _ _ _ _ _ _ Hf Hb). exact Hk. Qed.

    (** The entry block of [@check] *)
    Lemma check_entry_runs : forall va (ok : bool) code mem stk g,
        runX (denote_block check_entry (Name "entry") va)
            (ST mem (Maps.add (Name "ok") (dvB ok) (Maps.add (Name "code") (dv_i 32 code) Maps.empty)) None (Some "") stk g)
          ≈ Ret (ST mem (Maps.add (Name "ok") (dvB ok) (Maps.add (Name "code") (dv_i 32 code) Maps.empty)) None (Some "") stk g,
                 inr (inl (if ok then Name "pass" else Name "fail"))).
    Proof.
        intros. eapply runX_block; [apply runX_phis_nil | apply runX_code_nil |].
        apply runX_term_br. apply runX_exp_local. reflexivity.
    Qed.

    Lemma check_returns : forall code mem fs heap p fr stk g, exists p',
        runF (denote_function D_check [dvB true; dv_i 32 code])
            (mkState (mkMemoryStack mem fs heap) p, ((fr, stk), g))
          ≈ Ret ((mkState (mkMemoryStack mem fs heap) p', ((fr, stk), g)), inr NONE).
    Proof.
        intros. eapply runF_function_ex with (bs := [(Name "ok", dvB true); (Name "code", dv_i 32 code)]); [reflexivity |].
        intros varg. eexists. eexists.
        eapply (runX_cfg_named _ _ [check_entry; check_pass; check_fail] (Name "entry")); [reflexivity | reflexivity |].
        erewrite runX_ocfg_jump; [| reflexivity | exact (check_entry_runs _ true _ _ _ _)].
        erewrite runX_ocfg_ret; [reflexivity | reflexivity |].
        eapply runX_block; [apply runX_phis_nil | apply runX_code_nil | apply runX_ret].
    Qed.

    Lemma check_panics : forall f code mem fs heap p fr stk g,
        Maps.lookup (Name "panic") g = Some f ->
        lookup_defn f fundefs = None ->
        exists k,
        runF (denote_function D_check [dvB false; dv_i 32 code])
            (mkState (mkMemoryStack mem fs heap) p, ((fr, stk), g))
          ≈ Vis (inl1 (ExternalCall DTYPE_Void f [dv_i 32 code])) k.
    Proof.
        intros * Hg Hf.
        destruct (alloca_empty_eq mem (Snoc fs []) heap p) as [varg Halloca].
        unfold denote_function, push_call_frame, pop_call_frame.
        Opaque denote_cfg_map ocfg_map run_exc VellvmRun.runF VellvmRun.runX.
        cbn.
        Transparent denote_cfg_map ocfg_map run_exc VellvmRun.runF VellvmRun.runX.
        eapply runF_bind_step_vis.
        { eapply runF_bind_step; [apply runF_ret |]. cbn.
          eapply runF_bind_step; [apply runF_ret |]. cbn.
          eapply runF_bind_step; [eapply runF_mem_eq; apply mem_push_eq |].
          eapply runF_bind_step; [apply runF_stack_push |].
          eapply runF_bind_step; [eapply runF_mem_eq; exact Halloca |].
          eapply runF_bind_step; [eapply runF_mem_eq; apply store_empty_eq |].
          apply runF_ret. }
        enough (E : exists k,
            runX (denote_cfg_map (ocfg_map (blks (df_instrs D_check))) (df_instrs D_check) (Some varg))
                (ST (mkState (mkMemoryStack mem (Snoc fs []) heap) (next_provenance p))
                    (Maps.add (Name "ok") (dvB false) (Maps.add (Name "code") (dv_i 32 code) Maps.empty))
                    None (Some "") (fr :: stk) g)
              ≈ Vis (inl1 (ExternalCall DTYPE_Void f [dv_i 32 code])) k).
        { destruct E as [k E]. eapply runF_bind_vis. exact E. }
        unfold denote_cfg_map.
        enough (E : exists k,
            runX (denote_ocfg [check_entry; check_pass; check_fail] (Some varg) (Name "entry", Name "entry"))
                (ST (mkState (mkMemoryStack mem (Snoc fs []) heap) (next_provenance p))
                    (Maps.add (Name "ok") (dvB false) (Maps.add (Name "code") (dv_i 32 code) Maps.empty))
                    None (Some "") (fr :: stk) g)
              ≈ Vis (inl1 (ExternalCall DTYPE_Void f [dv_i 32 code])) k).
        { destruct E as [k E]. eapply runX_bind_vis. exact E. }
        eapply runX_ocfg_jump_vis; [reflexivity | exact (check_entry_runs _ false _ _ _ _) |].
        match goal with |- exists k, VellvmRun.runX _ ?t ?s ≈ _ =>
          enough (E : exists k, runX (denote_block check_fail (Name "entry") (Some varg)) s
                        ≈ Vis (inl1 (ExternalCall DTYPE_Void f [dv_i 32 code])) k)
        end.
        { destruct E as [k E].
          eexists. rewrite (denote_ocfg_unfold_find _ _ _ _ check_fail) by reflexivity.
          rewrite runX_bind, E, Eqit.bind_vis. reflexivity. }
        unfold denote_block. eapply runX_bind_step_vis; [apply runX_phis_nil |].
        enough (E : exists k, runX (denote_code (blk_code check_fail) (Some varg))
                (ST (mkState (mkMemoryStack mem (Snoc fs []) heap) (next_provenance p))
                    (Maps.add (Name "ok") (dvB false) (Maps.add (Name "code") (dv_i 32 code) Maps.empty))
                    None (Some "") (fr :: stk) g)
              ≈ Vis (inl1 (ExternalCall DTYPE_Void f [dv_i 32 code])) k).
        { destruct E as [k E]. eapply runX_bind_vis. exact E. }
        cbn [blk_code check_fail D_block denote_code].
        unfold denote_code. cbn [loop_monad].
        eapply runX_bind_vis_ex.
        eapply (runX_instr_call_host_vis _ "panic"); [reflexivity | | exact Hg | exact Hf].
        eapply runX_bind_step; [apply runX_exp_local; reflexivity |].
        eapply runX_bind_step; [apply runX_ret |]. apply runX_ret.
    Qed.
End Calls.

(** * The program logic *)

(** The host answers with a value of the channel's type *)
Lemma answer_rel_tlm : forall ctx z ty name r v call d,
    ctx z = Some ty -> tlm_func ty = Some (name, r) ->
    answer_rel ctx Value dvalue (inr1 (GetTlm z)) v (inl1 call) d -> value_rel r v d.
Proof.
    intros * Hctx Hfunc H. inversion H.
    repeat match goal with E : existT _ _ _ = existT _ _ _ |- _ => apply Classical_Prop.EqdepTheory.inj_pair2 in E end.
    subst. congruence.
Qed.
Arguments answer_rel_tlm : clear implicits.

Section Emits.
    Variable ctx : tlm_ctx.
    Variable prog : LLVMProgram.
    Variable fundefs : IntMap function_denotation.
    (* the parts of the interpreter's state which don't change while @main's body runs *)
    Variables (mem : memory) (fs : Framestack) (heap : Heap) (stk : stack) (globals : global_env).
    Variable varargs : option ptr.

    Variable check_addr : dvalue.
    Hypothesis check_global : Maps.lookup (Name "check") globals = Some check_addr.
    Hypothesis check_defined : lookup_defn check_addr fundefs = Some (denote_function D_check).

    (* f is the address of a function which the module only declares *)
    Definition is_host_func (name : string) (f : dvalue) : Prop :=
        Maps.lookup (Name name) globals = Some f /\
        lookup_defn f fundefs = None /\
        func_addr prog name f.

    Variable panic_addr : dvalue.
    Hypothesis panic_host : is_host_func "panic" panic_addr.
    Hypothesis tlm_host : forall ty name r, tlm_func ty = Some (name, r) -> exists f, is_host_func name f.

    Notation runX := (runX fundefs).
    Notation locals := (rmap dvalue).

    (* The state while @main's body runs. Calls change the provenance counter. *)
    Definition St (p : provenance) (env : locals) : FusedS :=
        ST (mkState (mkMemoryStack mem fs heap) p) env None (Some "") stk globals.

    (* The temporaries below n are the same *)
    Definition agree (n : Z) (env env' : locals) : Prop :=
        forall k, k < n -> Maps.lookup (Anon k) env' = Maps.lookup (Anon k) env.

    Lemma agree_refl : forall n env, agree n env env.
    Proof. intros n env k _. reflexivity. Qed.

    Lemma agree_trans : forall n n' env env' env'',
        n <= n' -> agree n env env' -> agree n' env' env'' -> agree n env env''.
    Proof. intros * Hn H H' k Hk. rewrite H' by lia. apply H, Hk. Qed.

    Lemma lookup_add_eq : forall k (v : dvalue) (env : locals), Maps.lookup k (Maps.add k v env) = Some v.
    Proof. intros. apply find_add_eq. Qed.

    Lemma agree_add : forall n v env, agree n env (Maps.add (Anon n) v env).
    Proof. intros n v env k Hk. apply find_add_neq. intros E. injection E as E. lia. Qed.

    (* e evaluates to v now, and still will after more instructions *)
    Definition has (n : Z) (env : locals) (top : option dtyp) (e : exp typ) (v : dvalue) : Prop :=
        forall p env', agree n env env' -> evals fundefs top (cv_exp e) (St p env') v.

    Lemma has_mono : forall n n' env env' top e v,
        n <= n' -> agree n env env' -> has n env top e v -> has n' env' top e v.
    Proof. intros * Hn Ha H p env'' Ha'. apply H. eapply agree_trans; eauto. Qed.

    Lemma has_temp : forall n v env top, has (n + 1) (Maps.add (Anon n) v env) top (EXP_Ident (ID_Local (Anon n))) v.
    Proof.
        intros n v env top p env' H.
        change (cv_exp (EXP_Ident (ID_Local (Anon n)))) with (EXP_Ident (ID_Local (Anon n)) : exp dtyp).
        apply runX_exp_local. etransitivity; [apply (H n); lia | apply lookup_add_eq].
    Qed.

    (** [emits m t n env Q]: if [m] succeeds when n is the next temporary, then in an
        environment env its instructions do the same as [t]. Afterwards [Q] relates the
        result of [t], the result of [m], the next temporary and the environment. *)
    Definition emits {A B : Type} (m : Emit A) (t : itree AllE B) (n : Z) (env : locals)
        (Q : B -> A -> Z -> locals -> Prop) : Prop :=
        forall a c n' p, m n = inr (a, c, n') ->
        rutt (event_rel ctx prog) (answer_rel ctx)
            (fun b (r : Res (exc + unit)) =>
                n <= n' /\ exists p' env', r = (St p' env', inr tt) /\ agree n env env' /\ Q b a n' env')
            t (runX (denote_code (cv_code c) varargs) (St p env)).

    Lemma rutt_mono : forall {E1 E2 R1 R2} REv RAns (R R' : R1 -> R2 -> Prop) (t : itree E1 R1) (t' : itree E2 R2),
        (forall a b, R a b -> R' a b) -> rutt REv RAns R t t' -> rutt REv RAns R' t t'.
    Proof.
        intros * HR H. rewrite <- (Eqit.bind_ret_r t), <- (Eqit.bind_ret_r t').
        eapply rutt_bind; [exact H |]. intros. apply rutt_Ret. auto.
    Qed.

    Lemma emits_eutt : forall A B (m : Emit A) (t t' : itree AllE B) n env Q,
        t ≈ t' -> emits m t' n env Q -> emits m t n env Q.
    Proof. intros * Ht H a c n' p E. rewrite Ht. apply (H a c n' p E). Qed.

    Lemma emits_error : forall A B err (t : itree AllE B) n env Q, emits (emit_error err : Emit A) t n env Q.
    Proof. intros * a c n' p E. discriminate. Qed.

    Lemma emits_ret : forall A B (a : A) (b : B) n env (Q : B -> A -> Z -> locals -> Prop),
        Q b a n env -> emits (ret a) (Ret b) n env Q.
    Proof.
        intros * HQ a' c n' p E. injection E as <- <- <-.
        rewrite runX_code_nil. apply rutt_Ret. split; [lia |]. exists p, env. auto using agree_refl.
    Qed.

    Lemma emits_bind : forall A A' B B' (m : Emit A) (k : A -> Emit A') (t : itree AllE B) (u : B -> itree AllE B') n env Q R,
        emits m t n env Q ->
        (forall b a n' env', n <= n' -> agree n env env' -> Q b a n' env' -> emits (k a) (u b) n' env' R) ->
        emits (bind m k) (ITree.bind t u) n env R.
    Proof.
        intros * Hm Hk a c n' p E. cbn in E.
        destruct (m n) as [| [[a1 c1] n1]] eqn:E1; [discriminate |].
        destruct (k a1 n1) as [| [[a2 c2] n2]] eqn:E2; [discriminate |].
        injection E as <- <- <-.
        rewrite cv_code_app, denote_code_app, runX_bind.
        eapply rutt_bind; [apply (Hm a1 c1 n1 p E1) |].
        intros b r (Hn & p' & env' & -> & Ha & Hq). cbn [fst snd].
        eapply rutt_mono; [| apply (Hk b a1 n1 env' Hn Ha Hq a2 c2 n2 p' E2)].
        intros b' r' (Hn' & p'' & env'' & -> & Ha' & Hr'). split; [lia |]. exists p'', env''.
        split; [reflexivity |]. split; [eapply agree_trans; eauto | exact Hr'].
    Qed.

    (** An instruction which computes a value *)
    Lemma emits_op : forall A B (e : exp typ) v (k : exp typ -> Emit A) (t : itree AllE B) n env R,
        has n env None e v ->
        (forall x env', agree n env env' -> (forall top, has (n + 1) env' top x v) -> emits (k x) t (n + 1) env' R) ->
        emits (bind (emit_op e) k) t n env R.
    Proof.
        intros * He Hk. eapply emits_eutt; [rewrite <- (Eqit.bind_ret_l tt (fun _ => t)); reflexivity |].
        eapply emits_bind with (Q := fun _ x n' env' => n' = n + 1 /\ forall top, has (n + 1) env' top x v).
        - intros x c n' p E. injection E as <- <- <-.
          change (cv_code [(IId (Anon n), INSTR_Op e, [])]) with [(IId (Anon n), INSTR_Op (cv_exp e), [] : list (metadata dtyp))].
          erewrite runX_code_cons; [| | apply runX_code_nil].
          2:{ apply runX_instr_op. apply (He p env). apply agree_refl. }
          apply rutt_Ret. split; [lia |]. exists p, (Maps.add (Anon n) v env).
          split; [reflexivity |]. split; [apply agree_add |]. split; [reflexivity |]. intros. apply has_temp.
        - intros _ x n' env' _ Ha [-> Hx]. apply Hk; assumption.
    Qed.

    Lemma cv_call : forall ret func args,
        tfmap (typ_to_dtyp []) (EmitLLVM.call ret func args)
        = D_call (typ_to_dtyp [] ret) func (map (fun '(t, e) => (typ_to_dtyp [] t, cv_exp e)) args).
    Proof.
        intros. unfold EmitLLVM.call, D_call. cbn. f_equal.
        unfold tfmap, TFunctor_list, TFunctor_list'. rewrite !map_map. apply map_ext. intros []. reflexivity.
    Qed.

    Lemma eval_args_1 : forall t e s v,
        evals fundefs (Some t) e s v -> runX (eval_args [(t, e)]) s ≈ Ret (s, inr [v]).
    Proof.
        intros. unfold eval_args. cbn. eapply runX_bind_step; [exact H |].
        eapply runX_bind_step; [apply runX_ret |]. apply runX_ret.
    Qed.

    Lemma eval_args_2 : forall t1 e1 t2 e2 s v1 v2,
        evals fundefs (Some t1) e1 s v1 -> evals fundefs (Some t2) e2 s v2 ->
        runX (eval_args [(t1, e1); (t2, e2)]) s ≈ Ret (s, inr [v1; v2]).
    Proof.
        intros. unfold eval_args. cbn. eapply runX_bind_step; [exact H |].
        eapply runX_bind_step; [apply eval_args_1; exact H0 |]. apply runX_ret.
    Qed.

    Lemma cv_int : forall z, cv_exp (EXP_Integer (Z.to_num_int z)) = EXP_Integer (Z.to_num_int z).
    Proof. reflexivity. Qed.

    (** A check: the code continues if b is true, and otherwise panics *)
    Lemma emits_check : forall A B ok code (b : bool) (e : PanicE void) (k : unit -> Emit A) (t : itree AllE B) n env R,
        has n env (Some (DTYPE_I 1 : dtyp)) ok (dvB b) ->
        (forall f, func_addr prog "panic" f ->
            event_rel ctx prog void dvalue (inl1 (inl1 e)) (inl1 (ExternalCall DTYPE_Void f [dv_i 32 code]))) ->
        (b = true -> emits (k tt) t n env R) ->
        (b = false -> exists k', t ≈ Vis (inl1 (inl1 e)) k') ->
        emits (bind (emit_check ok code) k) t n env R.
    Proof.
        intros * Hok He Htrue Hfalse a c n' p E. cbn in E.
        destruct (k tt n) as [| [[a2 c2] n2]] eqn:E2; [discriminate |]. injection E as <- <- <-.
        destruct panic_host as (Hpg & Hpd & Hpa).
        match goal with |- rutt _ _ _ _ (VellvmRun.runX _ (denote_code (cv_code (?i :: ?c)) _) _) =>
          change (cv_code (i :: c))
            with ((IVoid 0, tfmap (typ_to_dtyp []) (EmitLLVM.call TYPE_Void "check" [(TYPE_I 1, ok); (TYPE_I 32, EXP_Integer (Z.to_num_int code))]),
                   [] : list (metadata dtyp)) :: cv_code c)
        end.
        rewrite cv_call, typ_to_dtyp_void. cbn [map]. rewrite !typ_to_dtyp_I, cv_int.
        assert (Hargs : runX (eval_args [(DTYPE_I 1 : dtyp, cv_exp ok); (DTYPE_I 32 : dtyp, EXP_Integer (Z.to_num_int code))]) (St p env)
                          ≈ Ret (St p env, inr [dvB b; dv_i 32 code])).
        { apply eval_args_2; [apply Hok, agree_refl | apply ev_int]. }
        destruct b.
        - destruct (check_returns fundefs code mem fs heap p (Build_stack_frame env None (Some "")) stk globals) as [p' Hret].
          change (denote_code ((?i, ?j) :: ?c) ?va) with (ITree.bind (denote_instr (i, j) va) (fun _ => denote_code c va)).
          rewrite runX_bind.
          match goal with |- context [VellvmRun.runX _ (denote_instr ?i ?va) ?s] =>
            assert (Hcall : runX (denote_instr i va) s ≈ Ret (St p' env, inr tt))
              by (eapply runX_instr_call_void; [reflexivity | exact Hargs | exact check_global | exact check_defined | exact Hret])
          end.
          rewrite Hcall, Eqit.bind_ret_l. cbn [fst snd]. apply (Htrue eq_refl a2 c2 n2 p' E2).
        - destruct (Hfalse eq_refl) as [k' Ht]. rewrite Ht.
          change (denote_code ((?i, ?j) :: ?c) ?va) with (ITree.bind (denote_instr (i, j) va) (fun _ => denote_code c va)).
          rewrite runX_bind.
          match goal with |- context [VellvmRun.runX _ (denote_instr ?i ?va) ?s] =>
            assert (Hcall : exists k, runX (denote_instr i va) s ≈ Vis (inl1 (ExternalCall DTYPE_Void panic_addr [dv_i 32 code])) k)
              by (eapply runX_instr_call_void_vis;
                    [reflexivity | exact Hargs | exact check_global | exact check_defined | apply check_panics; assumption])
          end.
          destruct Hcall as [k'' Hcall]. rewrite Hcall, Eqit.bind_vis.
          apply rutt_Vis; [exact (He _ Hpa) | intros []].
    Qed.

    (** A telemetry read: the value it returns is the one the host chose *)
    Lemma emits_tlm : forall chan ty name r n env,
        Integers.signed (@Integers.repr 64 chan) = chan ->
        ctx chan = Some ty ->
        tlm_func ty = Some (name, r) ->
        emits (emit_instr (EmitLLVM.call (typ_of_rep r) name [(i64, int_lit chan)]))
            (ITree.trigger (inr1 (GetTlm chan)) : itree AllE Value) n env
            (fun v x n' env' => exists d, value_rel r v d /\ forall top, has n' env' top x d).
    Proof.
        intros * Hchan Hctx Hfunc a c n' p E. injection E as <- <- <-.
        edestruct tlm_host as (f & Hg & Hd & Ha); [exact Hfunc |].
        change (cv_code [(IId (Anon n), ?i, [])])
          with [(IId (Anon n), tfmap (typ_to_dtyp []) i, [] : list (metadata dtyp))].
        rewrite cv_call, typ_to_dtyp_rep. cbn [map]. unfold i64, int_lit. rewrite typ_to_dtyp_I, cv_int.
        change (denote_code [(?i, ?j)] ?va) with (ITree.bind (denote_instr (i, j) va) (fun _ => denote_code [] va)).
        assert (Hi : intrinsic_exp (EXP_Ident (ID_Global (Name name)) : exp dtyp) = None).
        { destruct ty; try discriminate; injection Hfunc as <- _; reflexivity. }
        rewrite runX_bind.
        assert (Hargs : runX (eval_args [(DTYPE_I 64 : dtyp, EXP_Integer (Z.to_num_int chan))]) (St p env)
                          ≈ Ret (St p env, inr [dv_i 64 chan])) by (apply eval_args_1, ev_int).
        match goal with |- context [VellvmRun.runX _ (denote_instr ?i ?va) ?s] =>
          assert (Hcall : runX (denote_instr i va) s
                            ≈ Vis (inl1 (ExternalCall (dtyp_of_rep r) f [dv_i 64 chan]))
                                  (fun d => Ret (St p (Maps.add (Anon n) d env), inr tt)))
            by (apply runX_instr_call_host; assumption)
        end.
        rewrite Hcall, Eqit.bind_vis. unfold ITree.trigger.
        apply rutt_Vis.
        - pose proof (ER_GetTlm ctx prog f (Integers.repr chan) ty name r) as H. rewrite Hchan in H. apply H; assumption.
        - intros v d Hans. rewrite Eqit.bind_ret_l. cbn [fst snd]. rewrite runX_code_nil.
          apply rutt_Ret. split; [lia |]. exists p, (Maps.add (Anon n) d env).
          split; [reflexivity |]. split; [apply agree_add |].
          exists d. split; [exact (answer_rel_tlm _ _ _ _ _ _ _ _ Hctx Hfunc Hans) | intros; apply has_temp].
    Qed.
End Emits.
