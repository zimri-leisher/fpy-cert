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
From FpyCert Require Import VellvmRun VellvmMem VellvmMem64 Syntax State Denote HostInterface EmitLLVM EmitEval RelateFpyToLLVM.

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

Lemma typ_to_dtyp_ptr : forall env, typ_to_dtyp env (TYPE_Pointer None) = DTYPE_Pointer.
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

    (* A bitcast between two types of the same size: the bytes of the value, read as the
       other type *)
    Lemma ev_bitcast : forall top from a to s va bytes v,
        evals (Some from) a s va ->
        dtyp_eqb from to = false ->
        N.eqb (Sizeof.Bit_sizeof_dtyp from) (Sizeof.Bit_sizeof_dtyp to) = true ->
        dvalue_to_memory_bytes from va None = raise_ret bytes ->
        memory_bytes_to_dvalue bytes to = raise_ret v ->
        evals top (OP_Conversion CONV_Bitcast from a to) s v.
    Proof.
        intros * Ha Hne Hsz Hb Hv. unfold evals, denote_exp' in *. cbn. unfold withCall in *.
        rewrite translate_bind. eapply runX_bind_step; [exact Ha |].
        unfold convert. rewrite Hne, Hsz. cbn in Hb. rewrite Hb. cbv beta iota.
        rewrite Hv. cbn. rewrite translate_ret. apply runX_ret.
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

    (** A call to a function of the host is an event, and what happens next depends on the
        host's answer. *)
    Lemma runF_host_call : forall A name args (k : dvalue -> CFGtop A) s,
        runF (ITree.bind (trigger (HostCall name args)) k) s
          ≈ Vis (inl1 (HostCall name args)) (fun d => runF (k d) s).
    Proof.
        intros. rewrite runF_bind.
        unfold VellvmRun.runF, interp_mcfg, interp_intrinsics.
        rewrite interp_mrec_trigger. cbn. rewrite interp_trigger. cbn. unfold F_trigger, E_trigger.
        rewrite interp_state_trigger. cbn.
        repeat (first [rewrite Eqit.bind_bind | rewrite Eqit.bind_trigger | rewrite Eqit.bind_vis]; cbn).
        apply eqit_Vis. intros d. repeat (rewrite Eqit.bind_ret_l; cbn). reflexivity.
    Qed.

    Lemma runF_host_panic : forall args s,
        runF (host_panic args) s ≈ Vis (inl1 (HostCall "panic" args)) (fun d => Ret (s, inr d)).
    Proof.
        intros. unfold host_panic. rewrite runF_host_call. apply eqit_Vis. intros d. apply runF_ret.
    Qed.

    Lemma runX_bind_vis_ex : forall A B X (e : MCFGEbot X) (t : CFGtop A) (f : A -> CFGtop B) s,
        (exists k, runX t s ≈ Vis e k) -> exists k, runX (ITree.bind t f) s ≈ Vis e k.
    Proof. intros * [k H]. eapply runX_bind_vis. exact H. Qed.

    (** The arguments of a call *)
    Definition eval_args (args : list (texp dtyp)) : CFGtop (list dvalue) :=
        map_monad (fun '(t, e) => denote_exp' (Some t) e) args.

    (** A call, whose result goes in a temporary, to a function which raises an event: when
        the function returns, the temporary is written. *)
    Lemma runX_instr_call_vis : forall X (e : MCFGEbot X) k dt func args vs f fden va x s,
        intrinsic_exp (EXP_Ident (ID_Global (Name func)) : exp dtyp) = None ->
        runX (eval_args args) s ≈ Ret (s, inr vs) ->
        Maps.lookup (Name func) (snd (snd s)) = Some f ->
        lookup_defn f fundefs = Some fden ->
        runF (fden vs) s ≈ Vis e k ->
        exists k', runX (denote_instr (IId x, D_call dt func args, []) va) s ≈ Vis e k' /\
            forall a s' d, k a ≈ Ret (s', inr d) -> k' a ≈ runX (lwrite x d) s'.
    Proof.
        intros * Hi Ha Hg Hf Hr. destruct s as [m [ls g]]. cbn in Hg. unfold D_call.
        Opaque intrinsic_exp map_monad. cbn. cbn in Hi. rewrite Hi. Transparent intrinsic_exp map_monad.
        rewrite map_map. cbn. rewrite map_id.
        eexists. split.
        - rewrite (runX_bind_ok _ _ _ _ _ _ _ _ Ha). rewrite runX_bind.
          rewrite (runX_bind_ok _ _ _ _ _ _ _ _ (runX_exp_global _ _ _ _ _ _ _ Hg)).
          rewrite runX_bind, (runX_call _ _ _ _ _ _ Hf), Hr.
          repeat rewrite Eqit.bind_vis. reflexivity.
        - intros a s' d Hk. cbn beta.
          rewrite Hk. repeat (rewrite Eqit.bind_ret_l; cbn). rewrite runX_ret, Eqit.bind_ret_l. reflexivity.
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
        lookup_defn f fundefs = Some host_panic ->
        exists k,
        runF (denote_function D_check [dvB false; dv_i 32 code])
            (mkState (mkMemoryStack mem fs heap) p, ((fr, stk), g))
          ≈ Vis (panic_call code) k.
    Proof.
        intros * Hg Hf. unfold panic_call.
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
              ≈ Vis (inl1 (HostCall "panic" [dv_i 32 code])) k).
        { destruct E as [k E]. eapply runF_bind_vis. exact E. }
        unfold denote_cfg_map.
        enough (E : exists k,
            runX (denote_ocfg [check_entry; check_pass; check_fail] (Some varg) (Name "entry", Name "entry"))
                (ST (mkState (mkMemoryStack mem (Snoc fs []) heap) (next_provenance p))
                    (Maps.add (Name "ok") (dvB false) (Maps.add (Name "code") (dv_i 32 code) Maps.empty))
                    None (Some "") (fr :: stk) g)
              ≈ Vis (inl1 (HostCall "panic" [dv_i 32 code])) k).
        { destruct E as [k E]. eapply runX_bind_vis. exact E. }
        eapply runX_ocfg_jump_vis; [reflexivity | exact (check_entry_runs _ false _ _ _ _) |].
        match goal with |- exists k, VellvmRun.runX _ ?t ?s ≈ _ =>
          enough (E : exists k, runX (denote_block check_fail (Name "entry") (Some varg)) s
                        ≈ Vis (inl1 (HostCall "panic" [dv_i 32 code])) k)
        end.
        { destruct E as [k E].
          eexists. rewrite (denote_ocfg_unfold_find _ _ _ _ check_fail) by reflexivity.
          rewrite runX_bind, E, Eqit.bind_vis. reflexivity. }
        unfold denote_block. eapply runX_bind_step_vis; [apply runX_phis_nil |].
        enough (E : exists k, runX (denote_code (blk_code check_fail) (Some varg))
                (ST (mkState (mkMemoryStack mem (Snoc fs []) heap) (next_provenance p))
                    (Maps.add (Name "ok") (dvB false) (Maps.add (Name "code") (dv_i 32 code) Maps.empty))
                    None (Some "") (fr :: stk) g)
              ≈ Vis (inl1 (HostCall "panic" [dv_i 32 code])) k).
        { destruct E as [k E]. eapply runX_bind_vis. exact E. }
        cbn [blk_code check_fail D_block denote_code].
        unfold denote_code. cbn [loop_monad].
        eapply runX_bind_vis_ex.
        eapply runX_instr_call_void_vis with (func := "panic");
          [reflexivity | | exact Hg | exact Hf | eexists; apply runF_host_panic].
        eapply runX_bind_step; [apply runX_exp_local; reflexivity |].
        eapply runX_bind_step; [apply runX_ret |]. apply runX_ret.
    Qed.
End Calls.

(** * What @tlm does to memory *)

(* The bytes from address a on belong to the allocation q *)
Definition allocated (a : Z) (q : N) (len : Z) (mem : memory) : Prop :=
    forall i, 0 <= i < len -> exists b, IM.find (a + i) mem = Some (b, Some q).

(* The memory after writing bytes from address a on *)
Fixpoint write_bytes (a : Z) (q : N) (bytes : list (@Integers.bit_int 8)) (mem : memory) : memory :=
    match bytes with
    | [] => mem
    | b :: bytes' => write_bytes (a + 1) q bytes' (IM.add a (BYTE_I b, Some q) mem)
    end.

Lemma find_add_same : forall k (v : byte) (mem : memory), IM.find k (IM.add k v mem) = Some v.
Proof. intros. apply IP.F.add_eq_o. reflexivity. Qed.

Lemma find_add_other : forall k k' (v : byte) (mem : memory), k <> k' -> IM.find k' (IM.add k v mem) = IM.find k' mem.
Proof. intros. apply IP.F.add_neq_o. exact H. Qed.

Lemma find_write_bytes_below : forall bytes a q mem k,
    k < a -> IM.find k (write_bytes a q bytes mem) = IM.find k mem.
Proof.
    induction bytes as [| b bytes IH]; intros * Hk; cbn [write_bytes]; [reflexivity |].
    rewrite IH by lia. apply find_add_other. lia.
Qed.

(* The bytes are there afterwards *)
Lemma find_write_bytes : forall bytes a q mem i b,
    nth_error bytes i = Some b ->
    IM.find (a + Z.of_nat i) (write_bytes a q bytes mem) = Some (BYTE_I b, Some q).
Proof.
    induction bytes as [| b0 bytes IH]; intros * Hi; [destruct i; discriminate |].
    cbn [write_bytes]. destruct i as [| i].
    - injection Hi as <-. rewrite find_write_bytes_below by lia.
      replace (a + Z.of_nat 0) with a by lia. apply find_add_same.
    - replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply IH. exact Hi.
Qed.

(* Writing to an allocation doesn't change which allocation any address belongs to *)
Lemma write_bytes_allocated : forall bytes a q mem a' q' len,
    allocated a q (Z.of_nat (length bytes)) mem ->
    allocated a' q' len mem ->
    allocated a' q' len (write_bytes a q bytes mem).
Proof.
    induction bytes as [| b bytes IH]; intros * Ha Ha'; [exact Ha' |].
    cbn [write_bytes]. cbn [length] in Ha.
    assert (Hadd : forall a2 q2 len2, allocated a2 q2 len2 mem -> allocated a2 q2 len2 (IM.add a (BYTE_I b, Some q) mem)).
    { intros a2 q2 len2 H i Hi. destruct (H i Hi) as [b2 Hb2].
      destruct (Z.eq_dec a (a2 + i)) as [E | E].
      - destruct (Ha 0 ltac:(lia)) as [b0 Hb0]. replace (a + 0) with (a2 + i) in Hb0 by lia.
        rewrite Hb0 in Hb2. injection Hb2 as _ <-. rewrite <- E. eexists. apply find_add_same.
      - exists b2. rewrite find_add_other by exact E. exact Hb2. }
    apply IH; [| apply Hadd, Ha'].
    intros i Hi. replace (a + 1 + i) with (a + (i + 1)) by lia. apply (Hadd a q _ Ha). lia.
Qed.

Section HostMemory.
    Variable fundefs : IntMap function_denotation.
    Notation runF := (runF fundefs).

    Lemma runF_store_bytes : forall bytes a q mem fs heap p rest,
        allocated a q (Z.of_nat (length bytes)) mem ->
        runF (store_bytes (a, Some [q]) (map dv_byte bytes)) (mkState (mkMemoryStack mem fs heap) p, rest)
          ≈ Ret ((mkState (mkMemoryStack (write_bytes a q bytes mem) fs heap) p, rest), tt).
    Proof.
        induction bytes as [| b bytes IH]; intros * Ha; cbn [map store_bytes write_bytes]; [apply runF_ret |].
        cbn [length] in Ha. destruct (Ha 0 ltac:(lia)) as [b0 Hb0]. replace (a + 0) with a in Hb0 by lia.
        eapply runF_bind_step.
        { unfold store. eapply runF_mem_eq. eapply mem_store8. exact Hb0. }
        rewrite ptr_byte_offset_eq. cbn [EOU_to_itree]. unfold ret, Monad_itree. rewrite Eqit.bind_ret_l.
        apply IH. intros i Hi. destruct (Ha (i + 1) ltac:(lia)) as [b1 Hb1].
        replace (a + 1 + i) with (a + (i + 1)) by lia.
        destruct (Z.eq_dec a (a + (i + 1))) as [E | E]; [lia |].
        exists b1. rewrite find_add_other by exact E. exact Hb1.
    Qed.

    (** With the host's answer, @tlm writes the bytes of the time and of the value, and
        returns what the host says. *)
    Lemma runF_write_tlm_answer : forall valid time value ta tq va vq mem fs heap p rest,
        allocated ta tq (Z.of_nat (length time)) mem ->
        allocated va vq (Z.of_nat (length value)) mem ->
        runF (write_tlm_answer (ta, Some [tq]) (va, Some [vq]) (tlm_answer valid time value))
            (mkState (mkMemoryStack mem fs heap) p, rest)
          ≈ Ret ((mkState (mkMemoryStack (write_bytes va vq value (write_bytes ta tq time mem)) fs heap) p, rest),
                 inr (dv_i 32 valid)).
    Proof.
        intros * Ht Hv. unfold write_tlm_answer, tlm_answer.
        eapply runF_bind_step; [apply runF_store_bytes; exact Ht |].
        eapply runF_bind_step; [apply runF_store_bytes, write_bytes_allocated; assumption |].
        apply runF_ret.
    Qed.
End HostMemory.

(** * Values from bytes *)

(** Deserializing eight bytes as a double *)
Lemma bytes_to_double : forall z0 z1 z2 z3 z4 z5 z6 z7,
    0 <= z0 < 256 -> 0 <= z1 < 256 -> 0 <= z2 < 256 -> 0 <= z3 < 256 ->
    0 <= z4 < 256 -> 0 <= z5 < 256 -> 0 <= z6 < 256 -> 0 <= z7 < 256 ->
    memory_bytes_to_dvalue
      [BYTE_I (@Integers.repr 8 z0); BYTE_I (Integers.repr z1); BYTE_I (Integers.repr z2); BYTE_I (Integers.repr z3);
       BYTE_I (Integers.repr z4); BYTE_I (Integers.repr z5); BYTE_I (Integers.repr z6); BYTE_I (Integers.repr z7)]
      (DTYPE_FP FP_double)
    = raise_ret (DVALUE_Base (DVALUE_Double (Float.of_bits (Integers.repr (bytes8 z0 z1 z2 z3 z4 z5 z6 z7))))).
Proof.
    intros. cbn -[Z.shiftl Float.of_bits]. rewrite !byte_mod by lia.
    repeat (rewrite shl8_repr64 || rewrite add_repr64). unfold bytes8. do 5 f_equal. lia.
Qed.

(** What a bitcast from i64 to double does: the bytes of the integer are the bits of the double *)
Lemma bitcast_i64_double : forall x : @Integers.bit_int 64,
    exists bytes,
        dvalue_to_memory_bytes (DTYPE_I 64) (DVALUE_Base (DVALUE_I 64 x)) None = raise_ret bytes /\
        memory_bytes_to_dvalue bytes (DTYPE_FP FP_double) = raise_ret (DVALUE_Base (DVALUE_Double (Float.of_bits x))).
Proof.
    intros x. pose proof (Integers.unsigned_range x) as Hx.
    replace (@Integers.modulus 64) with two64 in Hx by (vm_compute; reflexivity).
    rewrite <- (Integers.repr_unsigned x). generalize dependent (Integers.unsigned x). intros u Hu.
    eexists. split; [apply bytes_of_i64; exact Hu |].
    rewrite bytes_to_double by apply byte_k_bounds. rewrite bytes8_byte_k by exact Hu. reflexivity.
Qed.

(** * Serialization as a relation *)

(** The 8 bytes of x, highest first *)
Definition big_endian (x : Z) : list (@Integers.bit_int 8) :=
    map (fun k => Integers.repr (x / 2 ^ (8 * k))) [7; 6; 5; 4; 3; 2; 1; 0]%Z.

(** [serializes ty v bytes]: bytes are F Prime's serialization of v, which has type ty.
    It is [deserialize] as a relation ([deserialize_serializes]), which is what the proofs
    about the emitted code take apart. *)
Variant serializes : Ty -> Value -> list (@Integers.bit_int 8) -> Prop :=
    | S_Bool :
        forall b, serializes T_Bool (v_bool b) [Integers.repr (if b then serialized_true else serialized_false)]
    | S_I64 :
        forall x, serializes T_I64 (v_i64 x) (big_endian (Integers.unsigned x))
    | S_U64 :
        forall x, serializes T_U64 (v_u64 x) (big_endian (Integers.unsigned x))
    | S_F64 :
        forall f, serializes T_F64 (v_f64 f) (big_endian (Integers.unsigned (Float.to_bits f)))
    .

(** Reading the bytes of [big_endian x], highest first, gives x back *)
Lemma big_endian_value : forall x, 0 <= x < two64 ->
    fold_left (fun z (b : @Integers.bit_int 8) => z * 256 + Integers.unsigned b) (big_endian x) 0 = x.
Proof.
    intros x Hx. pose proof (bytes8_byte_k x Hx) as E. unfold bytes8, byte_k in E.
    unfold big_endian. cbn [map fold_left]. rewrite !Integers.unsigned_repr_eq.
    replace (@Integers.modulus 8) with 256 by (vm_compute; reflexivity).
    revert E.
    repeat match goal with |- context [(?a / ?b) mod 256] => generalize ((a / b) mod 256); intro end.
    intros. lia.
Qed.

Lemma of_big_endian_app : forall bytes b,
    of_big_endian (bytes ++ [b]) = of_big_endian bytes * 256 + Integers.unsigned b.
Proof. intros. unfold of_big_endian. rewrite fold_left_app. reflexivity. Qed.

(** Different bytes are different numbers *)
Lemma of_big_endian_inj : forall bytes bytes' : list (@Integers.bit_int 8),
    length bytes = length bytes' -> of_big_endian bytes = of_big_endian bytes' -> bytes = bytes'.
Proof.
    induction bytes as [| b bytes IH] using rev_ind; intros bytes' Hlen E.
    - destruct bytes'; [reflexivity | discriminate].
    - destruct bytes' as [| b' bytes' _] using rev_ind.
      + rewrite length_app in Hlen. cbn [length] in Hlen. lia.
      + rewrite !of_big_endian_app in E. rewrite !length_app in Hlen. cbn [length] in Hlen.
        pose proof (Integers.unsigned_range b) as Hb. pose proof (Integers.unsigned_range b') as Hb'.
        replace (@Integers.modulus 8) with 256 in Hb, Hb' by (vm_compute; reflexivity).
        assert (Eb : Integers.unsigned b = Integers.unsigned b') by lia.
        assert (Ebytes : of_big_endian bytes = of_big_endian bytes') by lia.
        rewrite (IH bytes') by (lia || exact Ebytes).
        rewrite <- (Integers.repr_unsigned b), Eb, Integers.repr_unsigned. reflexivity.
Qed.

(** n bytes are a number below 256 ^ n *)
Lemma of_big_endian_range : forall bytes : list (@Integers.bit_int 8),
    0 <= of_big_endian bytes < 256 ^ Z.of_nat (length bytes).
Proof.
    induction bytes as [| b bytes IH] using rev_ind; [unfold of_big_endian; cbn; lia |].
    rewrite of_big_endian_app, length_app. cbn [length].
    rewrite Nat.add_1_r, Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    pose proof (Integers.unsigned_range b) as Hb.
    replace (@Integers.modulus 8) with 256 in Hb by (vm_compute; reflexivity).
    lia.
Qed.

Lemma of_big_endian_range64 : forall bytes : list (@Integers.bit_int 8),
    length bytes = 8%nat -> 0 <= of_big_endian bytes < two64.
Proof. intros bytes Hlen. pose proof (of_big_endian_range bytes) as H. rewrite Hlen in H. exact H. Qed.

(** The other direction of [big_endian_value] *)
Lemma big_endian_of_big_endian : forall bytes : list (@Integers.bit_int 8),
    length bytes = 8%nat -> big_endian (of_big_endian bytes) = bytes.
Proof.
    intros bytes Hlen. apply of_big_endian_inj; [rewrite Hlen; reflexivity |].
    unfold of_big_endian at 1. apply big_endian_value, of_big_endian_range64, Hlen.
Qed.

(** 8 bytes are the bytes of the 64 bits which they are *)
Lemma big_endian_repr64 : forall bytes : list (@Integers.bit_int 8),
    length bytes = 8%nat ->
    big_endian (Integers.unsigned (@Integers.repr 64 (of_big_endian bytes))) = bytes.
Proof.
    intros bytes Hlen. rewrite unsigned_repr64 by (apply of_big_endian_range64, Hlen).
    apply big_endian_of_big_endian, Hlen.
Qed.

Lemma of_big_endian_unsigned : forall x : @Integers.bit_int 64,
    of_big_endian (big_endian (Integers.unsigned x)) = Integers.unsigned x.
Proof.
    intros x. unfold of_big_endian. apply big_endian_value.
    pose proof (Integers.unsigned_range x) as H. rewrite modulus_64 in H. exact H.
Qed.

Lemma big_endian_length : forall x, Z.of_nat (length (big_endian x)) = 8.
Proof. reflexivity. Qed.

(** [deserialize] gives v for exactly the bytes which [serializes] relates to v *)
Lemma deserialize_serializes : forall ty bytes v,
    deserialize ty bytes = Some v <-> serializes ty v bytes.
Proof.
    intros ty bytes v. unfold deserialize. split.
    - intros E.
      destruct (serialized_size ty) as [size |] eqn:Hsize; [| discriminate].
      destruct (Z.eqb_spec (Z.of_nat (length bytes)) size) as [Hlen |]; [| discriminate].
      destruct ty; try discriminate; injection Hsize as <-; cbn [scalar_of_bits] in E.
      + (* bool: one byte, which is true or false *)
        destruct bytes as [| b [| ? ?]]; cbn [length] in Hlen; try lia.
        replace (of_big_endian [b]) with (Integers.unsigned b) in E
          by (unfold of_big_endian; cbn [fold_left]; lia).
        destruct (Z.eqb_spec (Integers.unsigned b) serialized_true) as [Ht |].
        * injection E as <-. rewrite <- (Integers.repr_unsigned b), Ht. exact (S_Bool true).
        * destruct (Z.eqb_spec (Integers.unsigned b) serialized_false) as [Hf |]; [| discriminate].
          injection E as <-. rewrite <- (Integers.repr_unsigned b), Hf. exact (S_Bool false).
      + (* f64 *)
        injection E as <-. assert (Hlen8 : length bytes = 8%nat) by lia.
        pose proof (S_F64 (Float.of_bits (Integers.repr (of_big_endian bytes)))) as H.
        rewrite Float.to_of_bits, (big_endian_repr64 bytes Hlen8) in H. exact H.
      + (* i64 *)
        injection E as <-. assert (Hlen8 : length bytes = 8%nat) by lia.
        pose proof (S_I64 (Integers.repr (of_big_endian bytes))) as H.
        rewrite (big_endian_repr64 bytes Hlen8) in H. exact H.
      + (* u64 *)
        injection E as <-. assert (Hlen8 : length bytes = 8%nat) by lia.
        pose proof (S_U64 (Integers.repr (of_big_endian bytes))) as H.
        rewrite (big_endian_repr64 bytes Hlen8) in H. exact H.
    - intros H. destruct H; cbn [serialized_size].
      + destruct b; reflexivity.
      + rewrite big_endian_length, Z.eqb_refl. cbn [scalar_of_bits].
        rewrite of_big_endian_unsigned, Integers.repr_unsigned. reflexivity.
      + rewrite big_endian_length, Z.eqb_refl. cbn [scalar_of_bits].
        rewrite of_big_endian_unsigned, Integers.repr_unsigned. reflexivity.
      + rewrite big_endian_length, Z.eqb_refl. cbn [scalar_of_bits].
        rewrite of_big_endian_unsigned, Integers.repr_unsigned, Float.of_to_bits. reflexivity.
Qed.

(** * The program logic *)

(** What we assume about the host's answer to a telemetry read *)
Lemma answer_rel_tlm : forall ctx z ty v call d,
    ctx z = Some ty ->
    answer_rel ctx Value dvalue (inr1 (GetTlm z)) v (inl1 call) d ->
    exists time bytes,
        d = tlm_answer 0 time bytes /\ Z.of_nat (length time) = time_size /\ serializes ty v bytes.
Proof.
    intros * Hctx H. inversion H.
    repeat match goal with E : existT _ _ _ = existT _ _ _ |- _ => apply Classical_Prop.EqdepTheory.inj_pair2 in E end.
    subst.
    match goal with Hs : deserialize ?ty' _ = _ |- _ =>
        replace ty' with ty in Hs by congruence; apply deserialize_serializes in Hs
    end.
    eexists _, _. split; [reflexivity |]. split; eassumption.
Qed.
Arguments answer_rel_tlm : clear implicits.

Lemma serializes_length : forall ty v bytes size,
    serializes ty v bytes -> serialized_size ty = Some size -> Z.of_nat (length bytes) = size.
Proof. intros * H E. destruct H; injection E as <-; reflexivity. Qed.

Lemma serialized_size_bound : forall ty size, serialized_size ty = Some size -> 0 <= size <= 8.
Proof. intros * E. destruct ty; try discriminate; injection E as <-; lia. Qed.

Lemma allocated_shrink : forall a q len len' mem, len' <= len -> allocated a q len mem -> allocated a q len' mem.
Proof. intros * Hlen H i Hi. apply H. lia. Qed.

Section Emits.
    Variable ctx : tlm_ctx.
    Variable fundefs : IntMap function_denotation.
    (* the parts of the interpreter's state which don't change while @fpy_main's body runs *)
    Variables (fs : Framestack) (heap : Heap) (stk : stack) (globals : global_env).
    Variable varargs : option ptr.

    Variable check_addr : dvalue.
    Hypothesis check_global : Maps.lookup (Name "check") globals = Some check_addr.
    Hypothesis check_defined : lookup_defn check_addr fundefs = Some (denote_function D_check).

    (* f is the address of the host's function `name`, which does what `model` says *)
    Definition is_host_func (name : string) (model : function_denotation) (f : dvalue) : Prop :=
        Maps.lookup (Name name) globals = Some f /\
        lookup_defn f fundefs = Some model.

    Variables (panic_addr tlm_addr : dvalue).
    Hypothesis panic_host : is_host_func "panic" host_panic panic_addr.
    Hypothesis tlm_host : is_host_func "tlm" host_tlm tlm_addr.

    (* The two buffers of @fpy_main: the address and the allocation of each, and the size
       of the one for values *)
    Variables (time_addr : Z) (time_id : N) (value_addr : Z) (value_id : N) (cap : Z).

    Notation runX := (runX fundefs).
    Notation locals := (rmap dvalue).

    (* The memory while @fpy_main's body runs. Calls change the provenance counter, and
       @tlm changes the bytes of the buffers. *)
    Notation Mem mem p := (mkState (mkMemoryStack mem fs heap) p).

    (* The state while @fpy_main's body runs *)
    Notation St m env := (ST m env None (Some "") stk globals).

    (* The buffers are allocated *)
    Definition bufs (mem : memory) : Prop :=
        allocated time_addr time_id time_size mem /\ allocated value_addr value_id cap mem.

    Definition time_ptr : dvalue := DVALUE_Base (DVALUE_Pointer (time_addr, Some [time_id])).
    Definition value_ptr : dvalue := DVALUE_Base (DVALUE_Pointer (value_addr, Some [value_id])).

    (* %tlm_time and %tlm_value point to the buffers *)
    Definition named (env : locals) : Prop :=
        Maps.lookup (Name "tlm_time") env = Some time_ptr /\
        Maps.lookup (Name "tlm_value") env = Some value_ptr.

    (* The temporaries below n, and the locals with a name, are the same *)
    Definition agree (n : Z) (env env' : locals) : Prop :=
        forall x, match x with Anon k => k < n | _ => True end -> Maps.lookup x env' = Maps.lookup x env.

    Lemma agree_refl : forall n env, agree n env env.
    Proof. intros n env x _. reflexivity. Qed.

    Lemma agree_trans : forall n n' env env' env'',
        n <= n' -> agree n env env' -> agree n' env' env'' -> agree n env env''.
    Proof.
        intros * Hn H H' x Hx. transitivity (Maps.lookup x env'); [apply H' | apply H, Hx].
        destruct x; cbn in *; trivial. lia.
    Qed.

    Lemma lookup_add_eq : forall k (v : dvalue) (env : locals), Maps.lookup k (Maps.add k v env) = Some v.
    Proof. intros. apply find_add_eq. Qed.

    Lemma agree_add : forall n v env, agree n env (Maps.add (Anon n) v env).
    Proof. intros n v env x Hx. apply find_add_neq. intros <-. cbn in Hx. lia. Qed.

    Lemma named_agree : forall n env env', agree n env env' -> named env -> named env'.
    Proof.
        intros * H [Ht Hv]. split.
        - rewrite <- Ht. apply (H (Name "tlm_time")). exact I.
        - rewrite <- Hv. apply (H (Name "tlm_value")). exact I.
    Qed.

    (* e evaluates to v now, and still will after more instructions *)
    Definition has (n : Z) (env : locals) (top : option dtyp) (e : exp typ) (v : dvalue) : Prop :=
        forall m env', agree n env env' -> evals fundefs top (cv_exp e) (St m env') v.

    Lemma has_mono : forall n n' env env' top e v,
        n <= n' -> agree n env env' -> has n env top e v -> has n' env' top e v.
    Proof. intros * Hn Ha H p env'' Ha'. apply H. eapply agree_trans; eauto. Qed.

    Lemma has_temp : forall n v env top, has (n + 1) (Maps.add (Anon n) v env) top (EXP_Ident (ID_Local (Anon n))) v.
    Proof.
        intros n v env top p env' H.
        change (cv_exp (EXP_Ident (ID_Local (Anon n)))) with (EXP_Ident (ID_Local (Anon n)) : exp dtyp).
        apply runX_exp_local. etransitivity; [apply (H (Anon n)); cbn; lia | apply lookup_add_eq].
    Qed.

    (** [emits m t n env Q]: if [m] succeeds when n is the next temporary, then in an
        environment env, and a memory with the buffers, its instructions do the same as
        [t]. Afterwards [Q] relates the result of [t], the result of [m], the next temporary
        and the environment. *)
    Definition emits {A B : Type} (m : Emit A) (t : itree AllE B) (n : Z) (env : locals)
        (Q : B -> A -> Z -> locals -> Prop) : Prop :=
        forall a c n' mem p, m n = inr (a, c, n') -> bufs mem -> named env ->
        rutt (event_rel ctx) (answer_rel ctx)
            (fun b (r : Res (exc + unit)) =>
                n <= n' /\ exists mem' p' env',
                    r = (St (Mem mem' p') env', inr tt) /\ bufs mem' /\ agree n env env' /\ Q b a n' env')
            t (runX (denote_code (cv_code c) varargs) (St (Mem mem p) env)).

    Lemma rutt_mono : forall {E1 E2 R1 R2} REv RAns (R R' : R1 -> R2 -> Prop) (t : itree E1 R1) (t' : itree E2 R2),
        (forall a b, R a b -> R' a b) -> rutt REv RAns R t t' -> rutt REv RAns R' t t'.
    Proof.
        intros * HR H. rewrite <- (Eqit.bind_ret_r t), <- (Eqit.bind_ret_r t').
        eapply rutt_bind; [exact H |]. intros. apply rutt_Ret. auto.
    Qed.

    Lemma emits_eutt : forall A B (m : Emit A) (t t' : itree AllE B) n env Q,
        t ≈ t' -> emits m t' n env Q -> emits m t n env Q.
    Proof. intros * Ht H a c n' mem p E Hm Hn. rewrite Ht. apply (H a c n' mem p E Hm Hn). Qed.

    Lemma emits_error : forall A B err (t : itree AllE B) n env Q, emits (emit_error err : Emit A) t n env Q.
    Proof. intros * a c n' mem p E. discriminate. Qed.

    Lemma emits_ret : forall A B (a : A) (b : B) n env (Q : B -> A -> Z -> locals -> Prop),
        Q b a n env -> emits (ret a) (Ret b) n env Q.
    Proof.
        intros * HQ a' c n' mem p E Hm Hn. injection E as <- <- <-.
        rewrite runX_code_nil. apply rutt_Ret. split; [lia |]. exists mem, p, env. auto using agree_refl.
    Qed.

    Lemma emits_bind : forall A A' B B' (m : Emit A) (k : A -> Emit A') (t : itree AllE B) (u : B -> itree AllE B') n env Q R,
        emits m t n env Q ->
        (forall b a n' env', n <= n' -> agree n env env' -> Q b a n' env' -> emits (k a) (u b) n' env' R) ->
        emits (bind m k) (ITree.bind t u) n env R.
    Proof.
        intros * Hm Hk a c n' mem p E Hmem Hnamed. cbn in E.
        destruct (m n) as [| [[a1 c1] n1]] eqn:E1; [discriminate |].
        destruct (k a1 n1) as [| [[a2 c2] n2]] eqn:E2; [discriminate |].
        injection E as <- <- <-.
        rewrite cv_code_app, denote_code_app, runX_bind.
        eapply rutt_bind; [apply (Hm a1 c1 n1 mem p E1 Hmem Hnamed) |].
        intros b r (Hn & mem' & p' & env' & -> & Hmem' & Ha & Hq). cbn [fst snd].
        eapply rutt_mono; [| apply (Hk b a1 n1 env' Hn Ha Hq a2 c2 n2 mem' p' E2 Hmem' (named_agree Ha Hnamed))].
        intros b' r' (Hn' & mem'' & p'' & env'' & -> & Hmem'' & Ha' & Hr'). split; [lia |]. exists mem'', p'', env''.
        split; [reflexivity |]. split; [exact Hmem'' |]. split; [eapply agree_trans; eauto | exact Hr'].
    Qed.

    (** An instruction which computes a value *)
    Lemma emits_op : forall A B (e : exp typ) v (k : exp typ -> Emit A) (t : itree AllE B) n env R,
        has n env None e v ->
        (forall x env', agree n env env' -> (forall top, has (n + 1) env' top x v) -> emits (k x) t (n + 1) env' R) ->
        emits (bind (emit_op e) k) t n env R.
    Proof.
        intros * He Hk. eapply emits_eutt; [rewrite <- (Eqit.bind_ret_l tt (fun _ => t)); reflexivity |].
        eapply emits_bind with (Q := fun _ x n' env' => n' = n + 1 /\ forall top, has (n + 1) env' top x v).
        - intros x c n' mem p E Hmem Hnamed. injection E as <- <- <-.
          change (cv_code [(IId (Anon n), INSTR_Op e, [])]) with [(IId (Anon n), INSTR_Op (cv_exp e), [] : list (metadata dtyp))].
          erewrite runX_code_cons; [| | apply runX_code_nil].
          2:{ apply runX_instr_op. apply (He (Mem mem p) env). apply agree_refl. }
          apply rutt_Ret. split; [lia |]. exists mem, p, (Maps.add (Anon n) v env).
          split; [reflexivity |]. split; [exact Hmem |]. split; [apply agree_add |]. split; [reflexivity |].
          intros. apply has_temp.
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

    (** *** Checks *)

    (* The call to @check which [emit_check] emits, as Vellvm sees it *)
    Definition D_check_call (ok : exp typ) (code : Z) : instr dtyp :=
        D_call DTYPE_Void "check" [(DTYPE_I 1 : dtyp, cv_exp ok); (DTYPE_I 32 : dtyp, EXP_Integer (Z.to_num_int code))].

    Lemma cv_check : forall ok code c,
        cv_code ((IVoid 0, EmitLLVM.call TYPE_Void "check" [(TYPE_I 1, ok); (TYPE_I 32, EXP_Integer (Z.to_num_int code))], []) :: c)
        = (IVoid 0, D_check_call ok code, []) :: cv_code c.
    Proof.
        intros.
        change (cv_code (?i :: c))
          with ((IVoid 0, tfmap (typ_to_dtyp []) (EmitLLVM.call TYPE_Void "check" [(TYPE_I 1, ok); (TYPE_I 32, EXP_Integer (Z.to_num_int code))]),
                 [] : list (metadata dtyp)) :: cv_code c).
        rewrite cv_call, typ_to_dtyp_void. cbn [map]. rewrite !typ_to_dtyp_I, cv_int. reflexivity.
    Qed.

    Lemma denote_code_cons : forall (i : instr_id * instr dtyp * list (metadata dtyp)) c va s,
        runX (denote_code (i :: c) va) s
          ≈ ITree.bind (runX (denote_instr i va) s)
              (fun sr => match snd sr with
                         | inl x => Ret (fst sr, inl x)
                         | inr _ => runX (denote_code c va) (fst sr)
                         end).
    Proof.
        intros i c va s.
        change (denote_code (i :: c) va) with (ITree.bind (denote_instr i va) (fun _ => denote_code c va)).
        apply runX_bind.
    Qed.

    (** A check which passes: @check returns *)
    Lemma runX_check_true : forall ok code mem p env,
        evals fundefs (Some (DTYPE_I 1 : dtyp)) (cv_exp ok) (St (Mem mem p) env) (dvB true) ->
        exists p',
        runX (denote_instr (IVoid 0, D_check_call ok code, []) varargs) (St (Mem mem p) env)
          ≈ Ret (St (Mem mem p') env, inr tt).
    Proof.
        intros * Hok.
        destruct (check_returns fundefs code mem fs heap p (Build_stack_frame env None (Some "")) stk globals) as [p' Hret].
        exists p'. eapply runX_instr_call_void; [reflexivity | | exact check_global | exact check_defined | exact Hret].
        apply eval_args_2; [exact Hok | apply ev_int].
    Qed.

    (** A check which fails: @check calls the host's @panic *)
    Lemma runX_check_false : forall ok code mem p env,
        evals fundefs (Some (DTYPE_I 1 : dtyp)) (cv_exp ok) (St (Mem mem p) env) (dvB false) ->
        exists k,
        runX (denote_instr (IVoid 0, D_check_call ok code, []) varargs) (St (Mem mem p) env) ≈ Vis (panic_call code) k.
    Proof.
        intros * Hok. destruct panic_host as (Hpg & Hpd).
        eapply runX_instr_call_void_vis;
          [reflexivity | | exact check_global | exact check_defined | eapply check_panics; eassumption].
        apply eval_args_2; [exact Hok | apply ev_int].
    Qed.

    (** A check: the code continues if b is true, and otherwise panics *)
    Lemma emits_check : forall A B ok code (b : bool) (e : PanicE void) (k : unit -> Emit A) (t : itree AllE B) n env R,
        has n env (Some (DTYPE_I 1 : dtyp)) ok (dvB b) ->
        event_rel ctx void dvalue (inl1 (inl1 e)) (panic_call code) ->
        (b = true -> emits (k tt) t n env R) ->
        (b = false -> exists k', t ≈ Vis (inl1 (inl1 e)) k') ->
        emits (bind (emit_check ok code) k) t n env R.
    Proof.
        intros * Hok He Htrue Hfalse a c n' mem p E Hmem Hnamed. cbn in E.
        destruct (k tt n) as [| [[a2 c2] n2]] eqn:E2; [discriminate |]. injection E as <- <- <-.
        cbn [app]. rewrite cv_check, denote_code_cons.
        destruct b.
        - destruct (@runX_check_true ok code mem p env (Hok _ _ (@agree_refl n env))) as [p' Hcall].
          rewrite Hcall, Eqit.bind_ret_l. cbn [fst snd].
          apply (Htrue eq_refl a2 c2 n2 mem p' E2 Hmem Hnamed).
        - destruct (Hfalse eq_refl) as [k' Ht]. rewrite Ht.
          destruct (@runX_check_false ok code mem p env (Hok _ _ (@agree_refl n env))) as [k'' Hcall].
          rewrite Hcall, Eqit.bind_vis.
          apply rutt_Vis; [exact He | intros []].
    Qed.

    (** A check which always passes *)
    Lemma emits_check_true : forall A B ok code (k : unit -> Emit A) (t : itree AllE B) n env R,
        has n env (Some (DTYPE_I 1 : dtyp)) ok (dvB true) ->
        emits (k tt) t n env R ->
        emits (bind (emit_check ok code) k) t n env R.
    Proof.
        intros * Hok Hk a c n' mem p E Hmem Hnamed. cbn in E.
        destruct (k tt n) as [| [[a2 c2] n2]] eqn:E2; [discriminate |]. injection E as <- <- <-.
        cbn [app]. rewrite cv_check, denote_code_cons.
        destruct (@runX_check_true ok code mem p env (Hok _ _ (@agree_refl n env))) as [p' Hcall].
        rewrite Hcall, Eqit.bind_ret_l. cbn [fst snd].
        apply (Hk a2 c2 n2 mem p' E2 Hmem Hnamed).
    Qed.

    (** *** Telemetry *)

    (* The call to @tlm which [emit_tlm_read] emits, as Vellvm sees it *)
    Definition D_tlm_call (chan size : Z) : instr dtyp :=
        D_call (DTYPE_I 32) "tlm"
            [(DTYPE_I 64 : dtyp, EXP_Integer (Z.to_num_int chan));
             (DTYPE_Pointer : dtyp, EXP_Ident (ID_Local (Name "tlm_time")));
             (DTYPE_I 32 : dtyp, EXP_Integer (Z.to_num_int time_size));
             (DTYPE_Pointer : dtyp, EXP_Ident (ID_Local (Name "tlm_value")));
             (DTYPE_I 32 : dtyp, EXP_Integer (Z.to_num_int size))].

    Lemma cv_tlm_call : forall chan size,
        tfmap (typ_to_dtyp [])
            (EmitLLVM.call i32 "tlm"
                [(i64, int_lit chan); (pointer, tlm_time); (i32, int_lit time_size); (pointer, tlm_value); (i32, int_lit size)])
        = D_tlm_call chan size.
    Proof.
        intros. rewrite cv_call. unfold i32, i64, pointer, int_lit. cbn [map].
        rewrite !typ_to_dtyp_I, !typ_to_dtyp_ptr. reflexivity.
    Qed.

    (** The call to @tlm is an event. With the host's answer, the call writes the bytes of
        the time and of the value to the buffers, and the temporary gets what the host
        returns. *)
    Lemma runX_tlm_call : forall chan size n mem p env,
        named env ->
        exists k,
        runX (denote_instr (IId (Anon n), D_tlm_call chan size, []) varargs) (St (Mem mem p) env)
          ≈ Vis (tlm_call (Integers.repr chan) size) k /\
        forall valid time value,
            allocated time_addr time_id (Z.of_nat (length time)) mem ->
            allocated value_addr value_id (Z.of_nat (length value)) mem ->
            k (tlm_answer valid time value)
              ≈ Ret (St (Mem (write_bytes value_addr value_id value (write_bytes time_addr time_id time mem)) p)
                        (Maps.add (Anon n) (dv_i 32 valid) env), inr tt).
    Proof.
        intros * [Ht Hv]. destruct tlm_host as [Hg Hd].
        assert (Hargs : runX (eval_args
                    [(DTYPE_I 64 : dtyp, EXP_Integer (Z.to_num_int chan));
                     (DTYPE_Pointer : dtyp, EXP_Ident (ID_Local (Name "tlm_time")));
                     (DTYPE_I 32 : dtyp, EXP_Integer (Z.to_num_int time_size));
                     (DTYPE_Pointer : dtyp, EXP_Ident (ID_Local (Name "tlm_value")));
                     (DTYPE_I 32 : dtyp, EXP_Integer (Z.to_num_int size))]) (St (Mem mem p) env)
                  ≈ Ret (St (Mem mem p) env, inr [dv_i 64 chan; time_ptr; dv_i 32 time_size; value_ptr; dv_i 32 size])).
        { unfold eval_args. apply runX_map_monad_exps.
          apply Forall2_cons; [apply ev_int |].
          apply Forall2_cons; [apply runX_exp_local; exact Ht |].
          apply Forall2_cons; [apply ev_int |].
          apply Forall2_cons; [apply runX_exp_local; exact Hv |].
          apply Forall2_cons; [apply ev_int |].
          apply Forall2_nil. }
        assert (Hr : runF fundefs (host_tlm [dv_i 64 chan; time_ptr; dv_i 32 time_size; value_ptr; dv_i 32 size]) (St (Mem mem p) env)
                  ≈ Vis (tlm_call (Integers.repr chan) size)
                        (fun d => runF fundefs (write_tlm_answer (time_addr, Some [time_id]) (value_addr, Some [value_id]) d)
                                    (St (Mem mem p) env))).
        { unfold host_tlm, time_ptr, value_ptr. cbv beta iota. apply (runF_host_call fundefs). }
        destruct (@runX_instr_call_vis fundefs _ _ _ (DTYPE_I 32) "tlm" _ _ _ _ varargs (Anon n) _ eq_refl Hargs Hg Hd Hr)
          as (k & Hk & Hans).
        exists k. split; [exact Hk |].
        intros valid time value Hta Hva.
        rewrite (Hans _ _ _ (@runF_write_tlm_answer fundefs valid time value time_addr time_id value_addr value_id mem fs heap p _ Hta Hva)).
        apply runX_lwrite.
    Qed.

    (** *** Reading the value buffer *)

    Lemma emit_load_bytes_cons : forall off N n xs c n',
        emit_load_bytes off (S N) n = inr (xs, c, n') ->
        exists xs' c',
            emit_load_bytes (off + 1) N (n + 1 + 1) = inr (xs', c', n') /\
            xs = EXP_Ident (ID_Local (Anon (n + 1))) :: xs' /\
            c = (IId (Anon n), INSTR_Op (OP_GetElementPtr i8 (pointer, tlm_value) [(i64, int_lit off)]), [])
                :: (IId (Anon (n + 1)), INSTR_Load i8 (pointer, EXP_Ident (ID_Local (Anon n))) [], []) :: c'.
    Proof.
        intros * E. cbn [emit_load_bytes] in E. unfold emit_op, emit_instr in E. cbn [bind ret Monad_Emit] in E.
        destruct (emit_load_bytes (off + 1) N (n + 1 + 1)) as [| [[xs' c'] n'']] eqn:E'; [discriminate |].
        injection E as <- <- <-. exists xs', c'. rewrite app_nil_r. auto.
    Qed.

    Lemma cv_load_byte : forall n off c,
        cv_code ((IId (Anon n), INSTR_Op (OP_GetElementPtr i8 (pointer, tlm_value) [(i64, int_lit off)]), [])
                 :: (IId (Anon (n + 1)), INSTR_Load i8 (pointer, EXP_Ident (ID_Local (Anon n))) [], []) :: c)
        = (IId (Anon n),
           INSTR_Op (OP_GetElementPtr (DTYPE_I 8 : dtyp) (DTYPE_Pointer : dtyp, EXP_Ident (ID_Local (Name "tlm_value")))
                        [(DTYPE_I 64 : dtyp, EXP_Integer (Z.to_num_int off))]), [])
          :: (IId (Anon (n + 1)), INSTR_Load (DTYPE_I 8 : dtyp) (DTYPE_Pointer : dtyp, EXP_Ident (ID_Local (Anon n))) [], [])
          :: cv_code c.
    Proof.
        intros.
        change (cv_code (?a :: ?b :: c)) with
          ((IId (Anon n),
            INSTR_Op (OP_GetElementPtr (typ_to_dtyp [] i8) (typ_to_dtyp [] pointer, EXP_Ident (ID_Local (Name "tlm_value")))
                        [(typ_to_dtyp [] i64, EXP_Integer (Z.to_num_int off))]), [] : list (metadata dtyp))
           :: (IId (Anon (n + 1)), INSTR_Load (typ_to_dtyp [] i8) (typ_to_dtyp [] pointer, EXP_Ident (ID_Local (Anon n))) [], [])
           :: cv_code c).
        unfold i8, i64, pointer. rewrite !typ_to_dtyp_I, !typ_to_dtyp_ptr. reflexivity.
    Qed.

    (** The loads which [emit_load_bytes] emits put the bytes of the buffer in temporaries *)
    Lemma runX_load_bytes : forall bytes off n xs c n' mem p env,
        emit_load_bytes off (length bytes) n = inr (xs, c, n') ->
        (forall i b, nth_error bytes i = Some b ->
            IM.find (value_addr + (off + Z.of_nat i)) mem = Some (BYTE_I b, Some value_id)) ->
        Maps.lookup (Name "tlm_value") env = Some value_ptr ->
        0 <= off -> off + Z.of_nat (length bytes) <= two63 ->
        exists env',
            runX (denote_code (cv_code c) varargs) (St (Mem mem p) env) ≈ Ret (St (Mem mem p) env', inr tt) /\
            n <= n' /\ agree n env env' /\
            Forall2 (fun x b => forall top, has n' env' top x (dv_byte b)) xs bytes.
    Proof.
        induction bytes as [| b bytes IH]; intros * E Hmem Hv Hoff Hend.
        - injection E as <- <- <-. exists env. split; [apply runX_code_nil |].
          split; [lia |]. split; [apply agree_refl | constructor].
        - cbn [length] in E, Hend. apply emit_load_bytes_cons in E. destruct E as (xs' & c' & E & -> & ->).
          destruct (IH (off + 1) (n + 1 + 1) xs' c' n' mem p
                      (Maps.add (Anon (n + 1)) (dv_byte b) (Maps.add (Anon n) (cell value_addr value_id off) env)) E)
            as (env' & Hrun & Hn & Ha & Hxs).
          + intros i b' Hi. replace (off + 1 + Z.of_nat i) with (off + Z.of_nat (S i)) by lia. apply Hmem. exact Hi.
          + etransitivity; [apply find_add_neq; discriminate |].
            etransitivity; [apply find_add_neq; discriminate |]. exact Hv.
          + lia.
          + lia.
          + exists env'. split; [| split; [lia | split]].
            * rewrite cv_load_byte.
              eapply runX_code_cons.
              { apply runX_instr_op. apply runX_exp_gep; [apply runX_exp_local; exact Hv | apply ev_int | lia]. }
              eapply runX_code_cons; [| exact Hrun].
              eapply runX_instr_load8; [apply runX_exp_local; apply lookup_add_eq |].
              replace (value_addr + off) with (value_addr + (off + Z.of_nat 0)) by lia. apply Hmem. reflexivity.
            * eapply agree_trans; [| | exact Ha]; [lia |].
              eapply agree_trans with (n' := n + 1); [lia | apply agree_add | apply agree_add].
            * constructor; [| exact Hxs].
              intros top. eapply has_mono; [exact Hn | exact Ha | apply has_temp].
    Qed.

    Lemma emit_tlm_read_code : forall chan size n xs c n',
        emit_tlm_read chan size n = inr (xs, c, n') ->
        exists c',
            emit_load_bytes 0 (Z.to_nat size) (n + 1 + 1) = inr (xs, c', n') /\
            c = (IId (Anon n),
                 EmitLLVM.call i32 "tlm"
                    [(i64, int_lit chan); (pointer, tlm_time); (i32, int_lit time_size); (pointer, tlm_value); (i32, int_lit size)],
                 [])
                :: (IId (Anon (n + 1)), INSTR_Op (OP_ICmp false LLVMAst.Eq i32 (EXP_Ident (ID_Local (Anon n))) (int_lit 0)), [])
                :: (IVoid 0,
                    EmitLLVM.call TYPE_Void "check"
                      [(TYPE_I 1, EXP_Ident (ID_Local (Anon (n + 1)))); (TYPE_I 32, EXP_Integer (Z.to_num_int tlm_not_found_code))],
                    [])
                :: c'.
    Proof.
        intros * E. unfold emit_tlm_read, emit_check, emit_op, emit_instr in E. cbn [bind ret Monad_Emit] in E.
        destruct (emit_load_bytes 0 (Z.to_nat size) (n + 1 + 1)) as [| [[xs' c'] n'']] eqn:E'; [discriminate |].
        injection E as <- <- <-. exists c'. split; reflexivity.
    Qed.

    (* The comparison of what @tlm returned with 0, when it returned 0 *)
    Lemma runX_found : forall n mem p env,
        runX (denote_instr
                (IId (Anon (n + 1)),
                 INSTR_Op (cv_exp (OP_ICmp false LLVMAst.Eq i32 (EXP_Ident (ID_Local (Anon n))) (int_lit 0))), []) varargs)
            (St (Mem mem p) (Maps.add (Anon n) (dv_i 32 0) env))
          ≈ Ret (St (Mem mem p) (Maps.add (Anon (n + 1)) (dvB true) (Maps.add (Anon n) (dv_i 32 0) env)), inr tt).
    Proof.
        intros. apply runX_instr_op.
        change (cv_exp (OP_ICmp false LLVMAst.Eq i32 (EXP_Ident (ID_Local (Anon n))) (int_lit 0)))
          with (OP_ICmp false LLVMAst.Eq (typ_to_dtyp [] i32) (EXP_Ident (ID_Local (Anon n))) (EXP_Integer (Z.to_num_int 0)) : exp dtyp).
        unfold i32. rewrite typ_to_dtyp_I.
        eapply ev_icmp; [apply runX_exp_local; apply lookup_add_eq | apply ev_int |].
        unfold dv_i. rewrite eval_eq, Z.eqb_refl. reflexivity.
    Qed.

    (** A telemetry read: afterwards the temporaries have the bytes of the value which the
        host chose *)
    Lemma emits_tlm_read : forall chan ty size n env,
        Integers.signed (@Integers.repr 64 chan) = chan ->
        ctx chan = Some ty ->
        serialized_size ty = Some size ->
        size <= cap ->
        emits (emit_tlm_read chan size) (ITree.trigger (inr1 (GetTlm chan)) : itree AllE Value) n env
            (fun v xs n' env' => exists bytes, serializes ty v bytes /\
                Forall2 (fun x b => forall top, has n' env' top x (dv_byte b)) xs bytes).
    Proof.
        intros * Hchan Hctx Hsize Hcap xs c n' mem p E [Htime Hvalue] Hnamed.
        apply emit_tlm_read_code in E. destruct E as (c' & E & ->).
        (* the call is the event *)
        change (cv_code ((IId (Anon n), ?i, []) :: ?rest))
          with ((IId (Anon n), tfmap (typ_to_dtyp []) i, [] : list (metadata dtyp)) :: cv_code rest).
        rewrite cv_tlm_call.
        rewrite denote_code_cons.
        destruct (@runX_tlm_call chan size n mem p env Hnamed) as (k & Hk & Hans).
        rewrite Hk, Eqit.bind_vis. unfold ITree.trigger.
        apply rutt_Vis.
        { pose proof (ER_GetTlm ctx (Integers.repr chan) ty size) as H. rewrite Hchan in H. apply H; assumption. }
        (* with the host's answer, the bytes of the value are in the buffer *)
        intros v d Hd.
        destruct (answer_rel_tlm _ _ _ _ _ _ Hctx Hd) as (time & bytes & -> & Hlen & Hser).
        pose proof (serializes_length Hser Hsize) as Hbytes.
        pose proof (serialized_size_bound _ Hsize) as Hbound.
        assert (Hta : allocated time_addr time_id (Z.of_nat (length time)) mem) by (rewrite Hlen; exact Htime).
        assert (Hva : allocated value_addr value_id (Z.of_nat (length bytes)) mem)
          by (apply (@allocated_shrink value_addr value_id cap); [lia | exact Hvalue]).
        cbv beta. rewrite (Hans 0 time bytes Hta Hva), Eqit.bind_ret_l. cbn [fst snd].
        (* the rest returns: the check passes, and the loads read the bytes *)
        destruct (@runX_check_true (EXP_Ident (ID_Local (Anon (n + 1)))) tlm_not_found_code
                    (write_bytes value_addr value_id bytes (write_bytes time_addr time_id time mem)) p
                    (Maps.add (Anon (n + 1)) (dvB true) (Maps.add (Anon n) (dv_i 32 0) env))) as [p' Hcheck].
        { change (cv_exp (EXP_Ident (ID_Local (Anon (n + 1))))) with (EXP_Ident (ID_Local (Anon (n + 1))) : exp dtyp).
          apply runX_exp_local. apply lookup_add_eq. }
        replace (Z.to_nat size) with (length bytes) in E by lia.
        destruct (@runX_load_bytes bytes 0 (n + 1 + 1) xs c' n'
                    (write_bytes value_addr value_id bytes (write_bytes time_addr time_id time mem)) p'
                    (Maps.add (Anon (n + 1)) (dvB true) (Maps.add (Anon n) (dv_i 32 0) env)) E)
          as (env' & Hloads & Hn & Ha & Hxs).
        { intros i b Hi. rewrite Z.add_0_l. apply find_write_bytes. exact Hi. }
        { etransitivity; [apply find_add_neq; discriminate |].
          etransitivity; [apply find_add_neq; discriminate |]. exact (proj2 Hnamed). }
        { lia. }
        { unfold two63. lia. }
        change (cv_code ((IId (Anon (n + 1)), INSTR_Op ?e, []) :: ?rest))
          with ((IId (Anon (n + 1)), INSTR_Op (cv_exp e), [] : list (metadata dtyp)) :: cv_code rest).
        erewrite runX_code_cons; [| apply runX_found |].
        2:{ rewrite cv_check. eapply runX_code_cons; [exact Hcheck | exact Hloads]. }
        apply rutt_Ret. split; [lia |].
        exists (write_bytes value_addr value_id bytes (write_bytes time_addr time_id time mem)), p', env'.
        split; [reflexivity |]. split; [| split].
        - split; (apply write_bytes_allocated; [apply write_bytes_allocated; assumption |]);
            apply write_bytes_allocated; assumption.
        - eapply agree_trans with (n' := n + 1); [lia | apply agree_add |].
          eapply agree_trans with (n' := n + 1 + 1); [lia | apply agree_add | exact Ha].
        - exists bytes. split; [exact Hser | exact Hxs].
    Qed.
End Emits.
