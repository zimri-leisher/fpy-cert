(** The programs which [EmitLLVM] makes, as Vellvm's interpreter sees them, and
    what happens before and after @main's body runs. *)

From Stdlib Require Import ZArith String List Lia Bool.
From ExtLib Require Import Structures.Maps Structures.Monads.
From ITree Require Import ITree ITreeFacts Basics.HeterogeneousRelations Eq.Rutt Eq.RuttFacts.
From Vellvm Require Import Floats Integers Syntax Utils Params Semantics Semantics.VellvmFloats Interfaces.Memory ParamsV IPtrInfinite.
From Vellvm Require Import Implementations.Memory Semantics.Libraries.
From FpyCert Require Import VellvmRun Syntax State Denote EmitLLVM RelateFpyToLLVM EmitEval EmitLogic EmitTerm.

Import ListNotations ITreeNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

#[local] Existing Instance VellvmRun.Pa.

(** * Type conversion *)

Definition main_term (r : Rep) (e : exp dtyp) : terminator dtyp :=
    match r with
    | R_Unit => TERM_Ret_void
    | _ => TERM_Ret (dtyp_of_rep r, e)
    end.

Definition main_entry (r : Rep) (c : code dtyp) (e : exp dtyp) : LLVMAst.block dtyp :=
    D_block "entry" c (main_term r e).

Definition D_main (r : Rep) (c : code dtyp) (e : exp dtyp) : definition dtyp (cfg dtyp) :=
    D_func "main" [] [] [main_entry r c e].

Definition converted (r : Rep) (c : code typ) (e : exp typ) : mcfg dtyp :=
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (make_module r c e))).

Opaque typ_to_dtyp Z.to_num_int.

Lemma converted_definitions : forall r c e,
    m_definitions (converted r c e) = [D_check; D_main r (cv_code c) (cv_exp e)].
Proof.
    intros. unfold converted, cv_code, cv_exp, D_main, main_entry, main_term, D_check, check_entry, check_pass, check_fail, D_func, D_block, D_call.
    (* the type of a struct or of an array is converted by [typ_to_dtyp_rep] *)
    destruct r; cbv -[typ_to_dtyp Z.to_num_int typ_of_rep dtyp_of_rep];
      rewrite ?typ_to_dtyp_fn, ?typ_to_dtyp_rep; cbv -[typ_to_dtyp Z.to_num_int];
      rewrite ?typ_to_dtyp_void, ?typ_to_dtyp_I, ?typ_to_dtyp_double; reflexivity.
Qed.

Transparent typ_to_dtyp Z.to_num_int.

Lemma converted_libraries : forall P r c e, @library_functions P (m_declarations (converted r c e)) = [].
Proof. intros. reflexivity. Qed.

(* Vellvm's setup only looks at the names of the functions *)
Lemma converted_environment : forall r c e,
    build_global_environment (converted r c e) = build_global_environment (converted R_Unit [] EXP_Undef).
Proof. intros. reflexivity. Qed.

(** * Setup *)

(* Vellvm gives every function an address. The addresses of the functions which
   the module defines are different from all the others. *)
Definition setup_check (r : FusedS * unit) : bool :=
    let g := snd (snd (fst r)) in
    match ptr_of_dv (Maps.lookup (Name "panic") g),
          ptr_of_dv (Maps.lookup (Name "tlm_bool") g),
          ptr_of_dv (Maps.lookup (Name "tlm_i64") g),
          ptr_of_dv (Maps.lookup (Name "tlm_u64") g),
          ptr_of_dv (Maps.lookup (Name "tlm_f64") g),
          ptr_of_dv (Maps.lookup (Name "check") g),
          ptr_of_dv (Maps.lookup (Name "main") g) with
    | Some a1, Some a2, Some a3, Some a4, Some a5, Some c, Some m =>
        let differs x y := negb (ptr_to_int x =? ptr_to_int y) in
        differs c a1 && differs c a2 && differs c a3 && differs c a4 && differs c a5 && differs c m &&
        differs m a1 && differs m a2 && differs m a3 && differs m a4 && differs m a5
    | _, _, _, _, _, _, _ => false
    end%bool.

Lemma setup_check_ok :
    run_check 10000 (interp_mcfg (build_global_environment (converted R_Unit [] EXP_Undef)) init_state) setup_check = true.
Proof. vm_compute. reflexivity. Qed.

Definition dv_ptr (a : ptr) : dvalue := DVALUE_Base (DVALUE_Pointer a).

Lemma setup_spec : forall r c e, exists mem fs heap p fr stk g a_panic a_bool a_i64 a_u64 a_f64 a_check a_main,
    interp_mcfg (build_global_environment (converted r c e)) init_state
      ≈ Ret ((mkState (mkMemoryStack mem fs heap) p, ((fr, stk), g)), tt) /\
    Maps.lookup (Name "panic") g = Some (dv_ptr a_panic) /\
    Maps.lookup (Name "tlm_bool") g = Some (dv_ptr a_bool) /\
    Maps.lookup (Name "tlm_i64") g = Some (dv_ptr a_i64) /\
    Maps.lookup (Name "tlm_u64") g = Some (dv_ptr a_u64) /\
    Maps.lookup (Name "tlm_f64") g = Some (dv_ptr a_f64) /\
    Maps.lookup (Name "check") g = Some (dv_ptr a_check) /\
    Maps.lookup (Name "main") g = Some (dv_ptr a_main) /\
    ptr_to_int a_check <> ptr_to_int a_main /\
    Forall (fun a => ptr_to_int a_check <> ptr_to_int a /\ ptr_to_int a_main <> ptr_to_int a) [a_panic; a_bool; a_i64; a_u64; a_f64].
Proof.
    intros. rewrite converted_environment.
    destruct (run_check_sound _ _ _ setup_check_ok) as [[[m [[fr stk] g]] []] [Hrun Hchk]].
    destruct m as [[mem fs heap] p].
    unfold setup_check in Hchk. cbn [fst snd] in Hchk.
    repeat match type of Hchk with context [match ptr_of_dv ?x with _ => _ end] =>
      let H := fresh "H" in destruct (ptr_of_dv x) eqn:H; [apply ptr_of_dv_inv in H | discriminate]
    end.
    repeat (apply andb_true_iff in Hchk; destruct Hchk as [Hchk ?]).
    repeat match goal with H : negb _ = true |- _ => apply negb_true_iff, Z.eqb_neq in H end.
    do 14 eexists. split; [exact Hrun |].
    repeat (split; [eassumption |]).
    repeat constructor; assumption.
Qed.

(** * Continuing after the emitted code *)

Lemma rutt_eutt_r : forall E1 E2 REv RAns R1 R2 (R : R1 -> R2 -> Prop) (t : itree E1 R1) (u u' : itree E2 R2),
    u ≈ u' -> rutt REv RAns R t u' -> rutt REv RAns R t u.
Proof. intros * H Hr. rewrite H. exact Hr. Qed.

(* If the rest of the interpreter's tree doesn't have events, then it only changes the result *)
Lemma rutt_runX_bind : forall E1 REv RAns R1 A B fundefs (t : itree E1 R1) (u : CFGtop A) (f : A -> CFGtop B) s
      (R : R1 -> Res (exc + A) -> Prop) (R' : R1 -> Res (exc + B) -> Prop),
    rutt REv RAns R t (runX fundefs u s) ->
    (forall x r, R x r -> exists s' a r', r = (s', inr a) /\ runX fundefs (f a) s' ≈ Ret r' /\ R' x r') ->
    rutt REv RAns R' t (runX fundefs (ITree.bind u f) s).
Proof.
    intros * H HR. rewrite <- (Eqit.bind_ret_r t), runX_bind.
    eapply rutt_bind; [exact H |]. intros x r Hx. destruct (HR x r Hx) as (s' & a & r' & -> & E & Hr').
    cbn [fst snd]. rewrite E. apply rutt_Ret. exact Hr'.
Qed.

Lemma rutt_runF_bind : forall E1 REv RAns R1 A B fundefs (t : itree E1 R1) (u : CFGtop A) (f : A -> CFGtop B) s
      (R : R1 -> Res A -> Prop) (R' : R1 -> Res B -> Prop),
    rutt REv RAns R t (runF fundefs u s) ->
    (forall x r, R x r -> exists r', runF fundefs (f (snd r)) (fst r) ≈ Ret r' /\ R' x r') ->
    rutt REv RAns R' t (runF fundefs (ITree.bind u f) s).
Proof.
    intros * H HR. rewrite <- (Eqit.bind_ret_r t), runF_bind.
    eapply rutt_bind; [exact H |]. intros x r Hx. destruct (HR x r Hx) as (r' & E & Hr').
    rewrite E. apply rutt_Ret. exact Hr'.
Qed.

Section Main.
    Variable ctx : tlm_ctx.
    Variable prog : LLVMProgram.
    Variable fundefs : IntMap function_denotation.
    Variables (mem : memory) (fs : Framestack) (heap : Heap) (fr : stack_frame) (stk : stack) (globals : global_env).
    Variable check_addr : dvalue.
    Hypothesis check_global : Maps.lookup (Name "check") globals = Some check_addr.
    Hypothesis check_defined : lookup_defn check_addr fundefs = Some (denote_function D_check).
    Variable panic_addr : dvalue.
    Hypothesis panic_host : is_host_func prog fundefs globals "panic" panic_addr.
    Hypothesis tlm_host : forall ty name r, tlm_func ty = Some (name, r) -> exists f, is_host_func prog fundefs globals name f.

    Notation rutt_to := (rutt (event_rel ctx prog) (answer_rel ctx)).

    (* The state while @main runs *)
    Notation S1 := (St mem (Snoc fs []) heap (fr :: stk) globals).

    Lemma main_block : forall t r e c n n' varg p from,
        emit_term ctx t n = inr ((r, e), c, n') ->
        rutt_to (fun v res => exists p' env d, res = (S1 p' env, inr (inr d)) /\ value_rel r v d)
            (denote_term t)
            (runX fundefs (denote_block (main_entry r (cv_code c) (cv_exp e)) from (Some varg)) (S1 p Maps.empty)).
    Proof.
        intros * E. unfold denote_block, main_entry, D_block. cbn [blk_phis blk_code blk_term].
        eapply rutt_eutt_r; [eapply runX_bind_ok; apply runX_phis_nil |].
        eapply rutt_runX_bind.
        - eapply emits_term; eassumption.
        - intros v res (_ & p' & env' & -> & _ & d & Hd & He). cbn [fst snd] in *.
          exists (S1 p' env'), tt, (S1 p' env', inr (inr d)).
          split; [reflexivity |]. split; [| exists p', env', d; split; [reflexivity | exact Hd]].
          destruct r; cbn [main_term dtyp_of_rep] in *.
          1: { inversion Hd; subst. cbn. apply runX_ret. }
          all: cbn; eapply runX_bind_step; [apply (He ltac:(discriminate)), agree_refl | apply runX_ret].
    Qed.

    Lemma main_function : forall t r e c n n' p,
        emit_term ctx t n = inr ((r, e), c, n') ->
        rutt_to (fun v res => exists s d, res = (s, inr d) /\ value_rel r v d)
            (denote_term t)
            (runF fundefs (denote_function (D_main r (cv_code c) (cv_exp e)) [])
                (mkState (mkMemoryStack mem fs heap) p, ((fr, stk), globals))).
    Proof.
        intros * E.
        destruct (alloca_empty_eq mem (Snoc fs []) heap p) as [varg Halloca].
        unfold denote_function, push_call_frame, pop_call_frame.
        Opaque denote_cfg_map ocfg_map run_exc VellvmRun.runF VellvmRun.runX.
        cbn.
        Transparent denote_cfg_map ocfg_map run_exc VellvmRun.runF VellvmRun.runX.
        rewrite runF_bind.
        match goal with |- rutt _ _ _ _ (ITree.bind ?t _) =>
          assert (Hpush : t ≈ Ret (S1 (next_provenance p) Maps.empty, varg))
        end.
        { eapply runF_bind_step; [apply runF_ret |]. cbn.
          eapply runF_bind_step; [apply runF_ret |]. cbn.
          eapply runF_bind_step; [eapply runF_mem_eq; apply mem_push_eq |].
          eapply runF_bind_step; [apply runF_stack_push |].
          eapply runF_bind_step; [eapply runF_mem_eq; exact Halloca |].
          eapply runF_bind_step; [eapply runF_mem_eq; apply store_empty_eq |].
          apply runF_ret. }
        rewrite Hpush, Eqit.bind_ret_l. cbn [fst snd].
        eapply rutt_runF_bind with (R := fun v res => exists p' env d, res = (S1 p' env, inr d) /\ value_rel r v d).
        - (* the body *)
          match goal with |- rutt _ _ _ _ (VellvmRun.runF _ (run_exc ?t) ?s) =>
            change (VellvmRun.runF fundefs (run_exc t) s) with (VellvmRun.runX fundefs t s)
          end.
          unfold denote_cfg_map.
          eapply rutt_runX_bind.
          + pose proof (denote_ocfg_unfold_find (Some varg) [main_entry r (cv_code c) (cv_exp e)] (Name "entry") (Name "entry")
                          (main_entry r (cv_code c) (cv_exp e)) eq_refl) as U.
            eapply rutt_eutt_r; [eapply runX_eutt; [exact U | reflexivity] |]. clear U.
            eapply rutt_runX_bind; [eapply main_block; exact E |].
            intros v res (p' & env & d & -> & Hd). do 3 eexists. split; [reflexivity |]. split; [apply runX_ret |].
            instantiate (1 := fun v res => exists p' env d, res = (S1 p' env, inr (inr d)) /\ value_rel r v d).
            exists p', env, d. split; [reflexivity | exact Hd].
          + intros v res (p' & env & d & -> & Hd). do 3 eexists. split; [reflexivity |]. split; [apply runX_ret |].
            exists p', env, d. split; [reflexivity | exact Hd].
        - (* pop the frame *)
          intros v res (p' & env & d & -> & Hd). cbn [fst snd]. eexists. split.
          + eapply runF_bind_step.
            { eapply runF_bind_step; [apply runF_stack_pop |]. eapply runF_mem_eq. apply mem_pop_eq. }
            apply runF_ret.
          + do 2 eexists. split; [reflexivity | exact Hd].
    Qed.
End Main.
