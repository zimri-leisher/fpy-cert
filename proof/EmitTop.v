(** The programs which [EmitLLVM] makes, as Vellvm's interpreter sees them, and
    what happens before and after @fpy_main's body runs. *)

From Stdlib Require Import ZArith String List Lia Bool.
From ExtLib Require Import Structures.Maps Structures.Monads.
From ITree Require Import ITree ITreeFacts Basics.HeterogeneousRelations Eq.Rutt Eq.RuttFacts.
From Vellvm Require Import Floats Integers Syntax Utils Params Semantics Semantics.VellvmFloats Interfaces.Memory ParamsV IPtrInfinite.
From Vellvm Require Import Implementations.Memory Semantics.Libraries.
From FpyCert Require Import VellvmRun VellvmMem Syntax State Denote HostInterface EmitLLVM RelateFpyToLLVM EmitEval EmitLogic EmitTerm.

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

(* A buffer which @tlm writes to *)
Definition D_alloca (name : string) (size : Z) : instr_id * instr dtyp * list (metadata dtyp) :=
    (IId (Name name), INSTR_Alloca (DTYPE_I 8 : dtyp) [ANN_num_elements (DTYPE_I 64 : dtyp, EXP_Integer (Z.to_num_int size))], []).

Definition main_entry (value_size : Z) (r : Rep) (c : code dtyp) (e : exp dtyp) : LLVMAst.block dtyp :=
    D_block "entry" (D_alloca "tlm_time" time_size :: D_alloca "tlm_value" value_size :: c) (main_term r e).

Definition D_main (value_size : Z) (r : Rep) (c : code dtyp) (e : exp dtyp) : definition dtyp (cfg dtyp) :=
    D_func "fpy_main" [] [] [main_entry value_size r c e].

(* @main, which the host calls *)
Definition D_entry (r : Rep) : definition dtyp (cfg dtyp) :=
    D_func "main" [] [] [D_block "entry" [(IVoid 0, D_call (dtyp_of_rep r) "fpy_main" [], [])] TERM_Ret_void].

Definition converted (value_size : Z) (r : Rep) (c : code typ) (e : exp typ) : mcfg dtyp :=
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (make_module value_size r c e))).

Opaque typ_to_dtyp Z.to_num_int.

Lemma converted_definitions : forall size r c e,
    m_definitions (converted size r c e) = [D_check; D_main size r (cv_code c) (cv_exp e); D_entry r].
Proof.
    intros. unfold converted, cv_code, cv_exp, D_main, D_entry, D_alloca, main_entry, main_term, D_check, check_entry, check_pass, check_fail, D_func, D_block, D_call.
    (* the type of a struct or of an array is converted by [typ_to_dtyp_rep] *)
    destruct r; cbv -[typ_to_dtyp Z.to_num_int typ_of_rep dtyp_of_rep];
      rewrite ?typ_to_dtyp_fn, ?typ_to_dtyp_rep; cbv -[typ_to_dtyp Z.to_num_int];
      rewrite ?typ_to_dtyp_void, ?typ_to_dtyp_I, ?typ_to_dtyp_double; reflexivity.
Qed.

Transparent typ_to_dtyp Z.to_num_int.

Lemma converted_libraries : forall P size r c e, @library_functions P (m_declarations (converted size r c e)) = [].
Proof. intros. reflexivity. Qed.

(* Vellvm's setup only looks at the names of the functions *)
Lemma converted_environment : forall size r c e,
    build_global_environment (converted size r c e) = build_global_environment (converted 0 R_Unit [] EXP_Undef).
Proof. intros. reflexivity. Qed.

(** * Setup *)

(* Vellvm gives every function an address, and they are all different. *)
Fixpoint distinct (l : list Z) : bool :=
    match l with
    | [] => true
    | x :: l' => negb (existsb (Z.eqb x) l') && distinct l'
    end.

Lemma distinct_NoDup : forall l, distinct l = true -> NoDup l.
Proof.
    induction l as [| x l IH]; intros H; constructor; cbn in H; apply andb_true_iff in H as [Hx Hl].
    - intros Hin. apply negb_true_iff in Hx.
      assert (Ht : existsb (Z.eqb x) l = true) by (apply existsb_exists; exists x; split; [exact Hin | apply Z.eqb_refl]).
      congruence.
    - apply IH, Hl.
Qed.

Definition setup_check (r : FusedS * unit) : bool :=
    let g := snd (snd (fst r)) in
    match ptr_of_dv (Maps.lookup (Name "check") g),
          ptr_of_dv (Maps.lookup (Name "fpy_main") g),
          ptr_of_dv (Maps.lookup (Name "main") g),
          ptr_of_dv (Maps.lookup (Name "panic") g),
          ptr_of_dv (Maps.lookup (Name "tlm") g) with
    | Some c, Some f, Some m, Some a1, Some a2 => distinct (map ptr_to_int [c; f; m; a1; a2])
    | _, _, _, _, _ => false
    end.

Lemma setup_check_ok :
    run_check 10000 (interp_mcfg (build_global_environment (converted 0 R_Unit [] EXP_Undef)) init_state) setup_check = true.
Proof. vm_compute. reflexivity. Qed.

Definition dv_ptr (a : ptr) : dvalue := DVALUE_Base (DVALUE_Pointer a).

Lemma setup_spec : forall size r c e, exists mem fs heap p fr stk g a_check a_fpy_main a_main a_panic a_tlm,
    interp_mcfg (build_global_environment (converted size r c e)) init_state
      ≈ Ret ((mkState (mkMemoryStack mem fs heap) p, ((fr, stk), g)), tt) /\
    Maps.lookup (Name "check") g = Some (dv_ptr a_check) /\
    Maps.lookup (Name "fpy_main") g = Some (dv_ptr a_fpy_main) /\
    Maps.lookup (Name "main") g = Some (dv_ptr a_main) /\
    Maps.lookup (Name "panic") g = Some (dv_ptr a_panic) /\
    Maps.lookup (Name "tlm") g = Some (dv_ptr a_tlm) /\
    NoDup (map ptr_to_int [a_check; a_fpy_main; a_main; a_panic; a_tlm]).
Proof.
    intros. rewrite converted_environment.
    destruct (run_check_sound _ _ _ setup_check_ok) as [[[m [[fr stk] g]] []] [Hrun Hchk]].
    destruct m as [[mem fs heap] p].
    unfold setup_check in Hchk. cbn [fst snd] in Hchk.
    repeat match type of Hchk with context [match ptr_of_dv ?x with _ => _ end] =>
      let H := fresh "H" in destruct (ptr_of_dv x) eqn:H; [apply ptr_of_dv_inv in H | discriminate]
    end.
    apply distinct_NoDup in Hchk.
    do 12 eexists. split; [exact Hrun |].
    repeat (split; [eassumption |]).
    exact Hchk.
Qed.

(** * The functions of the module and of the host *)

Lemma runM_library_address : forall fid den p m ls g,
    Maps.lookup fid g = Some (DVALUE_Base (DVALUE_Pointer p)) ->
    interp_mcfg (address_one_library_function (fid, den)) (m, (ls, g)) ≈ Ret ((m, (ls, g)), (ptr_to_int p, den)).
Proof.
    intros. unfold address_one_library_function. eapply runM_bind_step; [apply runM_gread; exact H |]. apply runM_ret.
Qed.

Lemma runM_map_monad : forall A B (f : A -> MCFGtop B) (l : list A) (l' : list B) s,
    Forall2 (fun a b => interp_mcfg (f a) s ≈ Ret (s, b)) l l' ->
    interp_mcfg (map_monad f l) s ≈ Ret (s, l').
Proof.
    intros * H. induction H as [| a b l l' Hab _ IH]; cbn [map_monad]; [apply runM_ret |].
    eapply runM_bind_step; [exact Hab |]. eapply runM_bind_step; [exact IH |]. apply runM_ret.
Qed.

(* Every address in the interpreter's function map is found, because they are all different *)
Lemma lookup_defn_cons : forall (k : Z) (v : function_denotation) l a,
    lookup_defn (dv_ptr a) (IP.of_list ((k, v) :: l))
    = if Z.eq_dec k (ptr_to_int a) then Some v else lookup_defn (dv_ptr a) (IP.of_list l).
Proof.
    intros. unfold dv_ptr, lookup_defn, lookup, IP.of_list. cbn [fold_right]. unfold IP.uncurry at 1. cbn [fst snd].
    destruct (Z.eq_dec k (ptr_to_int a)) as [E | E].
    - rewrite IP.F.add_eq_o; [reflexivity | exact E].
    - rewrite IP.F.add_neq_o; [reflexivity | exact E].
Qed.

Lemma lookup_defn_in : forall (l : list (Z * function_denotation)) a f,
    NoDup (map fst l) -> In (ptr_to_int a, f) l -> lookup_defn (dv_ptr a) (IP.of_list l) = Some f.
Proof.
    induction l as [| [k v] l IH]; intros a f Hnd Hin; [contradiction |].
    cbn [map fst] in Hnd. inversion Hnd as [| ? ? Hk Hnd']; subst.
    rewrite lookup_defn_cons. destruct Hin as [E | Hin].
    - injection E as -> ->. destruct (Z.eq_dec _ _); [reflexivity | contradiction].
    - destruct (Z.eq_dec k (ptr_to_int a)) as [-> |]; [| apply IH; assumption].
      contradiction Hk. change (ptr_to_int a) with (fst (ptr_to_int a, f)). apply in_map, Hin.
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

(** * The buffers *)

(* The largest value which a term reads has at most 8 bytes *)
Lemma max_tlm_size_bound : forall ctx t, 0 <= max_tlm_size ctx t <= 8.
Proof.
    intros ctx.
    induction t as [| b | f | b | b | op t1 IHt1 t2 IHt2 | z | ty t IHt | ms IHms | es IHes | t IHt x | t IHt idx IHidx]
      using SyntacticTypingFacts.Term_ind'; cbn [max_tlm_size]; try lia.
    - destruct (ctx z) as [ty |]; [| lia]. destruct (serialized_size ty) as [size |] eqn:E; [exact (@serialized_size_bound ty size E) | lia].
    - induction IHms as [| m ms Hm _ IH]; cbn [fold_right]; lia.
    - induction IHes as [| e es He _ IH]; cbn [fold_right]; lia.
Qed.

(* After the two allocations at the start of @fpy_main, the memory has both buffers *)
Lemma prologue_bufs : forall (mem : memory) (q1 q2 : N) (size : Z), 0 <= size ->
    let a1 := next_key_with_alignment mem 8 in
    let mem1 := alloc_mem (Z.to_N time_size) a1 q1 mem in
    let a2 := next_key_with_alignment mem1 8 in
    bufs a1 q1 a2 q2 size (alloc_mem (Z.to_N size) a2 q2 mem1).
Proof.
    intros * Hsize a1 mem1 a2. pose proof (next_key_nonneg mem) as Ha1. fold a1 in Ha1. split.
    - (* the second allocation is after every byte of the first *)
      intros i Hi. unfold time_size in Hi.
      assert (Hf : IM.find (a1 + i) mem1 = Some (poison_memory_byte, Some q1))
        by (apply (@find_alloc_mem (Z.to_N time_size) a1 q1 mem i); unfold time_size; lia).
      eexists. rewrite find_alloc_mem_other; [exact Hf |]. left.
      apply (@fresh_key mem1 (a1 + i) _ ltac:(lia) Hf).
    - intros i Hi. eexists. apply find_alloc_mem. rewrite Z2N.id; lia.
Qed.

Section Main.
    Variable ctx : tlm_ctx.
    Variable fundefs : IntMap function_denotation.
    Variables (mem : memory) (fs : Framestack) (heap : Heap) (fr : stack_frame) (stk : stack) (globals : global_env).
    Variable check_addr : dvalue.
    Hypothesis check_global : Maps.lookup (Name "check") globals = Some check_addr.
    Hypothesis check_defined : lookup_defn check_addr fundefs = Some (denote_function D_check).
    Variables (panic_addr tlm_addr : dvalue).
    Hypothesis panic_host : is_host_func fundefs globals "panic" host_panic panic_addr.
    Hypothesis tlm_host : is_host_func fundefs globals "tlm" host_tlm tlm_addr.

    Notation rutt_to := (rutt (event_rel ctx) (answer_rel ctx)).

    (* The state while @fpy_main runs: m is the memory and f is what @fpy_main has allocated *)
    Notation S1 m f p env := (ST (mkState (mkMemoryStack m (Snoc fs f) heap) p) env None (Some "") (fr :: stk) globals).

    Lemma main_block : forall t r e c n' varg p from,
        emit_term ctx t 0 = inr ((r, e), c, n') ->
        rutt_to (fun v res => exists m' f' p' env d, res = (S1 m' f' p' env, inr (inr d)) /\ value_rel r v d)
            (denote_term t)
            (runX fundefs (denote_block (main_entry (max_tlm_size ctx t) r (cv_code c) (cv_exp e)) from (Some varg))
                (S1 mem [] p Maps.empty)).
    Proof.
        intros * E. pose proof (max_tlm_size_bound ctx t) as Hsize.
        unfold denote_block, main_entry, D_block. cbn [blk_phis blk_code blk_term].
        eapply rutt_eutt_r; [eapply runX_bind_ok; apply runX_phis_nil |].
        (* the two buffers *)
        assert (Hlit : forall L s, runX fundefs (denote_exp' (Some (DTYPE_I 64 : dtyp)) (EXP_Integer (Z.to_num_int L))) s ≈ Ret (s, inr (dvZ L)))
          by (intros L s; exact (@ev_int fundefs 64%positive L s)).
        pose (a1 := next_key_with_alignment mem 8).
        pose (mem1 := alloc_mem (Z.to_N time_size) a1 (N.succ p) mem).
        pose (env1 := Maps.add (Name "tlm_time") (time_ptr a1 (N.succ p)) Maps.empty : rmap dvalue).
        assert (Htime : exists f1,
                  runX fundefs (denote_instr (D_alloca "tlm_time" time_size) (Some varg)) (S1 mem [] p Maps.empty)
                    ≈ Ret (S1 mem1 f1 (N.succ p) env1, inr tt))
          by exact (@runX_instr_alloca8 fundefs (Name "tlm_time") (EXP_Integer (Z.to_num_int time_size)) [] (Some varg) time_size
                      mem fs [] heap p Maps.empty None (Some "") (fr :: stk) globals (Hlit _ _)
                      ltac:(unfold time_size, two64; lia)).
        destruct Htime as [f1 Htime].
        pose (a2 := next_key_with_alignment mem1 8).
        pose (mem2 := alloc_mem (Z.to_N (max_tlm_size ctx t)) a2 (N.succ (N.succ p)) mem1).
        pose (env2 := Maps.add (Name "tlm_value") (value_ptr a2 (N.succ (N.succ p))) env1 : rmap dvalue).
        assert (Hvalue : exists f2,
                  runX fundefs (denote_instr (D_alloca "tlm_value" (max_tlm_size ctx t)) (Some varg)) (S1 mem1 f1 (N.succ p) env1)
                    ≈ Ret (S1 mem2 f2 (N.succ (N.succ p)) env2, inr tt))
          by exact (@runX_instr_alloca8 fundefs (Name "tlm_value") (EXP_Integer (Z.to_num_int (max_tlm_size ctx t))) [] (Some varg)
                      (max_tlm_size ctx t) mem1 fs f1 heap (N.succ p) env1 None (Some "") (fr :: stk) globals (Hlit _ _)
                      ltac:(unfold two64; lia)).
        destruct Hvalue as [f2 Hvalue].
        eapply rutt_runX_bind.
        - eapply rutt_eutt_r.
          { rewrite (@denote_code_cons fundefs), Htime, Eqit.bind_ret_l. cbn [fst snd].
            rewrite (@denote_code_cons fundefs), Hvalue, Eqit.bind_ret_l. cbn [fst snd]. reflexivity. }
          apply (@emits_term ctx fundefs (Snoc fs f2) heap (fr :: stk) globals (Some varg) check_addr check_global check_defined
                   panic_addr tlm_addr panic_host tlm_host a1 (N.succ p) a2 (N.succ (N.succ p)) (max_tlm_size ctx t) t
                   (Z.le_refl _) 0 env2 (r, e) c n' mem2 (N.succ (N.succ p)) E).
          + apply prologue_bufs. lia.
          + split.
            * unfold env2, env1. etransitivity; [apply find_add_neq; discriminate | apply find_add_eq].
            * apply find_add_eq.
        - intros v res (_ & m' & p' & env' & -> & _ & _ & d & Hd & He). cbn [fst snd] in *.
          exists (S1 m' f2 p' env'), tt, (S1 m' f2 p' env', inr (inr d)).
          split; [reflexivity |]. split; [| exists m', f2, p', env', d; split; [reflexivity | exact Hd]].
          destruct r; cbn [main_term dtyp_of_rep] in *.
          1: { inversion Hd; subst. cbn. apply runX_ret. }
          all: cbn; eapply runX_bind_step; [apply (He ltac:(discriminate)), agree_refl | apply runX_ret].
    Qed.

    Lemma main_function : forall t r e c n' p,
        emit_term ctx t 0 = inr ((r, e), c, n') ->
        rutt_to (fun v res => exists s d, res = (s, inr d) /\ value_rel r v d)
            (denote_term t)
            (runF fundefs (denote_function (D_main (max_tlm_size ctx t) r (cv_code c) (cv_exp e)) [])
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
          assert (Hpush : t ≈ Ret (S1 mem [] (next_provenance p) Maps.empty, varg))
        end.
        { eapply runF_bind_step; [apply runF_ret |]. cbn.
          eapply runF_bind_step; [apply runF_ret |]. cbn.
          eapply runF_bind_step; [eapply runF_mem_eq; apply mem_push_eq |].
          eapply runF_bind_step; [apply runF_stack_push |].
          eapply runF_bind_step; [eapply runF_mem_eq; exact Halloca |].
          eapply runF_bind_step; [eapply runF_mem_eq; apply store_empty_eq |].
          apply runF_ret. }
        rewrite Hpush, Eqit.bind_ret_l. cbn [fst snd].
        eapply rutt_runF_bind with (R := fun v res => exists m' f' p' env d, res = (S1 m' f' p' env, inr d) /\ value_rel r v d).
        - (* the body *)
          match goal with |- rutt _ _ _ _ (VellvmRun.runF _ (run_exc ?t) ?s) =>
            change (VellvmRun.runF fundefs (run_exc t) s) with (VellvmRun.runX fundefs t s)
          end.
          unfold denote_cfg_map.
          eapply rutt_runX_bind.
          + pose proof (denote_ocfg_unfold_find (Some varg) [main_entry (max_tlm_size ctx t) r (cv_code c) (cv_exp e)]
                          (Name "entry") (Name "entry")
                          (main_entry (max_tlm_size ctx t) r (cv_code c) (cv_exp e)) eq_refl) as U.
            eapply rutt_eutt_r; [eapply runX_eutt; [exact U | reflexivity] |]. clear U.
            eapply rutt_runX_bind; [eapply main_block; exact E |].
            intros v res (m' & f' & p' & env & d & -> & Hd). do 3 eexists. split; [reflexivity |]. split; [apply runX_ret |].
            instantiate (1 := fun v res => exists m' f' p' env d, res = (S1 m' f' p' env, inr (inr d)) /\ value_rel r v d).
            exists m', f', p', env, d. split; [reflexivity | exact Hd].
          + intros v res (m' & f' & p' & env & d & -> & Hd). do 3 eexists. split; [reflexivity |]. split; [apply runX_ret |].
            exists m', f', p', env, d. split; [reflexivity | exact Hd].
        - (* pop the frame, which frees the buffers *)
          intros v res (m' & f' & p' & env & d & -> & Hd). cbn [fst snd]. eexists. split.
          + eapply runF_bind_step.
            { eapply runF_bind_step; [apply runF_stack_pop |]. eapply runF_mem_eq. apply mem_pop_frame. }
            apply runF_ret.
          + do 2 eexists. split; [reflexivity | exact Hd].
    Qed.
End Main.
