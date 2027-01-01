(** Proof of the statement at the end of [RelateFpyToLLVM]: the program which
    [emit_program] makes from a term does what the term does. *)

From Stdlib Require Import ZArith String List Lia Bool.
From ExtLib Require Import Structures.Maps Structures.Monads.
From ITree Require Import ITree ITreeFacts Basics.HeterogeneousRelations Eq.Rutt Eq.RuttFacts.
From Vellvm Require Import Floats Integers Syntax Utils Params Semantics Interfaces.Memory ParamsV IPtrInfinite.
From Vellvm Require Import Implementations.Memory Semantics.Libraries.
From FpyCert Require Import VellvmRun Syntax State Denote HostInterface EmitLLVM RelateFpyToLLVM EmitLogic EmitTop.

Import ListNotations ITreeNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

#[local] Existing Instance VellvmRun.Pa.

(** With no functions of the host, [denote_module] is Vellvm's [denote_vellvm]. *)
Lemma denote_module_vellvm : forall ret entry args m, denote_module [] ret entry args m = denote_vellvm ret entry args m.
Proof. reflexivity. Qed.

Theorem emit_program_is_correct : emit_program_correct.
Proof.
    intros ctx t prog Hprog. unfold emit_program in Hprog.
    destruct (emit_term ctx t 0) as [| [[[r e] c] n']] eqn:E; [discriminate |].
    injection Hprog as <-.
    destruct (setup_spec (max_tlm_size ctx t) r c e)
      as (mem & fs & heap & p & fr & stk & g & a_check & a_fpy_main & a_main & a_panic & a_tlm
          & Hsetup & Hcheck & Hfpy_main & Hmain & Hpanic & Htlm & Hdistinct).
    (* the interpreter's function map *)
    set (funcs := [(ptr_to_int a_check, denote_function D_check);
                   (ptr_to_int a_fpy_main, denote_function (D_main (max_tlm_size ctx t) r (cv_code c) (cv_exp e)));
                   (ptr_to_int a_main, denote_function (D_entry r));
                   (ptr_to_int a_panic, host_panic);
                   (ptr_to_int a_tlm, host_tlm)]).
    assert (Hfind : forall a f, In (ptr_to_int a, f) funcs -> lookup_defn (dv_ptr a) (IP.of_list funcs) = Some f)
      by (intros; apply lookup_defn_in; [exact Hdistinct | assumption]).
    unfold tree_rel, denote_llvm, denote_module. cbn [ret_rep module].
    change (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (make_module (max_tlm_size ctx t) r c e))))
      with (converted (max_tlm_size ctx t) r c e).
    eapply rutt_eutt_r.
    { eapply runM_bind_step; [exact Hsetup |].
      rewrite converted_definitions, converted_libraries. unfold host_funcs. cbn [app].
      eapply runM_bind_step.
      { apply runM_map_monad. repeat (constructor; [apply runM_address; eassumption |]). constructor. }
      eapply runM_bind_step.
      { apply runM_map_monad. repeat (constructor; [apply runM_library_address; eassumption |]). constructor. }
      eapply runM_bind_step; [apply runM_gread; exact Hfpy_main |].
      apply runM_bind. }
    rewrite <- (Eqit.bind_ret_r (denote_term t)).
    eapply rutt_bind with (RR := fun v (res : Res (exc + dvalue)) => exists s d, res = (s, inr d) /\ value_rel r v d).
    - rewrite runM_denote_mcfg. cbn [app mcfg_ctx].
      match goal with |- context [IP.of_list ?l] => change l with funcs end.
      rewrite (Hfind a_fpy_main (denote_function (D_main (max_tlm_size ctx t) r (cv_code c) (cv_exp e))))
        by (unfold funcs; cbn; tauto).
      eapply main_function;
        [ exact Hcheck
        | apply Hfind; unfold funcs; cbn; tauto
        | split; [exact Hpanic | apply Hfind; unfold funcs; cbn; tauto]
        | split; [exact Htlm | apply Hfind; unfold funcs; cbn; tauto]
        | exact E ].
    - intros v res (s & d & -> & Hd). cbn [fst snd].
      eapply rutt_eutt_r; [apply runM_ret |]. apply rutt_Ret. exact Hd.
Qed.

Print Assumptions emit_program_is_correct.
