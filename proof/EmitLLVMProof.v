(** Proof of the statement at the end of [RelateFpyToLLVM]: the program which
    [emit_program] makes from a term does what the term does. *)

From Stdlib Require Import ZArith String List Lia Bool.
From ExtLib Require Import Structures.Maps Structures.Monads.
From ITree Require Import ITree ITreeFacts Basics.HeterogeneousRelations Eq.Rutt Eq.RuttFacts.
From Vellvm Require Import Floats Integers Syntax Utils Params Semantics Interfaces.Memory ParamsV IPtrInfinite.
From Vellvm Require Import Implementations.Memory Semantics.Libraries.
From FpyCert Require Import VellvmRun Syntax State Denote EmitLLVM RelateFpyToLLVM EmitLogic EmitTop.

Import ListNotations ITreeNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

#[local] Existing Instance VellvmRun.Pa.

(** Only the functions which the module defines are in the interpreter's function map. *)
Section Defs.
    Variables (c m : ptr) (fc fm : function_denotation).
    Hypothesis Hcm : ptr_to_int c <> ptr_to_int m.

    Notation defs := (IP.of_list [(ptr_to_int c, fc); (ptr_to_int m, fm)]).

    Ltac find := intros; unfold dv_ptr, lookup_defn, lookup, IP.of_list; cbn [fold_right]; unfold IP.uncurry; cbn [fst snd].

    Lemma find_check : lookup_defn (dv_ptr c) defs = Some fc.
    Proof. find. rewrite IP.F.add_eq_o; reflexivity. Qed.

    Lemma find_main : lookup_defn (dv_ptr m) defs = Some fm.
    Proof. find. rewrite IP.F.add_neq_o by exact Hcm. rewrite IP.F.add_eq_o; reflexivity. Qed.

    Lemma find_other : forall a, ptr_to_int c <> ptr_to_int a /\ ptr_to_int m <> ptr_to_int a ->
        lookup_defn (dv_ptr a) defs = None.
    Proof. intros a [H1 H2]. find. rewrite IP.F.add_neq_o by exact H1. rewrite IP.F.add_neq_o by exact H2. reflexivity. Qed.
End Defs.

Theorem emit_program_is_correct : emit_program_correct.
Proof.
    intros ctx t prog Hprog. unfold emit_program in Hprog.
    destruct (emit_term ctx t 0) as [| [[[r e] c] n']] eqn:E; [discriminate |].
    injection Hprog as Hprog.
    destruct (setup_spec r c e)
      as (mem & fs & heap & p & fr & stk & g & a_panic & a_bool & a_i64 & a_u64 & a_f64 & a_check & a_main
          & Hsetup & Hpanic & Hbool & Hi64 & Hu64 & Hf64 & Hcheck & Hmain & Hcm & Hothers).
    set (defs := IP.of_list [(ptr_to_int a_check, denote_function D_check);
                             (ptr_to_int a_main, denote_function (D_main r (cv_code c) (cv_exp e)))]).
    assert (Hhost : forall name a, Maps.lookup (Name name) g = Some (dv_ptr a) ->
                      ptr_to_int a_check <> ptr_to_int a /\ ptr_to_int a_main <> ptr_to_int a ->
                      is_host_func prog defs g name (dv_ptr a)).
    { intros name a Hg Ha. split; [exact Hg |]. split; [apply find_other; assumption |].
      subst prog. do 3 eexists. split; [exact Hsetup | exact Hg]. }
    inversion Hothers as [| ? ? H1 Ho1]; subst. inversion Ho1 as [| ? ? H2 Ho2]; subst.
    inversion Ho2 as [| ? ? H3 Ho3]; subst. inversion Ho3 as [| ? ? H4 Ho4]; subst.
    inversion Ho4 as [| ? ? H5 _]; subst.
    clear Hothers Ho1 Ho2 Ho3 Ho4.
    set (prog := {| ret_rep := r; module := make_module r c e |}) in *.
    assert (Htlm : forall ty name r', tlm_func ty = Some (name, r') -> exists f, is_host_func prog defs g name f).
    { intros ty name r' H. destruct ty; try discriminate; injection H as <- _; eexists; apply Hhost; eassumption. }
    unfold tree_rel, denote_llvm, interpreter_gen.
    change (ret_rep prog) with r. change (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (module prog)))) with (converted r c e).
    unfold denote_vellvm.
    eapply rutt_eutt_r.
    { eapply runM_bind_step; [apply runM_ret |].
      eapply runM_bind_step; [exact Hsetup |].
      rewrite converted_definitions, converted_libraries. cbn [map_monad].
      eapply runM_bind_step.
      { eapply runM_bind_step; [apply runM_address; exact Hcheck |].
        eapply runM_bind_step.
        { eapply runM_bind_step; [apply runM_address; exact Hmain |].
          eapply runM_bind_step; [apply runM_ret |]. apply runM_ret. }
        apply runM_ret. }
      eapply runM_bind_step; [apply runM_ret |].
      eapply runM_bind_step; [apply runM_gread; exact Hmain |].
      apply runM_bind. }
    rewrite <- (Eqit.bind_ret_r (denote_term t)).
    eapply rutt_bind with (RR := fun v (res : Res (exc + dvalue)) => exists s d, res = (s, inr d) /\ value_rel r v d).
    - rewrite runM_denote_mcfg. cbn [app mcfg_ctx].
      match goal with |- context [@lookup_defn ?P ?fv ?fd] =>
        assert (Hfind : @lookup_defn P fv fd = Some (denote_function (D_main r (cv_code c) (cv_exp e))))
          by (apply find_main; exact Hcm);
        rewrite Hfind
      end.
      eapply main_function;
        [exact Hcheck | apply find_check | apply Hhost; [exact Hpanic | exact H1] | exact Htlm | exact E].
    - intros v res (s & d & -> & Hd). cbn [fst snd].
      eapply rutt_eutt_r; [apply runM_ret |]. apply rutt_Ret. exact Hd.
Qed.

Print Assumptions emit_program_is_correct.
