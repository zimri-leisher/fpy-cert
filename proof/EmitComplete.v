(** [emit_program] accepts every well-typed term which is [supported]. This is only about
    whether the emitter fails: what the emitted program does is in [EmitLLVMProof]. *)

From Stdlib Require Import ZArith String List Bool Lia.
From ExtLib Require Import Structures.Monads.
From Vellvm Require Import Syntax.
From FpyCert Require Import Syntax State SyntacticTyping SyntacticTypingFacts EmitLLVM RelateFpyToLLVM.

Import ListNotations.

#[local] Existing Instance EmitLLVM.Monad_Emit.

(** * Emitters which don't fail *)

(* m gives a result from every first temporary, and the result satisfies P *)
Definition succeeds {A} (m : Emit A) (P : A -> Prop) : Prop :=
    forall n, exists a c n', m n = inr (a, c, n') /\ P a.

Lemma succeeds_ret : forall A (a : A) (P : A -> Prop), P a -> succeeds (ret a) P.
Proof. intros * H n. exists a, [], n. split; [reflexivity | exact H]. Qed.

Lemma succeeds_bind : forall A B (m : Emit A) (k : A -> Emit B) (P : A -> Prop) (Q : B -> Prop),
    succeeds m P -> (forall a, P a -> succeeds (k a) Q) -> succeeds (bind m k) Q.
Proof.
    intros * Hm Hk n. destruct (Hm n) as (a & c1 & n1 & E1 & Ha).
    destruct (Hk a Ha n1) as (b & c2 & n2 & E2 & Hb).
    exists b, (c1 ++ c2), n2. cbn. rewrite E1, E2. split; [reflexivity | exact Hb].
Qed.

Lemma succeeds_op : forall e, succeeds (emit_op e) (fun _ => True).
Proof. intros e n. do 3 eexists. split; [reflexivity | exact I]. Qed.

Lemma succeeds_check : forall ok code, succeeds (emit_check ok code) (fun _ => True).
Proof. intros ok code n. do 3 eexists. split; [reflexivity | exact I]. Qed.

(* One instruction, and then the rest *)
Ltac op := eapply succeeds_bind; [apply succeeds_op | intros ? _].

(* An emitter without a loop succeeds by computation *)
Ltac run := intros ?; do 3 eexists; split; reflexivity.

(** * Types *)

Lemma rep_of_ty_struct : forall fs,
    rep_of_ty (T_Struct fs) = R_Struct (map (fun f => (rep_of_ty (fst f), snd f)) fs).
Proof. reflexivity. Qed.

Lemma rep_of_ty_array : forall el len, rep_of_ty (T_Array (el, len)) = R_Array (rep_of_ty el) len.
Proof. reflexivity. Qed.

Lemma supported_struct : forall ctx ms,
    supported ctx (t_struct ms) = forallb (fun m => supported ctx (fst m) && negb (is_unit_typed ctx (fst m))) ms.
Proof. reflexivity. Qed.

Lemma supported_array : forall ctx es,
    supported ctx (t_array es) = forallb (fun e => supported ctx e && negb (is_unit_typed ctx e)) es.
Proof. reflexivity. Qed.

(* The types which a supported term can have: without T_Top and T_Bot, and without the
   type of an array which has no elements. *)
Fixpoint has_rep (ty : Ty) : bool :=
    match ty with
    | T_Top | T_Bot => false
    | T_Struct fs => forallb (fun f => has_rep (fst f)) fs
    | T_Array (el, len) => negb (Nat.eqb len 0) && has_rep el
    | _ => true
    end.

Lemma has_rep_struct : forall fs, has_rep (T_Struct fs) = forallb (fun f => has_rep (fst f)) fs.
Proof. reflexivity. Qed.

Lemma has_rep_array : forall el len, has_rep (T_Array (el, len)) = negb (Nat.eqb len 0) && has_rep el.
Proof. reflexivity. Qed.

(* Only the unit type is represented as a unit *)
Lemma is_unit_rep : forall ty, has_rep ty = true -> ty <> T_Unit -> is_unit (rep_of_ty ty) = false.
Proof. intros [| | | | | | | fs | [el len]] H Hne; try reflexivity; try discriminate. contradiction. Qed.

Lemma not_unit_typed : forall ctx t ty,
    syn_typed ctx t ty -> negb (is_unit_typed ctx t) = true -> ty <> T_Unit.
Proof.
    intros * Hty H ->. unfold is_unit_typed in H. rewrite (type_of_complete _ _ _ Hty) in H. discriminate.
Qed.

Lemma field_ty_has_rep : forall fs x ty,
    field_ty fs x = Some ty -> forallb (fun f => has_rep (fst f)) fs = true -> has_rep ty = true.
Proof.
    induction fs as [| [ty0 nm] fs IH]; intros x ty H Hall; [discriminate |].
    cbn [field_ty forallb fst] in *. apply andb_true_iff in Hall as [H0 Hall].
    destruct (String.eqb nm x); [injection H as <-; exact H0 | eapply IH; eassumption].
Qed.

Lemma members_have_rep : forall ctx (ms : list (Term * name)) (fs : list (Ty * name)),
    Forall (fun m => forall ty, syn_typed ctx (fst m) ty -> supported ctx (fst m) = true -> has_rep ty = true) ms ->
    Forall2 (syn_typed ctx) (map fst ms) (map fst fs) ->
    forallb (fun m => supported ctx (fst m) && negb (is_unit_typed ctx (fst m))) ms = true ->
    forallb (fun f => has_rep (fst f)) fs = true.
Proof.
    induction ms as [| m ms IH]; intros [| f fs] HIH Hty Hsup; cbn [map forallb] in *;
      inversion Hty; subst; [reflexivity |].
    inversion HIH; subst.
    apply andb_true_iff in Hsup as [Hm Hsup]. apply andb_true_iff in Hm as [Hm _].
    apply andb_true_iff. split; eauto.
Qed.

(* The type of a well-typed supported term *)
Lemma typed_has_rep : forall ctx t ty,
    syn_typed ctx t ty -> supported ctx t = true -> has_rep ty = true.
Proof.
    intros ctx t.
    induction t as
        [ | b | f | x | x | op t1 IH1 t2 IH2 | chan | cast_ty tm IHtm
        | ms IHms | es IHes | tm IHtm x | tm IHtm idx IHidx ] using Term_ind';
        intros ty Hty Hsup; inversion Hty; subst.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - match goal with H : bin_op_result_type _ ?T1 ?T2 = Some _ |- _ =>
        destruct T1, T2; cbn in H; try discriminate H; injection H as <-; reflexivity
      end.
    - cbn [supported] in Hsup. apply andb_true_iff in Hsup as [_ Hsup].
      match goal with H : ctx chan = Some _ |- _ => rewrite H in Hsup end.
      destruct ty; cbn in Hsup; try discriminate Hsup; reflexivity.
    - match goal with H : can_cast ?from ?to = true |- _ =>
        destruct from, to; cbn in H; try discriminate H; reflexivity
      end.
    - rewrite supported_struct in Hsup. rewrite has_rep_struct. eapply members_have_rep; eassumption.
    - rewrite supported_array in Hsup. rewrite has_rep_array.
      destruct es as [| e es]; [contradiction |].
      match goal with H : Forall _ (e :: es) |- _ => inversion H; subst end.
      inversion IHes; subst. cbn [forallb length] in *.
      apply andb_true_iff in Hsup as [He _]. apply andb_true_iff in He as [He _].
      cbn. eauto.
    - cbn [supported] in Hsup.
      match goal with H : syn_typed ctx tm (T_Struct _) |- _ => pose proof (IHtm _ H Hsup) as Hfs end.
      rewrite has_rep_struct in Hfs. eapply field_ty_has_rep; eassumption.
    - cbn [supported] in Hsup. apply andb_true_iff in Hsup as [Hsup _]. apply andb_true_iff in Hsup as [Hsup _].
      match goal with H : syn_typed ctx tm (T_Array _) |- _ => pose proof (IHtm _ H Hsup) as Harr end.
      rewrite has_rep_array in Harr. apply andb_true_iff in Harr as [_ Hel]. exact Hel.
Qed.

(** * The parts of the emitter *)

Lemma succeeds_cast : forall from to e, can_cast from to = true ->
    succeeds (emit_cast to (rep_of_ty from) e) (fun re => fst re = rep_of_ty to).
Proof. intros from to e H. destruct from, to; cbn in H; try discriminate H; run. Qed.

Lemma succeeds_inserts : forall t elems agg k, succeeds (emit_inserts t agg k elems) (fun _ => True).
Proof.
    intros t elems. induction elems as [| elem elems IH]; intros agg k; cbn [emit_inserts].
    - apply succeeds_ret. exact I.
    - op. apply IH.
Qed.

Lemma succeeds_struct : forall members : list (Rep * exp typ * name),
    no_dup_names (map snd members) = true ->
    existsb (fun m => is_unit (fst (fst m))) members = false ->
    succeeds (emit_struct members) (fun re => fst re = R_Struct (map (fun m => (fst (fst m), snd m)) members)).
Proof.
    intros members Hnames H. unfold emit_struct, emit_aggregate. rewrite Hnames, H. cbn [negb].
    destruct members as [| m members]; [apply succeeds_ret; reflexivity |].
    eapply succeeds_bind; [apply succeeds_inserts |]. intros v _. apply succeeds_ret. reflexivity.
Qed.

Lemma succeeds_array : forall r elems,
    elems <> [] -> is_unit r = false -> Forall (fun re : Rep * exp typ => fst re = r) elems ->
    succeeds (emit_array elems) (fun re => fst re = R_Array r (length elems)).
Proof.
    intros r elems Hne Hunit Hall. unfold emit_array, emit_aggregate.
    destruct elems as [| [r0 e0] elems0]; [contradiction |].
    assert (r0 = r) by (inversion Hall; assumption). subst r0. rewrite Hunit.
    match goal with |- context [forallb ?p ?l] => assert (Hsame : forallb p l = true) end.
    { apply forallb_forall. intros re Hin. rewrite Forall_forall in Hall. rewrite (Hall re Hin).
      destruct (Rep_eq_dec r r); [reflexivity | contradiction]. }
    rewrite Hsame.
    eapply succeeds_bind; [apply succeeds_inserts |]. intros v _. apply succeeds_ret. reflexivity.
Qed.

(* The emitter finds the member which the type checker finds *)
Lemma find_member_field : forall fs x ty k0, field_ty fs x = Some ty ->
    exists k, find_member (map (fun f => (rep_of_ty (fst f), snd f)) fs) x k0 = Some (k, rep_of_ty ty).
Proof.
    induction fs as [| [ty0 nm] fs IH]; intros x ty k0 H; [discriminate |].
    cbn [field_ty map find_member fst snd] in *.
    destruct (String.eqb nm x); [injection H as <-; eexists; reflexivity | apply IH, H].
Qed.

Lemma succeeds_struct_elim : forall ms e x k r, find_member ms x 0 = Some (k, r) ->
    succeeds (emit_struct_elim (R_Struct ms) e x) (fun re => fst re = r).
Proof.
    intros * H. cbn [emit_struct_elim]. rewrite H. op. apply succeeds_ret. reflexivity.
Qed.

Lemma succeeds_select_elem : forall arr_t elem_t arr idx n k,
    succeeds (emit_select_elem arr_t elem_t arr idx k n) (fun _ => True).
Proof.
    intros arr_t elem_t arr idx. induction n as [| n IH]; intros k; cbn [emit_select_elem].
    - op. apply succeeds_ret. exact I.
    - op. eapply succeeds_bind; [apply IH |]. intros later _. op. apply succeeds_op.
Qed.

Lemma succeeds_array_elim : forall r n ea ei, (Z.of_nat (S n) <? 2 ^ 63)%Z = true ->
    succeeds (emit_array_elim (R_Array r (S n)) ea R_I64 ei) (fun re => fst re = r).
Proof.
    intros * H. cbn [emit_array_elim].
    assert (Hfits : fits_i64 (Z.of_nat (S n)) = true).
    { unfold fits_i64. apply andb_true_iff. split; [apply Z.leb_le; lia | exact H]. }
    rewrite Hfits. do 4 op.
    eapply succeeds_bind; [apply succeeds_check |]. intros _ _.
    eapply succeeds_bind; [apply succeeds_select_elem |]. intros v _. apply succeeds_ret. reflexivity.
Qed.

(* The members of a struct. rs are their representations and names. *)
Lemma succeeds_members : forall (emit : Term -> Emit (Rep * exp typ)) ms (rs : list (Rep * name)),
    Forall2 (fun m r => snd m = snd r /\ succeeds (emit (fst m)) (fun re => fst re = fst r)) ms rs ->
    succeeds (emit_members emit ms) (fun members => map (fun m => (fst (fst m), snd m)) members = rs).
Proof.
    intros emit ms rs H. induction H as [| [tm x] [r x'] ms rs [Hx Hm] _ IH].
    - apply succeeds_ret. reflexivity.
    - cbn [fst snd] in *. subst x'.
      change (emit_members emit ((tm, x) :: ms))
        with (bind (emit tm) (fun re : Rep * exp typ =>
                let '(r, e) := re in
                bind (emit_members emit ms) (fun rest => ret ((r, e, x) :: rest)))).
      eapply succeeds_bind; [exact Hm |]. intros [r0 e] Hr. cbn [fst] in Hr. subst r0.
      eapply succeeds_bind; [exact IH |]. intros rest Hrest.
      apply succeeds_ret. cbn [map fst snd]. rewrite Hrest. reflexivity.
Qed.

(* The elements of an array, which all have the representation r *)
Lemma succeeds_elems : forall (emit : Term -> Emit (Rep * exp typ)) es r,
    Forall (fun tm => succeeds (emit tm) (fun re => fst re = r)) es ->
    succeeds (emit_elems emit es)
        (fun elems => length elems = length es /\ Forall (fun re : Rep * exp typ => fst re = r) elems).
Proof.
    intros emit es r H. induction H as [| tm es Hm _ IH].
    - apply succeeds_ret. split; [reflexivity | constructor].
    - change (emit_elems emit (tm :: es))
        with (bind (emit tm) (fun re => bind (emit_elems emit es) (fun rest => ret (re :: rest)))).
      eapply succeeds_bind; [exact Hm |]. intros re Hr.
      eapply succeeds_bind; [exact IH |]. intros rest [Hlen Hrest].
      apply succeeds_ret. split; [cbn [length]; rewrite Hlen; reflexivity | constructor; assumption].
Qed.

(** * Terms *)

Section Terms.
    Variable ctx : tlm_ctx.

    (* What the induction says about a subterm *)
    Definition accepted (t : Term) : Prop := forall ty,
        syn_typed ctx t ty -> supported ctx t = true ->
        succeeds (emit_term ctx t) (fun re => fst re = rep_of_ty ty).

    (* The members of a well-typed supported struct: what [succeeds_members] and
       [succeeds_struct] need *)
    Lemma accepted_members : forall (ms : list (Term * name)) (fs : list (Ty * name)),
        Forall (fun m => accepted (fst m)) ms ->
        Forall2 (syn_typed ctx) (map fst ms) (map fst fs) ->
        map snd ms = map snd fs ->
        forallb (fun m => supported ctx (fst m) && negb (is_unit_typed ctx (fst m))) ms = true ->
        let rs := map (fun f => (rep_of_ty (fst f), snd f)) fs in
        Forall2 (fun m r => snd m = snd r /\ succeeds (emit_term ctx (fst m)) (fun re => fst re = fst r)) ms rs /\
        Forall (fun r : Rep * name => is_unit (fst r) = false) rs.
    Proof.
        induction ms as [| m ms IH]; intros [| f fs] Hacc Hty Hnames Hsup; cbn [map forallb] in *;
          inversion Hty; subst; [split; constructor |].
        inversion Hacc; subst. injection Hnames as Hname Hnames.
        apply andb_true_iff in Hsup as [Hm Hsup]. apply andb_true_iff in Hm as [Hm Hunit].
        destruct (IH fs) as [Hrest Hunits]; try assumption.
        split; constructor; try assumption.
        - cbn [fst snd]. split; [exact Hname | auto].
        - cbn [fst]. apply is_unit_rep; [eapply typed_has_rep | eapply not_unit_typed]; eassumption.
    Qed.

    Lemma no_unit_member : forall (members : list (Rep * exp typ * name)) (rs : list (Rep * name)),
        map (fun m => (fst (fst m), snd m)) members = rs ->
        Forall (fun r => is_unit (fst r) = false) rs ->
        existsb (fun m => is_unit (fst (fst m))) members = false.
    Proof.
        induction members as [| m members IH]; intros rs <- H; [reflexivity |].
        cbn [map existsb] in *. inversion H; subst. cbn [fst] in *.
        apply orb_false_iff. split; [assumption | eapply IH; [reflexivity | assumption]].
    Qed.

    (* The elements of a well-typed supported array *)
    Lemma accepted_elems : forall es el_ty,
        Forall accepted es ->
        Forall (fun tm => syn_typed ctx tm el_ty) es ->
        forallb (fun e => supported ctx e && negb (is_unit_typed ctx e)) es = true ->
        Forall (fun tm => succeeds (emit_term ctx tm) (fun re => fst re = rep_of_ty el_ty)) es.
    Proof.
        induction es as [| e es IH]; intros el_ty Hacc Hty Hsup; [constructor |].
        inversion Hacc; subst. inversion Hty; subst. cbn [forallb] in Hsup.
        apply andb_true_iff in Hsup as [He Hsup]. apply andb_true_iff in He as [He _].
        constructor; auto.
    Qed.

    Theorem emit_term_succeeds : forall t, accepted t.
    Proof.
        induction t as
            [ | b | f | x | x | op t1 IH1 t2 IH2 | chan | cast_ty tm IHtm
            | ms IHms | es IHes | tm IHtm x | tm IHtm idx IHidx ] using Term_ind';
            intros ty Hty Hsup; inversion Hty; subst; cbn [emit_term].
        - apply succeeds_ret. reflexivity.
        - apply succeeds_ret. reflexivity.
        - apply succeeds_ret. reflexivity.
        - apply succeeds_ret. reflexivity.
        - apply succeeds_ret. reflexivity.
        - (* operator *)
          cbn [supported] in Hsup. apply andb_true_iff in Hsup as [Hs1 Hs2].
          eapply succeeds_bind; [eapply IH1; eassumption |]. intros [r1 e1] Hr1.
          eapply succeeds_bind; [eapply IH2; eassumption |]. intros [r2 e2] Hr2.
          cbn [fst] in *. subst r1 r2.
          match goal with H : bin_op_result_type _ ?T1 ?T2 = Some _ |- _ =>
            destruct T1, T2; cbn in H; try discriminate H; injection H as <-
          end; destruct op; run.
        - (* telemetry *)
          cbn [supported] in Hsup. apply andb_true_iff in Hsup as [Hfits Hfunc].
          match goal with H : ctx chan = Some _ |- _ => rewrite H in *; clear H end.
          rewrite Hfits.
          destruct ty; cbn in Hfunc; try discriminate Hfunc; run.
        - (* cast *)
          cbn [supported] in Hsup.
          eapply succeeds_bind; [eapply IHtm; eassumption |]. intros [r e] Hr. cbn [fst] in Hr. subst r.
          apply succeeds_cast. assumption.
        - (* struct *)
          rewrite supported_struct in Hsup.
          destruct (accepted_members ms fs) as [Hms Hunits]; try assumption.
          eapply succeeds_bind; [apply succeeds_members; exact Hms |]. intros members Hmembers. cbv beta in Hmembers.
          rewrite rep_of_ty_struct, <- Hmembers. apply succeeds_struct.
          + (* the members have the names of the terms, which are all different *)
            assert (Hnames : map snd members = map snd ms).
            { apply (f_equal (map snd)) in Hmembers. rewrite !map_map in Hmembers.
              match goal with H : map snd ms = map snd fs |- _ =>
                exact (eq_trans Hmembers (eq_sym H))
              end. }
            rewrite Hnames. apply no_dup_names_spec. assumption.
          + eapply no_unit_member; eassumption.
        - (* array *)
          rewrite supported_array in Hsup.
          eapply succeeds_bind; [apply succeeds_elems; eapply accepted_elems; eassumption |].
          intros elems [Hlen Hreps].
          rewrite rep_of_ty_array, <- Hlen. apply succeeds_array; [| | exact Hreps].
          + intros ->. destruct es; [contradiction | discriminate].
          + destruct es as [| e es]; [contradiction |].
            match goal with H : Forall _ (e :: es) |- _ => inversion H; subst end.
            cbn [forallb] in Hsup. apply andb_true_iff in Hsup as [He _]. apply andb_true_iff in He as [He Hunit].
            apply is_unit_rep; [eapply typed_has_rep | eapply not_unit_typed]; eassumption.
        - (* member of a struct *)
          cbn [supported] in Hsup.
          eapply succeeds_bind; [eapply IHtm; eassumption |]. intros [r e] Hr. cbn [fst] in Hr. subst r.
          rewrite rep_of_ty_struct.
          match goal with H : field_ty _ x = Some _ |- _ => destruct (find_member_field _ _ _ 0%Z H) as [k Hk] end.
          eapply succeeds_struct_elim. exact Hk.
        - (* element of an array *)
          cbn [supported] in Hsup. apply andb_true_iff in Hsup as [Hsup Hlen]. apply andb_true_iff in Hsup as [Hsa Hsi].
          match goal with H : syn_typed ctx tm (T_Array _) |- _ =>
            rewrite (type_of_complete _ _ _ H) in Hlen; pose proof (typed_has_rep _ _ _ H Hsa) as Harr
          end.
          rewrite has_rep_array in Harr. apply andb_true_iff in Harr as [Hne _].
          destruct len as [| n]; [discriminate |].
          eapply succeeds_bind; [eapply IHtm; eassumption |]. intros [ra ea] Hra.
          eapply succeeds_bind; [eapply IHidx; eassumption |]. intros [ri ei] Hri.
          cbn [fst] in *. subst ra ri. rewrite rep_of_ty_array. cbn [rep_of_ty].
          apply succeeds_array_elim. exact Hlen.
    Qed.
End Terms.

(** * Programs *)

Theorem emit_program_is_complete : emit_program_complete.
Proof.
    intros ctx t ty Hty Hsup.
    destruct (emit_term_succeeds ctx t ty Hty Hsup 0%Z) as ([r e] & c & n' & E & Hr).
    cbn [fst] in Hr. subst r.
    eexists. unfold emit_program. rewrite E. split; reflexivity.
Qed.

Print Assumptions emit_program_is_complete.
