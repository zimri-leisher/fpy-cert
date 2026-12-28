(** The type checker [type_of] agrees with the typing relation [syn_typed]:
    it is sound (every type it returns is derivable) and complete (every
    derivable type is the one it returns).

    Neither proof depends on what [bin_op_result_type] computes. *)

From Stdlib Require Import String List Bool.
From FpyCert Require Import Syntax State SyntacticTyping.

(** * Induction on terms

    Struct members and array elements sit inside lists, so the induction
    principle Rocq generates for [Term] has no hypothesis for them. This one
    does. *)

Lemma Term_ind' (P : Term -> Prop) :
    P t_unit ->
    (forall b, P (t_bool b)) ->
    (forall f, P (t_f64 f)) ->
    (forall x, P (t_i64 x)) ->
    (forall x, P (t_u64 x)) ->
    (forall op lhs, P lhs -> forall rhs, P rhs -> P (t_bin_op op lhs rhs)) ->
    (forall i, P (t_tlm_ident i)) ->
    (forall ty tm, P tm -> P (t_cast ty tm)) ->
    (forall ms, Forall (fun m => P (fst m)) ms -> P (t_struct ms)) ->
    (forall es, Forall P es -> P (t_array es)) ->
    (forall tm, P tm -> forall x, P (t_struct_elim tm x)) ->
    (forall tm, P tm -> forall idx, P idx -> P (t_array_elim tm idx)) ->
    forall t, P t.
Proof.
    intros Hunit Hbool Hf64 Hi64 Hu64 Hbin Htlm Hcast Hstruct Harray Hselim Haelim.
    fix IH 1. destruct t.
    - exact Hunit.
    - apply Hbool.
    - apply Hf64.
    - apply Hi64.
    - apply Hu64.
    - apply Hbin; apply IH.
    - apply Htlm.
    - apply Hcast, IH.
    - apply Hstruct. induction l as [| [tm x] l IHl]; constructor; [apply IH | exact IHl].
    - apply Harray. induction l as [| tm l IHl]; constructor; [apply IH | exact IHl].
    - apply Hselim, IH.
    - apply Haelim; apply IH.
Qed.

(** * The loops inside [type_of]

    [type_of] walks struct members and array elements with local [fix]es.
    These are the same loops under a name, so that lemmas can be stated about
    them; [type_of_struct] and [type_of_array] check that they are the same. *)

Definition members_loop (ctx : tlm_ctx)
    : list (Term * name) -> option (list (Ty * name)) :=
    fix members ms :=
        match ms with
        | nil => Some nil
        | (tm, x) :: ms' =>
            match type_of ctx tm with
            | Some ty =>
                match members ms' with
                | Some fs => Some ((ty, x) :: fs)
                | None => None
                end
            | None => None
            end
        end.

Definition element_type_loop (ctx : tlm_ctx) : list Term -> option Ty :=
    fix element_type es :=
        match es with
        | nil => None
        | tm :: nil => type_of ctx tm
        | tm :: es' =>
            match element_type es' with
            | Some ty_of_es' =>
                match type_of ctx tm with
                | Some ty_of_tm =>
                    if Ty_eq_dec ty_of_es' ty_of_tm then Some ty_of_es' else None
                | None => None
                end
            | None => None
            end
        end.

Lemma type_of_struct : forall ctx ms,
    type_of ctx (t_struct ms) =
    if no_dup_names (map snd ms) then
        match members_loop ctx ms with
        | Some fs => Some (T_Struct fs)
        | None => None
        end
    else None.
Proof. reflexivity. Qed.

Lemma type_of_array : forall ctx es,
    type_of ctx (t_array es) =
    match element_type_loop ctx es with
    | Some ty => Some (T_Array (ty, length es))
    | None => None
    end.
Proof. reflexivity. Qed.

Lemma element_type_loop_cons2 : forall ctx tm tm2 es,
    element_type_loop ctx (tm :: tm2 :: es) =
    match element_type_loop ctx (tm2 :: es) with
    | Some ty_of_es' =>
        match type_of ctx tm with
        | Some ty_of_tm =>
            if Ty_eq_dec ty_of_es' ty_of_tm then Some ty_of_es' else None
        | None => None
        end
    | None => None
    end.
Proof. reflexivity. Qed.

(** * What the pieces of [type_of] compute *)

Lemma no_dup_names_spec : forall xs, no_dup_names xs = true <-> NoDup xs.
Proof.
    induction xs as [| x xs IH]; cbn.
    - split; [constructor | reflexivity].
    - rewrite andb_true_iff, negb_true_iff, IH. split.
      + intros [Hx Hxs]. constructor; [| exact Hxs]. intros Hin.
        assert (existsb (String.eqb x) xs = true); [| congruence].
        apply existsb_exists. exists x. split; [exact Hin | apply String.eqb_refl].
      + intros H. inversion H; subst. split; [| assumption].
        destruct (existsb (String.eqb x) xs) eqn:E; [| reflexivity].
        apply existsb_exists in E. destruct E as [y [Hin Heq]].
        apply String.eqb_eq in Heq. subst. contradiction.
Qed.

(** The member loop succeeds exactly when every member term has a type; the
    result pairs those types with the member names, in order. *)
Lemma members_loop_spec : forall ctx ms fs,
    members_loop ctx ms = Some fs <->
    map snd ms = map snd fs /\
    Forall2 (fun tm ty => type_of ctx tm = Some ty) (map fst ms) (map fst fs).
Proof.
    intros ctx. induction ms as [| [tm x] ms IH]; intros fs; cbn.
    - split.
      + intros H. injection H as <-. split; [reflexivity | constructor].
      + intros [Hn _]. destruct fs; [reflexivity | discriminate].
    - split.
      + intros H.
        destruct (type_of ctx tm) as [ty |] eqn:Etm; [| discriminate].
        destruct (members_loop ctx ms) as [fs' |] eqn:Ems; [| discriminate].
        injection H as <-. destruct (proj1 (IH fs') eq_refl) as [Hn Hf].
        split; cbn; [f_equal; exact Hn | constructor; assumption].
      + intros [Hn Hf]. destruct fs as [| [ty y] fs]; [discriminate |].
        cbn in Hn, Hf. injection Hn as <- Hn. inversion Hf; subst.
        assert (Ems : members_loop ctx ms = Some fs) by (apply IH; split; assumption).
        rewrite H2, Ems. reflexivity.
Qed.

(** The element loop succeeds exactly when the array is non-empty and every
    element has the same type. *)
Lemma element_type_loop_spec : forall ctx es ty,
    element_type_loop ctx es = Some ty <->
    es <> nil /\ Forall (fun tm => type_of ctx tm = Some ty) es.
Proof.
    intros ctx. induction es as [| tm es IH]; intros ty.
    - split; [discriminate | intros [H _]; contradiction H; reflexivity].
    - destruct es as [| tm2 es].
      + cbn. split.
        * intros H. split; [discriminate | constructor; [exact H | constructor]].
        * intros [_ H]. inversion H; assumption.
      + rewrite element_type_loop_cons2. split.
        * intros H.
          destruct (element_type_loop ctx (tm2 :: es)) as [a |] eqn:Ees; [| discriminate].
          destruct (type_of ctx tm) as [b |] eqn:Etm; [| discriminate].
          destruct (Ty_eq_dec a b) as [<- |]; [| discriminate].
          injection H as <-. destruct (proj1 (IH a) eq_refl) as [_ HF].
          split; [discriminate | constructor; assumption].
        * intros [_ HF]. inversion HF as [| ? ? Htm HF']; subst.
          assert (Ees : element_type_loop ctx (tm2 :: es) = Some ty)
              by (apply IH; split; [discriminate | assumption]).
          rewrite Ees, Htm. destruct (Ty_eq_dec ty ty); [reflexivity | contradiction].
Qed.

(** Turn a fact about each member term into a fact about the member list. *)
Lemma Forall2_members_impl {B} (P Q : Term -> Ty -> Prop) (ms : list (Term * B)) tys :
    Forall (fun m => forall ty, P (fst m) ty -> Q (fst m) ty) ms ->
    Forall2 P (map fst ms) tys -> Forall2 Q (map fst ms) tys.
Proof.
    intros HF. revert tys.
    induction HF as [| m ms Hhd _ IH]; intros tys H2; cbn in *;
        inversion H2; subst; constructor; auto.
Qed.

(** * Soundness and completeness *)

Theorem type_of_sound : forall ctx term ty,
    type_of ctx term = Some ty -> syn_typed ctx term ty.
Proof.
    intros ctx term.
    induction term as
        [ | b | f | x | x | op lhs IHlhs rhs IHrhs | i | cast_ty tm IHtm
        | ms IHms | es IHes | tm IHtm x | tm IHtm idx IHidx ] using Term_ind';
        intros ty H.
    - injection H as <-. constructor.
    - injection H as <-. constructor.
    - injection H as <-. constructor.
    - injection H as <-. constructor.
    - injection H as <-. constructor.
    - cbn in H.
      destruct (type_of ctx lhs) as [lhs_ty |]; [| discriminate].
      destruct (type_of ctx rhs) as [rhs_ty |]; [| discriminate].
      exact (ST_BinOp ctx op lhs rhs lhs_ty rhs_ty ty
                (IHlhs _ eq_refl) (IHrhs _ eq_refl) H).
    - constructor. exact H.
    - cbn in H.
      destruct (type_of ctx tm) as [from |]; [| discriminate].
      destruct (can_cast from cast_ty) eqn:Hcast; [| discriminate].
      injection H as <-.
      exact (ST_Cast ctx cast_ty tm from (IHtm _ eq_refl) Hcast).
    - rewrite type_of_struct in H.
      destruct (no_dup_names (map snd ms)) eqn:Hnd; [| discriminate].
      destruct (members_loop ctx ms) as [fs |] eqn:Hfs; [| discriminate].
      injection H as <-. apply members_loop_spec in Hfs as [Hn Hf].
      apply ST_Struct.
      + apply no_dup_names_spec. exact Hnd.
      + exact Hn.
      + exact (Forall2_members_impl _ _ ms _ IHms Hf).
    - rewrite type_of_array in H.
      destruct (element_type_loop ctx es) as [el_ty |] eqn:Hel; [| discriminate].
      injection H as <-. apply element_type_loop_spec in Hel as [Hne HF].
      apply ST_Array; [exact Hne |].
      rewrite Forall_forall in *. intros tm Hin. apply IHes; [exact Hin | apply HF; exact Hin].
    - cbn in H.
      destruct (type_of ctx tm) as [[| | | | | | | fs | ] |]; try discriminate.
      exact (ST_StructElim ctx tm x fs ty (IHtm _ eq_refl) H).
    - cbn in H.
      destruct (type_of ctx idx) as [[] |]; try discriminate.
      destruct (type_of ctx tm) as [[| | | | | | | | [el_ty len]] |]; try discriminate.
      injection H as <-.
      exact (ST_ArrayElim ctx tm idx el_ty len (IHidx _ eq_refl) (IHtm _ eq_refl)).
Qed.

Theorem type_of_complete : forall ctx term ty,
    syn_typed ctx term ty -> type_of ctx term = Some ty.
Proof.
    intros ctx term.
    induction term as
        [ | b | f | x | x | op lhs IHlhs rhs IHrhs | i | cast_ty tm IHtm
        | ms IHms | es IHes | tm IHtm x | tm IHtm idx IHidx ] using Term_ind';
        intros ty H; inversion H; subst.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - cbn. erewrite IHlhs by eassumption. erewrite IHrhs by eassumption. assumption.
    - assumption.
    - cbn. erewrite IHtm by eassumption.
      match goal with Hcast : can_cast _ _ = true |- _ => rewrite Hcast end. reflexivity.
    - rewrite type_of_struct.
      match goal with Hnd : NoDup _ |- _ => rewrite (proj2 (no_dup_names_spec _) Hnd) end.
      assert (Ems : members_loop ctx ms = Some fs).
      { apply members_loop_spec. split; [assumption |].
        eapply Forall2_members_impl; [exact IHms | eassumption]. }
      rewrite Ems. reflexivity.
    - rewrite type_of_array.
      assert (Eel : element_type_loop ctx es = Some el_ty).
      { apply element_type_loop_spec. split; [assumption |].
        rewrite Forall_forall in *. intros tm Hin. apply IHes; auto. }
      rewrite Eel. reflexivity.
    - cbn. erewrite IHtm by eassumption. assumption.
    - cbn. erewrite IHidx by eassumption. erewrite IHtm by eassumption. reflexivity.
Qed.
