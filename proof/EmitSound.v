(** [emit_program] only accepts a well-typed term which is [supported]: the other direction
    of [EmitComplete]. Like that one, this is only about whether the emitter fails. *)

From Stdlib Require Import ZArith String List Bool Lia.
From ExtLib Require Import Structures.Monads.
From Vellvm Require Import Syntax.
From FpyCert Require Import Syntax State SyntacticTyping SyntacticTypingFacts HostInterface EmitLLVM RelateFpyToLLVM EmitComplete.

Import ListNotations.

#[local] Existing Instance EmitLLVM.Monad_Emit.

(** * What an emitter gives when it doesn't fail *)

(* Every result of m satisfies P *)
Definition results {A} (m : Emit A) (P : A -> Prop) : Prop :=
    forall n a c n', m n = inr (a, c, n') -> P a.

Lemma results_ret : forall A (a : A) (P : A -> Prop), P a -> results (ret a) P.
Proof. intros * H n a' c n' E. cbn in E. injection E as <- _ _. exact H. Qed.

Lemma results_bind : forall A B (m : Emit A) (k : A -> Emit B) (P : A -> Prop) (Q : B -> Prop),
    results m P -> (forall a, P a -> results (k a) Q) -> results (bind m k) Q.
Proof.
    intros * Hm Hk n b c n' E. cbn in E.
    destruct (m n) as [| [[a c1] n1]] eqn:E1; [discriminate |].
    destruct (k a n1) as [| [[b' c2] n2]] eqn:E2; [discriminate |].
    injection E as <- _ _. eapply Hk; [eapply Hm; exact E1 | exact E2].
Qed.

Lemma results_weaken : forall A (m : Emit A) (P Q : A -> Prop),
    results m P -> (forall a, P a -> Q a) -> results m Q.
Proof. intros * H HPQ n a c n' E. eapply HPQ, H, E. Qed.

Lemma results_error : forall A err (P : A -> Prop), results (emit_error err) P.
Proof. intros * n a c n' E. discriminate E. Qed.

Lemma results_true : forall A (m : Emit A), results m (fun _ => True).
Proof. intros * n a c n' _. exact I. Qed.

(* An emitter has one result, so what [succeeds] says about it holds *)
Lemma succeeds_results : forall A (m : Emit A) (P : A -> Prop), succeeds m P -> results m P.
Proof.
    intros * H n a c n' E. destruct (H n) as (a' & c' & n'' & E' & Ha).
    rewrite E in E'. injection E' as -> _ _. exact Ha.
Qed.

(* A part of the emitter whose result doesn't matter, and then the rest *)
Ltac skip := eapply results_bind; [apply results_true | intros ? _].

(* The value which the emitter reads from the bytes of a telemetry channel has the
   representation of the channel's type *)
Lemma results_deserialize : forall ty bytes,
    results (emit_deserialize ty bytes) (fun re => fst re = rep_of_ty ty).
Proof.
    intros ty bytes. destruct ty; try apply results_error; cbn [emit_deserialize].
    - destruct bytes as [| byte [| ? ?]]; try apply results_error.
      skip. skip. skip. skip. apply results_ret. reflexivity.
    - skip. skip. apply results_ret. reflexivity.
    - skip. apply results_ret. reflexivity.
    - skip. apply results_ret. reflexivity.
Qed.

(** * Types *)

Lemma Ty_ind' (P : Ty -> Prop) :
    P T_Unit -> P T_Bool -> P T_F64 -> P T_I64 -> P T_U64 -> P T_Top -> P T_Bot ->
    (forall fs, Forall (fun f => P (fst f)) fs -> P (T_Struct fs)) ->
    (forall el len, P el -> P (T_Array (el, len))) ->
    forall ty, P ty.
Proof.
    intros Hunit Hbool Hf64 Hi64 Hu64 Htop Hbot Hstruct Harray.
    fix IH 1. destruct ty as [| | | | | | | fs | [el len]].
    1-7: assumption.
    - apply Hstruct. induction fs as [| [ty x] fs IHfs]; constructor; [apply IH | exact IHfs].
    - apply Harray, IH.
Qed.

(* Two types of supported terms which have the same representation are the same type *)
Lemma rep_of_ty_inj : forall a b,
    has_rep a = true -> has_rep b = true -> rep_of_ty a = rep_of_ty b -> a = b.
Proof.
    induction a as [| | | | | | | fs IH | el len IH] using Ty_ind'; intros b Ha Hb E;
      destruct b as [| | | | | | | fs' | [el' len']]; try discriminate; try reflexivity.
    - rewrite !rep_of_ty_struct in E. injection E as E. rewrite has_rep_struct in Ha, Hb. f_equal.
      revert fs' Ha Hb E.
      induction IH as [| [ty x] fs IHty _ IHfs]; intros [| [ty' x'] fs'] Ha Hb E; try discriminate; [reflexivity |].
      cbn [map forallb fst snd] in *. injection E as Ety Ex E.
      apply andb_true_iff in Ha as [Hty Ha]. apply andb_true_iff in Hb as [Hty' Hb].
      f_equal; [f_equal; [apply IHty; assumption | assumption] | apply IHfs; assumption].
    - rewrite !rep_of_ty_array in E. injection E as Eel Elen. rewrite has_rep_array in Ha, Hb.
      apply andb_true_iff in Ha as [_ Ha]. apply andb_true_iff in Hb as [_ Hb].
      rewrite (IH el' Ha Hb Eel), Elen. reflexivity.
Qed.

(** * The parts of the emitter *)

Lemma results_add : forall r1 e1 r2 e2,
    results (emit_add r1 e1 r2 e2)
        (fun re => r1 = fst re /\ r2 = fst re /\ (fst re = R_I64 \/ fst re = R_U64 \/ fst re = R_F64)).
Proof.
    intros. destruct r1, r2; cbn [emit_add]; try apply results_error;
      apply succeeds_results; intros n; do 3 eexists; (split; [reflexivity |]); cbn [fst]; auto.
Qed.

Lemma results_cast : forall from to e, has_rep from = true ->
    results (emit_cast to (rep_of_ty from) e) (fun re => can_cast from to = true /\ fst re = rep_of_ty to).
Proof.
    intros from to e Hrep.
    destruct from as [| | | | | | | fs | [el len]], to as [| | | | | | | fs' | [el' len']];
      try discriminate Hrep; cbn [emit_cast rep_of_ty]; try apply results_error;
      apply succeeds_results; intros n; do 3 eexists; (split; [reflexivity | split; reflexivity]).
Qed.

Lemma results_struct : forall members : list (Rep * exp typ * name),
    results (emit_struct members) (fun re =>
        no_dup_names (map snd members) = true /\
        existsb (fun m => is_unit (fst (fst m))) members = false /\
        fst re = R_Struct (map (fun m => (fst (fst m), snd m)) members)).
Proof.
    intros members. unfold emit_struct.
    destruct (no_dup_names (map snd members)) eqn:Hnames; [| apply results_error]. cbn [negb].
    destruct (existsb _ members) eqn:Hunit; [apply results_error |]. cbv zeta.
    destruct members as [| m members].
    - apply results_ret. auto.
    - skip. apply results_ret. auto.
Qed.

Lemma results_array : forall elems,
    results (emit_array elems) (fun re => exists r,
        elems <> [] /\ is_unit r = false /\ Forall (fun el : Rep * exp typ => fst el = r) elems /\
        fst re = R_Array r (length elems)).
Proof.
    intros elems. unfold emit_array.
    destruct elems as [| [r e0] elems0]; [apply results_error |]. cbv beta iota.
    destruct (is_unit r) eqn:Hunit; [apply results_error |].
    destruct (forallb _ _) eqn:Hsame; [| apply results_error]. cbv zeta.
    skip. apply results_ret.
    exists r. split; [discriminate |]. split; [exact Hunit |]. split; [| reflexivity].
    apply Forall_forall. intros el Hin. rewrite forallb_forall in Hsame. specialize (Hsame el Hin).
    destruct (Rep_eq_dec (fst el) r); [assumption | discriminate].
Qed.

Lemma results_struct_elim : forall r e x,
    results (emit_struct_elim r e x)
        (fun re => exists ms k, r = R_Struct ms /\ find_member ms x 0 = Some (k, fst re)).
Proof.
    intros. destruct r as [| | | | | ms | r0 len]; cbn [emit_struct_elim]; try apply results_error.
    destruct (find_member ms x 0) as [[k r'] |] eqn:Hfind; [| apply results_error].
    skip. apply results_ret. eauto.
Qed.

Lemma results_array_elim : forall ra ea ri ei,
    results (emit_array_elim ra ea ri ei) (fun re => exists n,
        ra = R_Array (fst re) (S n) /\ ri = R_I64 /\ fits_i64 (Z.of_nat (S n)) = true).
Proof.
    intros. destruct ra as [| | | | | ms | r [| n]], ri; cbn [emit_array_elim]; try apply results_error.
    destruct (fits_i64 (Z.of_nat (S n))) eqn:Hfits; [| apply results_error].
    do 6 skip. apply results_ret. exists n. auto.
Qed.

(* The emitter only finds a member which the type checker finds *)
Lemma find_member_field_inv : forall fs x k0 k r,
    find_member (map (fun f => (rep_of_ty (fst f), snd f)) fs) x k0 = Some (k, r) ->
    exists ty, field_ty fs x = Some ty /\ r = rep_of_ty ty.
Proof.
    induction fs as [| [ty0 nm] fs IH]; intros x k0 k r H; [discriminate |].
    cbn [field_ty map find_member fst snd] in *.
    destruct (String.eqb nm x); [injection H as _ <-; eauto | eapply IH, H].
Qed.

(* The members of a struct, where Q relates each term to the representation of its result *)
Lemma results_members : forall (emit : Term -> Emit (Rep * exp typ)) (Q : Term -> Rep -> Prop) ms,
    Forall (fun m => results (emit (fst m)) (fun re => Q (fst m) (fst re))) ms ->
    results (emit_members emit ms)
        (fun members => Forall2 (fun (m : Term * name) (mem : Rep * exp typ * name) =>
                                   snd mem = snd m /\ Q (fst m) (fst (fst mem))) ms members).
Proof.
    intros emit Q ms H. induction H as [| [tm x] ms Hm _ IH].
    - apply results_ret. constructor.
    - change (emit_members emit ((tm, x) :: ms))
        with (bind (emit tm) (fun re : Rep * exp typ =>
                let '(r, e) := re in
                bind (emit_members emit ms) (fun rest => ret ((r, e, x) :: rest)))).
      eapply results_bind; [exact Hm |]. intros [r e] Hr.
      eapply results_bind; [exact IH |]. intros rest Hrest.
      apply results_ret. constructor; [split; [reflexivity | exact Hr] | exact Hrest].
Qed.

(* The elements of an array *)
Lemma results_elems : forall (emit : Term -> Emit (Rep * exp typ)) (Q : Term -> Rep -> Prop) es,
    Forall (fun tm => results (emit tm) (fun re => Q tm (fst re))) es ->
    results (emit_elems emit es) (fun elems => Forall2 (fun tm (re : Rep * exp typ) => Q tm (fst re)) es elems).
Proof.
    intros emit Q es H. induction H as [| tm es Hm _ IH].
    - apply results_ret. constructor.
    - change (emit_elems emit (tm :: es))
        with (bind (emit tm) (fun re => bind (emit_elems emit es) (fun rest => ret (re :: rest)))).
      eapply results_bind; [exact Hm |]. intros re Hr.
      eapply results_bind; [exact IH |]. intros rest Hrest.
      apply results_ret. constructor; [exact Hr | exact Hrest].
Qed.

(** * Terms *)

Section Terms.
    Variable ctx : tlm_ctx.

    (* t is well-typed and supported, and r is the representation of its type *)
    Definition typed_as (t : Term) (r : Rep) : Prop :=
        exists ty, syn_typed ctx t ty /\ supported ctx t = true /\ r = rep_of_ty ty.

    (* What the induction says about a subterm *)
    Definition checked (t : Term) : Prop :=
        results (emit_term ctx t) (fun re => typed_as t (fst re)).

    (* The type of a struct whose members the emitter accepted *)
    Lemma members_typed : forall (ms : list (Term * name)) (members : list (Rep * exp typ * name)),
        Forall2 (fun m mem => snd mem = snd m /\ typed_as (fst m) (fst (fst mem))) ms members ->
        existsb (fun m => is_unit (fst (fst m))) members = false ->
        exists fs : list (Ty * name),
            map snd members = map snd ms /\
            map snd ms = map snd fs /\
            Forall2 (syn_typed ctx) (map fst ms) (map fst fs) /\
            forallb (fun m => supported ctx (fst m) && negb (is_unit_typed ctx (fst m))) ms = true /\
            map (fun m => (fst (fst m), snd m)) members = map (fun f => (rep_of_ty (fst f), snd f)) fs.
    Proof.
        induction 1 as [| [tm x] [[r e] x'] ms members [Hx (ty & Hty & Hsup & Hr)] _ IH]; intros Hunit.
        - exists []. split; [reflexivity |]. split; [reflexivity |]. split; [constructor |]. split; reflexivity.
        - cbn [fst snd existsb] in *. subst x' r. apply orb_false_iff in Hunit as [Hu Hunit].
          destruct (IH Hunit) as (fs & Hn1 & Hn2 & Htys & Hsups & Hreps).
          exists ((ty, x) :: fs). cbn [map fst snd forallb].
          split; [f_equal; assumption |]. split; [f_equal; assumption |].
          split; [constructor; assumption |].
          split; [| f_equal; assumption].
          apply andb_true_iff. split; [| exact Hsups]. apply andb_true_iff. split; [exact Hsup |].
          unfold is_unit_typed. rewrite (type_of_complete _ _ _ Hty).
          destruct ty; try reflexivity. discriminate Hu.
    Qed.

    (* The elements of an array which the emitter accepted all have the type el_ty *)
    Lemma elems_typed : forall es (elems : list (Rep * exp typ)) el_ty,
        Forall2 (fun tm re => typed_as tm (fst re)) es elems ->
        Forall (fun re => fst re = rep_of_ty el_ty) elems ->
        has_rep el_ty = true -> el_ty <> T_Unit ->
        Forall (fun tm => syn_typed ctx tm el_ty) es /\
        forallb (fun e => supported ctx e && negb (is_unit_typed ctx e)) es = true.
    Proof.
        induction 1 as [| tm re es elems (ty & Hty & Hsup & Hr) _ IH]; intros Hall Hrep Hne.
        - split; [constructor | reflexivity].
        - inversion Hall as [| ? ? Hre Hall']; subst.
          destruct (IH Hall' Hrep Hne) as [Htys Hsups].
          assert (ty = el_ty).
          { apply rep_of_ty_inj; [eapply typed_has_rep; eassumption | assumption | congruence]. }
          subst ty. split; [constructor; assumption |].
          cbn [forallb]. apply andb_true_iff. split; [| exact Hsups]. apply andb_true_iff. split; [exact Hsup |].
          unfold is_unit_typed. rewrite (type_of_complete _ _ _ Hty).
          destruct el_ty; try reflexivity. contradiction.
    Qed.

    Theorem emit_term_checked : forall t, checked t.
    Proof.
        induction t as
            [ | b | f | x | x | op t1 IH1 t2 IH2 | chan | cast_ty tm IHtm
            | ms IHms | es IHes | tm IHtm x | tm IHtm idx IHidx ] using Term_ind';
            unfold checked; cbn [emit_term].
        1-5: apply results_ret; eexists; (split; [constructor |]); split; reflexivity.
        - (* operator *)
          eapply results_bind; [exact IH1 |]. intros [r1 e1] (ty1 & Hty1 & Hsup1 & Hr1).
          eapply results_bind; [exact IH2 |]. intros [r2 e2] (ty2 & Hty2 & Hsup2 & Hr2).
          cbn [fst] in *. subst r1 r2. destruct op. cbn [emit_bin_op].
          eapply results_weaken; [apply results_add |]. intros [r e] (E1 & E2 & Hr). cbn [fst] in *.
          assert (Hsup : supported ctx (t_bin_op BinOp_Add t1 t2) = true)
            by (cbn [supported]; rewrite Hsup1, Hsup2; reflexivity).
          destruct Hr as [-> | [-> | ->]];
            destruct ty1 as [| | | | | | | fs1 | [el1 len1]]; try discriminate E1;
            destruct ty2 as [| | | | | | | fs2 | [el2 len2]]; try discriminate E2;
            eexists; (split; [exact (ST_BinOp ctx BinOp_Add t1 t2 _ _ _ Hty1 Hty2 eq_refl) |]);
            (split; [exact Hsup | reflexivity]).
        - (* telemetry *)
          destruct (fits_i64 chan) eqn:Hfits; [| apply results_error].
          destruct (ctx chan) as [ty |] eqn:Hctx; [| apply results_error].
          destruct (serialized_size ty) as [size |] eqn:Hsize; [| apply results_error].
          skip. eapply results_weaken; [apply results_deserialize |]. intros [r e] Hr.
          exists ty. split; [constructor; exact Hctx |]. split.
          + cbn [supported]. rewrite Hfits, Hctx, Hsize. reflexivity.
          + exact Hr.
        - (* cast *)
          eapply results_bind; [exact IHtm |]. intros [r e] (from & Hty & Hsup & Hr). cbn [fst] in Hr. subst r.
          eapply results_weaken; [apply results_cast; eapply typed_has_rep; eassumption |].
          intros [r e'] [Hcast Hr].
          exists cast_ty. split; [eapply ST_Cast; eassumption |]. split; [exact Hsup | exact Hr].
        - (* struct *)
          eapply results_bind; [apply results_members with (Q := typed_as); exact IHms |].
          intros members Hmembers.
          eapply results_weaken; [apply results_struct |]. intros [r e] (Hnames & Hunit & Hr).
          destruct (members_typed _ _ Hmembers Hunit) as (fs & Hn1 & Hn2 & Htys & Hsups & Hreps).
          exists (T_Struct fs). split; [| split].
          + apply ST_Struct; [| exact Hn2 | exact Htys].
            (* the terms have the names of the members, which are all different *)
            apply no_dup_names_spec. exact (eq_trans (f_equal no_dup_names (eq_sym Hn1)) Hnames).
          + rewrite supported_struct. exact Hsups.
          + exact (eq_trans Hr (f_equal R_Struct Hreps)).
        - (* array *)
          eapply results_bind; [apply results_elems with (Q := typed_as); exact IHes |].
          intros elems Helems. cbv beta in Helems.
          eapply results_weaken; [apply results_array |]. intros [ra e] (r & Hne & Hunit & Hall & Hra).
          cbn [fst] in Hra.
          (* the type of the first element is the type of them all *)
          destruct elems as [| [r0 e0] elems']; [contradiction |].
          inversion Helems as [| tm0 re0 es' elems'' Hfirst Hrest]; subst.
          destruct Hfirst as (el_ty & Hty0 & Hsup0 & Hr0). cbn [fst] in Hr0.
          pose proof (Forall_inv Hall) as Hhead. cbn [fst] in Hhead. subst r0 r.
          assert (Hrep : has_rep el_ty = true) by (eapply typed_has_rep; eassumption).
          assert (Hnu : el_ty <> T_Unit) by (intros ->; discriminate Hunit).
          destruct (elems_typed _ _ el_ty Helems Hall Hrep Hnu) as [Htys Hsups].
          exists (T_Array (el_ty, length (tm0 :: es'))). split; [| split].
          + apply ST_Array; [discriminate | exact Htys].
          + rewrite supported_array. exact Hsups.
          + cbn [fst]. rewrite rep_of_ty_array. f_equal. symmetry. eapply Forall2_length. exact Helems.
        - (* member of a struct *)
          eapply results_bind; [exact IHtm |]. intros [r e] (ty0 & Hty0 & Hsup0 & Hr0). cbn [fst] in Hr0. subst r.
          eapply results_weaken; [apply results_struct_elim |]. intros [r' e'] (ms & k & Hms & Hfind).
          cbn [fst] in Hfind.
          destruct ty0 as [| | | | | | | fs | [el len]]; try discriminate Hms.
          rewrite rep_of_ty_struct in Hms. injection Hms as <-.
          destruct (find_member_field_inv _ _ _ _ _ Hfind) as (ty & Hfield & Hr).
          exists ty. split; [eapply ST_StructElim; eassumption |]. split; [exact Hsup0 | exact Hr].
        - (* element of an array *)
          eapply results_bind; [exact IHtm |]. intros [ra ea] (tya & Htya & Hsupa & Hra).
          eapply results_bind; [exact IHidx |]. intros [ri ei] (tyi & Htyi & Hsupi & Hri).
          cbn [fst] in *. subst ra ri.
          eapply results_weaken; [apply results_array_elim |]. intros [r e] (n & Harr & Hidx & Hfits).
          cbn [fst] in *.
          destruct tya as [| | | | | | | fs | [el len]]; try discriminate Harr.
          rewrite rep_of_ty_array in Harr. injection Harr as Hel Hlen. subst len.
          destruct tyi as [| | | | | | | fs | [el' len']]; try discriminate Hidx.
          exists el. split; [eapply ST_ArrayElim; eassumption |]. split; [| symmetry; exact Hel].
          cbn [supported]. rewrite Hsupa, Hsupi, (type_of_complete _ _ _ Htya). cbn [andb].
          unfold fits_i64 in Hfits. apply andb_true_iff in Hfits as [_ Hfits]. exact Hfits.
    Qed.
End Terms.

(** * Programs *)

Theorem emit_program_is_sound : emit_program_sound.
Proof.
    intros ctx t p H. unfold emit_program in H.
    destruct (emit_term ctx t 0%Z) as [| [[[r e] c] n']] eqn:E; [discriminate |].
    injection H as <-. exact (emit_term_checked ctx t _ _ _ _ E).
Qed.

Print Assumptions emit_program_is_sound.
