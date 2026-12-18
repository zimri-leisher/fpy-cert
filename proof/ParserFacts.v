(** [parse] returns a term exactly when the source's tokens have a parse tree
    for that term in the grammar of [FpyGrammar.vy].

    Menhir's theorems are about the tokens its parser happens to read from an
    infinite stream. Here they are restated for all the tokens of the source. *)

From Stdlib Require Import ZArith NArith String List.
From FpyCert Require Import Syntax FpyGrammar Lexer Parser.

Import ListNotations FpyGrammar.Gram MenhirLibParser.Inter.
Import Parser. (* (Menhir also has a `parse`) *)

(** The tokens [ts] have a parse tree whose semantic value is [t]. *)
Definition derives (ts : list token) (t : Term) : Prop :=
    exists tree : parse_tree (NT program'nt) ts, pt_sem tree = t.

(** ** Where the end-of-input token can be *)

Definition is_eof (t : token) : Prop := match t with EOF _ => True | _ => False end.

(* ts ends in its only EOF *)
Definition ends_in_eof (ts : list token) : Prop :=
    exists ts' pos, ts = ts' ++ [EOF pos] /\ Forall (fun t => ~ is_eof t) ts'.

Lemma keyword_not_eof : forall pos name t, keyword pos name = Some t -> ~ is_eof t.
Proof.
    intros pos name t H. unfold keyword in H.
    repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end;
      injection H as <-; exact (fun x => x).
Qed.

Lemma read_lexeme_not_eof : forall pos s t len, read_lexeme pos s = Lex_Token t len -> ~ is_eof t.
Proof.
    intros pos s t len H. unfold read_lexeme in H. destruct s as [| c s]; [discriminate |].
    destruct (keyword pos _) as [k |] eqn:Hk; [apply keyword_not_eof in Hk |];
      repeat match type of H with
      | context [match ?x with _ => _ end] => destruct x; try discriminate
      end;
      injection H as <- <-; solve [exact Hk | exact (fun x => x)].
Qed.

Lemma lex_from_ends_in_eof : forall s pos depth skip ts,
    lex_from pos depth skip s = inr ts -> ends_in_eof ts.
Proof.
    induction s as [| c s IH]; intros pos depth skip ts H; cbn [lex_from] in H.
    - injection H as <-. exists [], pos. split; [reflexivity | constructor].
    - destruct skip as [| skip]; [| eapply IH, H].
      destruct (read_lexeme pos (String c s)) as [t len | len | msg] eqn:Ht; [| eapply IH, H | discriminate].
      destruct (lex_from _ _ _ s) as [| ts'] eqn:E; [discriminate |].
      apply read_lexeme_not_eof in Ht. apply IH in E.
      assert (Hts : ts = t :: ts' \/ ts = ts') by (destruct t, depth; injection H as <-; auto).
      destruct Hts as [-> | ->]; [| exact E].
      destruct E as (ts'' & pos' & -> & Hts''). exists (t :: ts''), pos'.
      split; [reflexivity | constructor; assumption].
Qed.

(* The symbols whose words don't have an EOF *)
Definition inner (s : symbol) : Prop :=
    match s with
    | T EOF't | NT program'nt => False
    | _ => True
    end.

Scheme parse_tree_mut := Induction for parse_tree Sort Prop
  with parse_tree_list_mut := Induction for parse_tree_list Sort Prop.

Lemma inner_rhs : forall prod, prod_lhs prod <> program'nt -> Forall inner (prod_rhs_rev prod).
Proof. intros prod H. destruct prod; cbn in *; try contradiction; repeat constructor. Qed.

Lemma inner_list_no_eof : forall syms word, parse_tree_list syms word ->
    Forall inner syms -> Forall (fun t => ~ is_eof t) word.
Proof.
    intros syms word tree.
    induction tree using parse_tree_list_mut
      with (P := fun sym word _ => inner sym -> Forall (fun t => ~ is_eof t) word); intros Hin.
    - constructor; [| constructor]. destruct tok; cbn in Hin; try contradiction; exact (fun x => x).
    - apply IHtree, inner_rhs. intros E. rewrite E in Hin. exact Hin.
    - constructor.
    - inversion Hin; subst. apply Forall_app. auto.
Qed.

Lemma program_ends_in_eof : forall sym word, parse_tree sym word -> sym = NT program'nt -> ends_in_eof word.
Proof.
    intros sym word tree E. destruct tree as [tok | prod word trees]; [discriminate |].
    destruct prod; try discriminate. clear E. cbn in trees.
    inversion trees as [| syms w inits sym w' last]; subst.
    inversion last as [tok Htok |]; subst.
    destruct tok; try discriminate. eexists w, _. split; [reflexivity |].
    eapply inner_list_no_eof; [exact inits | repeat constructor].
Qed.

(* Two lists which end in their only EOF, and which start the same stream, are the same *)
Lemma same_word : forall ts1 ts2 b1 b2,
    ends_in_eof ts1 -> ends_in_eof ts2 -> (ts1 ++ b1)%buf = (ts2 ++ b2)%buf -> ts1 = ts2.
Proof.
    intros ts1 ts2 b1 b2 (w1 & p1 & -> & H1) (w2 & p2 & -> & H2). revert w2 H2.
    induction H1 as [| t1 w1 Ht1 _ IH]; intros w2 H2 E; destruct H2 as [| t2 w2 Ht2 H2];
      cbn in E; injection E; intros Hrest Hhead.
    - congruence.
    - subst t2. exfalso. apply Ht2. exact I.
    - subst t1. exfalso. apply Ht1. exact I.
    - subst t2. cbn. f_equal. apply IH; assumption.
Qed.

(** ** The theorems *)

Theorem parse_sound : forall src t, parse src = inr t -> exists ts, lex src = inr ts /\ derives ts t.
Proof.
    intros src t H. unfold parse in H.
    destruct (lex src) as [[pos msg] | ts] eqn:Hlex; [discriminate |].
    pose proof (program_correct log_steps (to_buffer src ts)) as Hcorrect.
    destruct (program log_steps (to_buffer src ts)) as [| | t' rest]; try discriminate.
    injection H as ->. destruct Hcorrect as (word & tree & Hword & Hsem).
    assert (E : word = ts).
    { symmetry. eapply same_word; [eapply lex_from_ends_in_eof, Hlex | eapply program_ends_in_eof; [exact tree | reflexivity] | exact Hword]. }
    subst word. exists ts. split; [reflexivity | exists tree; exact Hsem].
Qed.

(** The size limit is the one which makes [parse] always finish. *)
Theorem parse_complete : forall src ts (tree : parse_tree (NT program'nt) ts),
    lex src = inr ts -> pt_size tree <= 2 ^ log_steps -> parse src = inr (pt_sem tree).
Proof.
    intros src ts tree Hlex Hsize. unfold parse. rewrite Hlex.
    pose proof (program_complete log_steps ts (eofs (N.of_nat (String.length src))) tree) as Hcomplete.
    unfold to_buffer. destruct (program log_steps _) as [| | t rest].
    - contradiction.
    - exfalso. apply (Nat.lt_irrefl (pt_size tree)). eapply Nat.le_lt_trans; [exact Hsize | exact Hcomplete].
    - destruct Hcomplete as [-> _]. reflexivity.
Qed.
