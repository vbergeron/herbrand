(** What a program means: derivations with a height, and one model. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax.

Inductive val := VInt (z : Z) | VSym (k : nat) | VCon (c : nat) (vs : list val).

Definition env := nat -> val.
Definition interp := nat -> list val -> Prop.

Fixpoint eval (r : env) (t : term) : val :=
  match t with Var x => r x | Int z => VInt z | Con c ts => VCon c (map (eval r) ts) end.
Definition zval (v : val) : Z := match v with VInt z => z | _ => 0%Z end.
Fixpoint eeval (r : env) (e : expr) : Z :=
  match e with
  | ETerm t => zval (eval r t)
  | EAdd a b => eeval r a + eeval r b
  | ESub a b => eeval r a - eeval r b
  | EMul a b => eeval r a * eeval r b
  end%Z.
Definition csat (o : cmp) (a b : Z) : Prop :=
  match o with
  | Eq => a = b | Ne => a <> b | Lt => a < b | Le => a <= b | Gt => a > b | Ge => a >= b
  end%Z.

(** [A] interprets positive atoms and [N] the absent ones. *)
Definition sat (A N : interp) (r : env) (l : lit) : Prop :=
  match l with
  | LAtom p ts => A p (map (eval r) ts)
  | LNo p ts => ~ N p (map (eval r) ts)
  | LEq a b => eval r a = eval r b
  | LNe a b => eval r a <> eval r b
  | LCmp o a b => csat o (eeval r a) (eeval r b)
  end.

Section Model.
  Variable P : program.
  Variable W : interp.              (* the data of the inputs *)
  Variable D : nat -> val -> Prop.  (* the values of symbols and type parameters *)

  Inductive hasShape : val -> shape -> Prop :=
  | HInt z : hasShape (VInt z) SInt
  | HOpaque a v : D a v -> hasShape v (SOpaque a)
  | HCon c vs s cs ss :
      constructors P s = Some cs -> In (c, ss) cs -> haveShapes vs ss -> hasShape (VCon c vs) s
  with haveShapes : list val -> list shape -> Prop :=
  | HNil : haveShapes [] []
  | HCons v vs s ss : hasShape v s -> haveShapes vs ss -> haveShapes (v :: vs) (s :: ss).

  Definition shapes (r : env) (ss : list shape) : Prop :=
    forall i s, nth_error ss i = Some s -> hasShape (r i) s.

  Definition by_clause (A N : interp) (c : clause) (vs : list val) : Prop :=
    exists r, shapes r (cvars c) /\ map (eval r) (chead c) = vs /\
              Forall (sat A N r) (cbody c).

  (** [F N n p vs]: there is a derivation of [p vs] of height at most [n]. *)
  Fixpoint F (N : interp) (n : nat) (p : nat) (vs : list val) : Prop :=
    match n with
    | O => False
    | S n => match nth_error (prels P) p with
             | None => False
             | Some r => if rinput r then W p vs
                         else exists c, In c (rclauses r) /\ by_clause (F N n) N c vs
             end
    end.

  (** "Absent" means "without a derivation". *)
  Definition model (N : interp) : Prop := forall p vs, N p vs <-> exists n, F N n p vs.

  Definition level p := match nth_error (prels P) p with Some r => rlevel r | None => 0 end.
  Definition stratified : Prop :=
    forall p r c l, nth_error (prels P) p = Some r -> In c (rclauses r) -> In l (cbody c) ->
      match l with LAtom q _ => level q <= rlevel r | LNo q _ => level q < rlevel r | _ => True end.

  Lemma sat_mono (A B N : interp) r l :
    (forall p vs, A p vs -> B p vs) -> sat A N r l -> sat B N r l.
  Proof. destruct l; simpl; auto. Qed.

  Lemma F_step N n p vs : F N n p vs -> F N (S n) p vs.
  Proof.
    revert p vs. induction n as [|n IH]; [intros ? ? []|].
    intros p vs H. simpl in H. change (F N (S (S n)) p vs) with
      (match nth_error (prels P) p with None => False
       | Some r => if rinput r then W p vs
                   else exists c, In c (rclauses r) /\ by_clause (F N (S n)) N c vs end).
    destruct (nth_error (prels P) p) as [r|]; auto.
    destruct (rinput r); auto.
    destruct H as (c & Hc & e & H1 & H2 & H3). exists c. split; auto. exists e.
    repeat split; auto. eapply Forall_impl; [|exact H3]. intros l. apply sat_mono. auto.
  Qed.
  Lemma F_mono N n m p vs : n <= m -> F N n p vs -> F N m p vs.
  Proof. induction 1; auto using F_step. Qed.

  (** *** A stratified program has a model *)
  Section Exists.
    Hypothesis Hs : stratified.
    Definition agree k (N M : interp) := forall q vs, level q < k -> (N q vs <-> M q vs).

    Lemma F_agree k N M : agree k N M ->
      forall n q vs, level q <= k -> F N n q vs -> F M n q vs.
    Proof.
      intros Ha. induction n as [|n IH]; intros q vs Hq; simpl; auto.
      destruct (nth_error (prels P) q) as [r|] eqn:E; auto.
      destruct (rinput r); auto.
      assert (Hr : rlevel r <= k) by (unfold level in Hq; rewrite E in Hq; auto).
      intros (c & Hc & e & H1 & H2 & H3). exists c. split; auto. exists e.
      repeat split; auto. rewrite Forall_forall in *. intros l Hl.
      specialize (H3 l Hl). specialize (Hs q r c l E Hc Hl).
      destruct l; simpl in *; auto.
      - apply IH; auto. lia.
      - rewrite <- (Ha p _); auto. lia.
    Qed.

    Fixpoint G k : interp :=
      match k with O => fun _ _ => False | S k => fun q vs => exists n, F (G k) n q vs end.

    Lemma G_agree k : agree k (G k) (G (S k)).
    Proof.
      induction k as [|k IH]; intros q vs Hq; [lia|]. simpl. split; intros [n H]; exists n.
      - eapply F_agree; [exact IH| lia | exact H].
      - eapply F_agree; [|instantiate (1 := k); lia | exact H].
        intros q' vs' H'. symmetry. apply IH; auto.
    Qed.

    Definition top := S (list_max (map rlevel (prels P))).
    Lemma level_top p : level p < top.
    Proof.
      unfold level, top. destruct (nth_error (prels P) p) as [r|] eqn:E; [|lia].
      apply nth_error_In in E.
      assert (H : Forall (fun k => k <= list_max (map rlevel (prels P))) (map rlevel (prels P)))
        by (apply list_max_le; lia).
      rewrite Forall_forall in H. specialize (H (rlevel r) (in_map _ _ _ E)). lia.
    Qed.

    Theorem model_exists : exists N, model N.
    Proof.
      exists (G top). intros p vs. rewrite (G_agree top p vs (level_top p)). reflexivity.
    Qed.

    (** ... and only one. *)
    Theorem model_unique N M : model N -> model M -> forall p vs, N p vs <-> M p vs.
    Proof.
      intros HN HM.
      assert (H : forall k, agree k N M).
      { induction k as [|k IH]; intros q vs Hq; [lia|]. rewrite (HN q vs), (HM q vs).
        split; intros [n H]; exists n.
        - eapply F_agree; [exact IH| lia | exact H].
        - eapply F_agree; [|instantiate (1 := k); lia | exact H].
          intros q' vs' H'. symmetry. apply IH; auto. }
      intros p vs. apply (H (S (level p))). lia.
    Qed.
  End Exists.

  Section Facts.
    Variable N : interp.
    Hypothesis HN : model N.

    (** A case can be used... *)
    Lemma model_intro p r c vs :
      nth_error (prels P) p = Some r -> rinput r = false -> In c (rclauses r) ->
      by_clause N N c vs -> N p vs.
    Proof.
      intros E I Hc (e & H1 & H2 & H3).
      assert (H : exists n, Forall (sat (F N n) N e) (cbody c)).
      { clear - H3 HN. induction (cbody c) as [|l ls IH]; [exists 0; constructor|].
        inversion H3 as [|? ? Hl Hls]; subst. destruct (IH Hls) as [n Hn].
        assert (Hm : exists m, sat (F N m) N e l).
        { destruct l; simpl in Hl; try (exists 0; exact Hl). apply HN in Hl. exact Hl. }
        destruct Hm as [m Hm]. exists (max n m). constructor.
        - eapply sat_mono; [|exact Hm]. intros ? ?. apply F_mono. lia.
        - eapply Forall_impl; [|exact Hn]. intros ?. apply sat_mono. intros ? ?.
          apply F_mono. lia. }
      destruct H as [n H]. apply HN. exists (S n). simpl. rewrite E, I.
      exists c. split; auto. exists e. auto.
    Qed.

    (** ... and a derivation comes from a case, with smaller derivations. *)
    Lemma model_elim n p r vs :
      nth_error (prels P) p = Some r -> rinput r = false -> F N n p vs ->
      exists c m, In c (rclauses r) /\ m < n /\ by_clause (F N m) N c vs.
    Proof.
      intros E I H. destruct n as [|n]; [destruct H|]. simpl in H. rewrite E, I in H.
      destruct H as (c & Hc & H). exists c, n. auto.
    Qed.
  End Facts.
End Model.

(** Without stratification there may be no model: [p] when not [p]. *)
Definition liar : program :=
  {| pdatas := []; prels := [{| rinput := false; rlevel := 0;
       rclauses := [{| cvars := []; chead := []; cbody := [LNo 0 []] |}] |}] |}.
Lemma liar_has_no_model W D N : ~ model liar W D N.
Proof.
  intros H.
  assert (Hn : ~ N 0 []).
  { intros H0. pose proof H0 as H1. apply H in H1. destruct H1 as [[|n] H1]; [destruct H1|].
    simpl in H1. destruct H1 as (c & [<-|[]] & e & _ & _ & H3).
    exact (Forall_inv H3 H0). }
  apply Hn. apply H. exists 1. simpl. eexists. split; [left; reflexivity|].
  exists (fun _ => VInt 0). repeat split.
  - intros i s E. destruct i; discriminate.
  - constructor; auto.
Qed.
