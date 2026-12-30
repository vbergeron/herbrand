(** The two results: accepted laws are true, and nothing absurd is accepted. *)
From Coq Require Import ZArith List Bool Lia Arith Classical.
Import ListNotations.
Require Import Syntax Model Arith Kernel Eval Soundness.
Open Scope nat_scope.

Section Main.
  Variable P : program.
  Variable W : interp.
  Variable D : nat -> val -> Prop.
  Variable N : interp.
  Hypothesis HN : model P W D N.
  Notation valid := (valid P D N).

  Lemma check_ok laws : Forall valid laws ->
    forall p s, check P laws s p = true -> holds_in P W D N s.
  Proof.
    intros HL. fix go 1. intros [a children] s. simpl.
    destruct (with_laws P laws s a) as [todo|] eqn:E; [|discriminate]. intros H.
    apply (step_ok P W D N HN laws s a todo HL E). clear E.
    revert todo H. induction children as [|p children IH]; intros [|t todo] H; try discriminate; auto.
    apply andb_true_iff in H. destruct H as [H1 H2]. constructor; [exact (go p t H1)|auto].
  Qed.

  Lemma start_wf st m : wf (start st m).
  Proof.
    intros i L. simpl in *. rewrite nth_error_app2, map_length by (rewrite map_length; lia).
    replace (length (svars st) + i - length (svars st)) with i by lia.
    rewrite nth_error_map. destruct (nth_error (sexs st) i) eqn:E; auto.
    apply nth_error_None in E. lia.
  Qed.
  Lemma start_ctx st m r : shapes P D r (svars st) -> in_ctx P D r (ctx (start st m)).
  Proof.
    intros H x s E. simpl in E. destruct (Nat.lt_ge_cases x (length (svars st))) as [L|L].
    - rewrite nth_error_app1 in E by (rewrite map_length; auto). rewrite nth_error_map in E.
      destruct (nth_error (svars st) x) eqn:E'; [|discriminate]. injection E as ->. auto.
    - rewrite nth_error_app2 in E by (rewrite map_length; auto). rewrite nth_error_map in E.
      destruct (nth_error (sexs st) _); discriminate.
  Qed.
  Lemma in_numbered (l : list lit) i x a :
    In (i, x) (combine (seq a (length l)) l) -> nth_error l (i - a) = Some x /\ a <= i.
  Proof.
    revert a. induction l as [|y l IH]; intros a; simpl; [tauto|]. intros [E|H].
    - injection E as <- <-. rewrite Nat.sub_diag. auto.
    - apply IH in H. destruct H as [H L]. replace (i - a) with (S (i - S a)) by lia. split; auto. lia.
  Qed.
  Lemma start_hyps st m h r : Forall (sat N N r) (shyps st) ->
    (forall j p ts, m = Some (MDeriv j) -> nth_error (shyps st) j = Some (LAtom p ts) ->
       F P W D N h p (map (eval r) ts)) ->
    Forall (hsat P W D N h r) (hyps (start st m)).
  Proof.
    intros H Hj. simpl. rewrite Forall_map, Forall_forall. intros [i l] Hin.
    apply in_numbered in Hin. destruct Hin as [E _]. rewrite Nat.sub_0_r in E.
    assert (T : sat N N r l) by (rewrite Forall_forall in H; apply H; eapply nth_error_In; eauto).
    unfold hsat. destruct m as [[x|x|j]|]; simpl; auto. destruct (Nat.eqb_spec i j); auto.
    subst. destruct l; simpl in *; auto. eapply Hj; eauto.
  Qed.

  (** An accepted proof shows a true statement. *)
  Theorem prove_ok laws st m p : Forall valid laws -> prove P laws st m p = true -> valid st.
  Proof.
    intros HL H. unfold prove in H. apply andb_true_iff in H. destruct H as [_ H].
    pose proof (check_ok laws HL p _ H) as C. specialize (C (start_wf st m)).
    destruct m as [[x|x|j]|].
    - (* the size of a value *)
      assert (Q : forall n r, vsize (r x) < n -> shapes P D r (svars st) ->
                Forall (sat N N r) (shyps st) ->
                conclusion P D N r (length (svars st)) (sexs st) (sgoals st)).
      { induction n as [|n IH]; intros r L R Hr; [lia|].
        apply (C 0 r); [apply start_ctx; auto|apply start_hyps; auto; discriminate|].
        intros i [= <-] r0 R0 S H0. unfold is_smaller in S. simpl in *. apply IH; auto. lia. }
      intros r R Hr. eapply Q; eauto.
    - (* an integer *)
      assert (Q : forall n r, Z.to_nat (zval (r x)) < n -> shapes P D r (svars st) ->
                Forall (sat N N r) (shyps st) ->
                conclusion P D N r (length (svars st)) (sexs st) (sgoals st)).
      { induction n as [|n IH]; intros r L R Hr; [lia|].
        apply (C 0 r); [apply start_ctx; auto|apply start_hyps; auto; discriminate|].
        intros i [= <-] r0 R0 S H0. unfold is_smaller in S. simpl in *. apply IH; auto. lia. }
      intros r R Hr. eapply Q; eauto.
    - (* the height of a derivation *)
      assert (Q : forall h n r, h < n -> shapes P D r (svars st) ->
                Forall (sat N N r) (shyps st) ->
                (forall p ts, nth_error (shyps st) j = Some (LAtom p ts) ->
                   F P W D N h p (map (eval r) ts)) ->
                conclusion P D N r (length (svars st)) (sexs st) (sgoals st)).
      { intros h n. revert h. induction n as [|n IH]; intros h r L R Hr Hj; [lia|].
        apply (C h r); [apply start_ctx; auto|apply start_hyps; auto; intros ? ? ? [= <-]; auto|].
        intros i [= <-] r0 R0 (q & ts & h' & E & L' & Hh) H0. simpl in *.
        apply (IH h'); auto; [lia|]. intros q' ts' E'. congruence. }
      intros r R Hr.
      destruct (nth_error (shyps st) j) as [[q ts| | | |]|] eqn:E.
      + assert (T : N q (map (eval r) ts))
          by (rewrite Forall_forall in Hr; exact (Hr _ (nth_error_In _ _ E))).
        apply HN in T. destruct T as [h T]. apply (Q h (S h) r); auto.
        intros ? ? [= <- <-]. auto.
      + apply (Q 0 1 r); auto; discriminate.
      + apply (Q 0 1 r); auto; discriminate.
      + apply (Q 0 1 r); auto; discriminate.
      + apply (Q 0 1 r); auto; discriminate.
      + apply (Q 0 1 r); auto; discriminate.
    - intros r R Hr.
      apply (C 0 r); [apply start_ctx; auto|apply start_hyps; auto; discriminate|discriminate].
  Qed.

  Theorem prove_all_ok l : forall laws, Forall valid laws -> prove_all P laws l = true ->
    Forall valid (map (fun x => fst (fst x)) l).
  Proof.
    induction l as [|[[st m] p] l IH]; intros laws HL H; simpl; auto.
    simpl in H. apply andb_true_iff in H. destruct H as [H1 H2].
    pose proof (prove_ok _ _ _ _ HL H1) as V. constructor; auto. apply (IH (laws ++ [st])); auto.
    apply Forall_app. auto.
  Qed.
End Main.

Definition absurdity : statement :=
  {| svars := []; shyps := []; sexs := []; sgoals := [LCmp Eq (ETerm (Int 0)) (ETerm (Int 1))] |}.

(** Whatever the proof, [0 = 1] is refused, as soon as the program is stratified
    and some data satisfies the [given]s. *)
Theorem consistent P W D givens m p :
  stratified P -> (forall N, model P W D N -> Forall (valid P D N) givens) ->
  prove P givens absurdity m p = false.
Proof.
  intros S G. destruct (prove P givens absurdity m p) eqn:E; auto. exfalso.
  destruct (model_exists P W D S) as [N HN].
  destruct (prove_ok P W D N HN _ _ _ _ (G N HN) E (fun _ => VInt 0)) as (ws & _ & H).
  - intros i s Q. destruct i; discriminate.
  - constructor.
  - apply Forall_inv in H. simpl in H. discriminate.
Qed.
Print Assumptions consistent.
