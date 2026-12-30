(** Lemmas about evaluation: substitution, size, and terms that differ. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax Model Arith Kernel.
Open Scope nat_scope.

Lemma eval_agree q r r' t :
  tall q t = true -> (forall x, q x = true -> r x = r' x) -> eval r t = eval r' t.
Proof.
  intros H Hq. induction t as [x|z|c ts IH] using term_ind'; simpl in *; auto.
  f_equal. rewrite forallb_forall in H. rewrite Forall_forall in IH.
  apply map_ext_in. auto.
Qed.
Lemma eval_sub r f t : eval r (tsub f t) = eval (fun x => eval r (f x)) t.
Proof.
  induction t as [x|z|c ts IH] using term_ind'; simpl; auto. f_equal. rewrite map_map.
  rewrite Forall_forall in IH. apply map_ext_in. auto.
Qed.
Lemma evals_agree q r r' ts :
  forallb (tall q) ts = true -> (forall x, q x = true -> r x = r' x) ->
  map (eval r) ts = map (eval r') ts.
Proof. rewrite forallb_forall. intros H Hq. apply map_ext_in. eauto using eval_agree. Qed.
Lemma evals_sub r f ts : map (eval r) (map (tsub f) ts) = map (eval (fun x => eval r (f x))) ts.
Proof. rewrite map_map. apply map_ext. intros. apply eval_sub. Qed.
Lemma eeval_agree q r r' e :
  eall q e = true -> (forall x, q x = true -> r x = r' x) -> eeval r e = eeval r' e.
Proof.
  intros H Hq. induction e; simpl in *.
  - erewrite eval_agree; eauto.
  - apply andb_true_iff in H. destruct H. rewrite IHe1, IHe2; auto.
  - apply andb_true_iff in H. destruct H. rewrite IHe1, IHe2; auto.
  - apply andb_true_iff in H. destruct H. rewrite IHe1, IHe2; auto.
Qed.
Lemma eeval_sub r f e : eeval r (esub f e) = eeval (fun x => eval r (f x)) e.
Proof. induction e; simpl; try congruence. rewrite eval_sub. auto. Qed.
Lemma sat_agree q A N r r' l :
  lall q l = true -> (forall x, q x = true -> r x = r' x) -> sat A N r l -> sat A N r' l.
Proof.
  intros H Hq. destruct l; simpl in *; try (apply andb_true_iff in H; destruct H as [H1 H2]).
  - rewrite (evals_agree q r r'); auto.
  - rewrite (evals_agree q r r'); auto.
  - rewrite (eval_agree q r r' a), (eval_agree q r r' b); auto.
  - rewrite (eval_agree q r r' a), (eval_agree q r r' b); auto.
  - rewrite (eeval_agree q r r' a), (eeval_agree q r r' b); auto.
Qed.
Lemma sat_sub A N r f l : sat A N r (lsub f l) <-> sat A N (fun x => eval r (f x)) l.
Proof. destruct l; simpl; rewrite ?evals_sub, ?eval_sub, ?eeval_sub; reflexivity. Qed.
Lemma tall_true t : tall (fun _ => true) t = true.
Proof.
  induction t as [x|z|c ts IH] using term_ind'; simpl; auto.
  apply forallb_forall. rewrite Forall_forall in IH. auto.
Qed.
Lemma lall_true l : lall (fun _ => true) l = true.
Proof.
  assert (E : forall e, eall (fun _ => true) e = true)
    by (induction e; simpl; auto using andb_true_intro, tall_true).
  destruct l; simpl; rewrite ?tall_true, ?E; auto; apply forallb_forall; auto using tall_true.
Qed.
Lemma eval_ext r r' t : (forall x, r x = r' x) -> eval r t = eval r' t.
Proof. intros H. apply (eval_agree (fun _ => true)); auto using tall_true. Qed.
Lemma sat_ext A N r r' l : (forall x, r x = r' x) -> sat A N r l -> sat A N r' l.
Proof. intros H. apply (sat_agree (fun _ => true)); auto using lall_true. Qed.

(** ** Size *)
Fixpoint vsize (v : val) : nat :=
  match v with VCon _ vs => S (fold_right (fun v n => vsize v + n) 0 vs) | _ => 0 end.
Lemma size_in v vs c : In v vs -> vsize v < vsize (VCon c vs).
Proof.
  simpl. induction vs as [|w vs IH]; simpl; [tauto|].
  intros [->|H]; [lia|]. apply IH in H. lia.
Qed.
Lemma eqb_true {A} (dec : forall a b : A, {a = b} + {a <> b}) a b : eqb dec a b = true -> a = b.
Proof. unfold eqb. destruct (dec a b); [auto|discriminate]. Qed.
Lemma inside_size r a b : inside a b = true -> vsize (eval r a) < vsize (eval r b).
Proof.
  induction b as [x|z|c ts IH] using term_ind'; simpl inside; try discriminate.
  intros H. apply existsb_exists in H. destruct H as (t & Ht & H).
  assert (L : vsize (eval r t) < vsize (eval r (Con c ts)))
    by (apply size_in, in_map; auto).
  apply orb_true_iff in H. destruct H as [H|H].
  - apply eqb_true in H. subst. auto.
  - rewrite Forall_forall in IH. specialize (IH t Ht H). lia.
Qed.
Lemma occurs_size r x t : occurs x t = true -> vsize (r x) <= vsize (eval r t).
Proof.
  unfold occurs. intros H. apply negb_true_iff in H.
  induction t as [y|z|c ts IH] using term_ind'; simpl in H; try discriminate.
  - apply negb_false_iff, Nat.eqb_eq in H. subst. auto.
  - rewrite Forall_forall in IH.
    assert (E : exists t, In t ts /\ tall (fun y => negb (y =? x)) t = false).
    { clear IH. induction ts as [|t ts IHts]; simpl in H; [discriminate|].
      apply andb_false_iff in H. destruct H as [H|H]; [exists t; simpl; auto|].
      destruct (IHts H) as (u & ? & ?). exists u; simpl; auto. }
    destruct E as (t & Ht & E). specialize (IH t Ht E).
    pose proof (size_in (eval r t) (map (eval r) ts) c (in_map _ _ _ Ht)). simpl eval. lia.
Qed.
Lemma apart_ok r a : forall b, apart a b = true -> eval r a <> eval r b.
Proof.
  assert (C : forall x c us, existsb (occurs x) us = true -> r x <> eval r (Con c us)).
  { intros x c us H E. apply existsb_exists in H. destruct H as (u & Hu & H).
    apply (occurs_size r) in H.
    pose proof (size_in (eval r u) (map (eval r) us) c (in_map _ _ _ Hu)) as S.
    simpl eval in E. rewrite E in H. lia. }
  induction a as [x|z|c ts IH] using term_ind'; intros [y|w|d us]; simpl apart; try discriminate.
  - apply C.
  - intros H [= ->]. rewrite Z.eqb_refl in H. discriminate.
  - intros H E. symmetry in E. revert E. apply C. auto.
  - intros H [= <- E]. rewrite Nat.eqb_refl in H. simpl in H.
    assert (L : length ts = length us).
    { apply (f_equal (@length val)) in E. rewrite !map_length in E. auto. }
    rewrite L, Nat.eqb_refl in H. simpl in H. clear L C.
    revert us E H. induction IH as [|t ts Ht _ IH]; intros [|u us]; simpl; try discriminate.
    intros [= E1 E2] H. apply orb_true_iff in H. destruct H as [H|H].
    + exact (Ht u H E1).
    + exact (IH us E2 H).
Qed.
Lemma forallb2_Forall2 {A B} (f : A -> B -> bool) l m :
  forallb2 f l m = true -> Forall2 (fun a b => f a b = true) l m.
Proof.
  revert m. induction l as [|a l IH]; intros [|b m]; simpl; try discriminate; auto.
  intros H. apply andb_true_iff in H. destruct H. auto.
Qed.
Lemma Forall2_nth {A B} (R : A -> B -> Prop) l m : Forall2 R l m ->
  forall i b, nth_error m i = Some b -> exists a, nth_error l i = Some a /\ R a b.
Proof.
  induction 1; intros [|i] b; simpl; try discriminate; eauto. intros [= <-]. eauto.
Qed.
Lemma Forall2_length' {A B} (R : A -> B -> Prop) l m : Forall2 R l m -> length l = length m.
Proof. induction 1; simpl; auto. Qed.

(** Values for the variables from [k]. *)
Definition over (r : env) (k : nat) (ws : list val) : env :=
  fun x => if x <? k then r x else match nth_error ws (x - k) with Some v => v | None => r x end.
Lemma over_below r k ws x : below k x = true -> r x = over r k ws x.
Proof. unfold over, below. intros ->. auto. Qed.
Lemma over_nil r k x : over r k [] x = r x.
Proof. unfold over. destruct (x <? k); auto. destruct (x - k); auto. Qed.
Lemma over_new r k ws i : over r k ws (k + i) =
  match nth_error ws i with Some v => v | None => r (k + i) end.
Proof.
  unfold over. destruct (Nat.ltb_spec (k + i) k); [lia|].
  replace (k + i - k) with i by lia. auto.
Qed.
Lemma over_over r r' k ws x : r x = r' x -> over r k ws x = over r' k ws x.
Proof. unfold over. intros ->. auto. Qed.
