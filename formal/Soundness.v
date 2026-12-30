(** What the kernel accepts is true, in the model of the program and for all data. *)
From Coq Require Import ZArith List Bool Lia Arith Classical.
Import ListNotations.
Require Import Syntax Model Arith Kernel Eval.
Open Scope nat_scope.

Section Sound.
  Variable P : program.
  Variable W : interp.
  Variable D : nat -> val -> Prop.
  Variable N : interp.
  Hypothesis HN : model P W D N.

  Notation has := (hasShape P D).
  Notation haves := (haveShapes P D).
  Notation shaped := (shapes P D).
  Notation deriv := (F P W D N).
  Notation true_ := (sat N N).

  Lemma haves_nth vs ss : haves vs ss ->
    forall i s, nth_error ss i = Some s -> exists v, nth_error vs i = Some v /\ has v s.
  Proof.
    induction 1 as [|v vs s ss H _ IH]; intros [|i] s'; simpl; try discriminate; auto.
    intros [= <-]. eauto.
  Qed.
  Lemma haves_length vs ss : haves vs ss -> length vs = length ss.
  Proof. induction 1; simpl; auto. Qed.

  (** ** Meaning of a statement *)
  Definition conclusion (r : env) k ss gs : Prop :=
    exists ws, haves ws ss /\ Forall (true_ (over r k ws)) gs.
  Definition valid (st : statement) : Prop :=
    forall r, shaped r (svars st) -> Forall (true_ r) (shyps st) ->
    conclusion r (length (svars st)) (sexs st) (sgoals st).

  (** ** Meaning of a sequent, during an induction at height [h] *)
  Definition by_mark h (m : mark) : interp :=
    match m with
    | Plain => N
    | Upto => deriv h
    | Below => fun p vs => exists n, n < h /\ deriv n p vs
    end.
  Definition hsat h r (x : hyp) : Prop := sat (by_mark h (fst x)) N r (snd x).
  Definition is_smaller h r (r0 : env) (i : ih) : Prop :=
    match ih_by i with
    | MData x => vsize (r0 x) < vsize (eval r (ih_bound i))
    | MInt x => (0 <= zval (r0 x) < zval (eval r (ih_bound i)))%Z
    | MDeriv j => exists p ts n, nth_error (shyps (ih_st i)) j = Some (LAtom p ts) /\
                                 n < h /\ deriv n p (map (eval r0) ts)
    end.
  Definition ih_ok h r (i : ih) : Prop :=
    let st := ih_st i in
    forall r0, shaped r0 (svars st) -> is_smaller h r r0 i -> Forall (true_ r0) (shyps st) ->
    conclusion r0 (length (svars st)) (sexs st) (sgoals st).
  Definition in_ctx (r : env) (g : list (option shape)) : Prop :=
    forall x s, nth_error g x = Some (Some s) -> has (r x) s.
  (** The unknowns of the goal have no shape in the context. *)
  Definition wf (s : sequent) : Prop :=
    forall i, i < length (exs s) -> nth_error (ctx s) (ex0 s + i) = Some None.
  Definition holds_in (s : sequent) : Prop :=
    wf s -> forall h r, in_ctx r (ctx s) -> Forall (hsat h r) (hyps s) ->
    (forall i, hi s = Some i -> ih_ok h r i) ->
    conclusion r (ex0 s) (exs s) (goals s).

  Lemma mark_weaken h m p vs : by_mark h m p vs -> N p vs.
  Proof. destruct m; simpl; auto; intros H; apply HN; [eauto|]. destruct H as (n & _ & H). eauto. Qed.
  Lemma hsat_true h r x : hsat h r x -> true_ r (snd x).
  Proof. apply sat_mono. apply mark_weaken. Qed.
  Lemma hyps_true h r hs : Forall (hsat h r) hs -> Forall (true_ r) (map snd hs).
  Proof. induction 1; simpl; constructor; eauto using hsat_true. Qed.
  Lemma hyp_true h r hs i m l :
    Forall (hsat h r) hs -> nth_error hs i = Some (m, l) -> true_ r l.
  Proof.
    intros H E. apply nth_error_In in E. rewrite Forall_forall in H. exact (hsat_true _ _ _ (H _ E)).
  Qed.

  Lemma csat_neg o a b : csat (cneg o) a b <-> ~ csat o a b.
  Proof. destruct o; simpl; lia. Qed.
  Lemma neg_ok r l : ~ true_ r l -> true_ r (neg l).
  Proof. destruct l; simpl; [auto | apply NNPP | auto | apply NNPP | apply csat_neg]. Qed.

  Lemma holds_ok hs r l ev : Forall (true_ r) (map snd hs) -> holds hs l ev = true -> true_ r l.
  Proof.
    intros H. destruct ev as [i| | |cs]; simpl.
    - destruct (nth_error hs i) as [[m l']|] eqn:E; [|intros; discriminate]. intros Q.
      apply eqb_true in Q. subst l'. rewrite Forall_forall in H. apply H.
      apply nth_error_In in E. apply in_map_iff. exists (m, l). auto.
    - destruct l; try discriminate. intros Q. apply eqb_true in Q. subst. simpl. auto.
    - destruct l; try discriminate. intros A. simpl. apply apart_ok. auto.
    - destruct l as [| | | |o a b]; try discriminate. intros C.
      assert (K : forall o' c, is_absurd (LCmp o' a b :: map snd hs) c = true ->
                    ~ csat o' (eeval r a) (eeval r b)).
      { intros o' c A S. eapply (is_absurd_ok N N r); [|exact A]. constructor; auto. }
      apply forallb2_Forall2 in C.
      assert (K' : forall o', In o' (opposites o) -> ~ csat o' (eeval r a) (eeval r b)).
      { clear H. revert C. generalize (opposites o) as os.
        intros os C. induction C as [|o1 c1 os cs A _ IH]; simpl; [tauto|].
        intros o' [<-|I]; eauto. }
      simpl. destruct o; simpl in K';
        try (pose proof (K' _ (or_introl eq_refl)) as K1; simpl in K1 |- *; lia).
      pose proof (K' _ (or_introl eq_refl)) as K1.
      pose proof (K' _ (or_intror (or_introl eq_refl))) as K2. simpl in K1, K2 |- *. lia.
  Qed.

  Lemma tshape_ok g r t : in_ctx r g -> forall s, tshape P g t s = true -> has (eval r t) s.
  Proof.
    intros G. induction t as [x|z|c ts IH] using term_ind'; intros s; simpl.
    - destruct (nth_error g x) as [[s'|]|] eqn:E; try discriminate. intros Q.
      apply eqb_true in Q. subst. auto.
    - intros Q. apply eqb_true in Q. subst. constructor.
    - destruct (constructors P s) as [cs|] eqn:E; [|discriminate]. intros H.
      apply existsb_exists in H. destruct H as ([d ss] & Hin & H).
      apply andb_true_iff in H. destruct H as [Hc H]. apply Nat.eqb_eq in Hc. subst d.
      econstructor; [exact E|exact Hin|]. clear E Hin.
      revert ss H. induction IH as [|t ts Ht _ IH]; intros [|s' ss]; try discriminate;
        [constructor|]. intros H. apply andb_true_iff in H. destruct H. constructor; auto.
  Qed.
  Lemma tshapes_ok g r ts ss : in_ctx r g -> forallb2 (tshape P g) ts ss = true ->
    haves (map (eval r) ts) ss.
  Proof.
    intros G H. apply forallb2_Forall2 in H. induction H; simpl; constructor; auto.
    eapply tshape_ok; eauto.
  Qed.

  Section Step.
    Variable s : sequent.
    Hypothesis Hcl : closed s = true.
    Notation k := (length (ctx s)).

    Lemma closed_parts :
      (forall x, In x (hyps s) -> lall (below k) (snd x) = true) /\
      (forall g, In g (goals s) -> lall (below k) g = true) /\
      (forall i, hi s = Some i -> tall (below k) (ih_bound i) = true).
    Proof.
      unfold closed in Hcl. apply andb_true_iff in Hcl. destruct Hcl as [H H3].
      apply andb_true_iff in H. destruct H as [H1 H2].
      rewrite forallb_forall in H1, H2. repeat split; auto.
      intros i E. rewrite E in H3. auto.
    Qed.

    Variable h : nat.
    Variable r : env.
    Hypothesis Hwf : wf s.
    Hypothesis G : in_ctx r (ctx s).
    Hypothesis Hh : Forall (hsat h r) (hyps s).
    Hypothesis Hi : forall i, hi s = Some i -> ih_ok h r i.

    (** The only way to add variables and hypotheses. *)
    Lemma extend_ok ws ss new :
      haves ws ss -> Forall (hsat h (over r k ws)) new -> holds_in (extend s ss new) ->
      conclusion r (ex0 s) (exs s) (goals s).
    Proof.
      intros Hws Hnew V. destruct closed_parts as (C1 & C2 & C3).
      assert (Wf : wf (extend s ss new)).
      { intros i Hl. simpl in *. rewrite nth_error_app1; [apply Hwf; auto|].
        apply nth_error_Some. rewrite (Hwf i Hl). discriminate. }
      destruct (V Wf h (over r k ws)) as (us & U1 & U2); simpl.
      - intros x sh E. simpl in E. destruct (Nat.lt_ge_cases x k) as [L|L].
        + rewrite nth_error_app1 in E by auto. rewrite <- over_below; auto.
          unfold below. apply Nat.ltb_lt. auto.
        + rewrite nth_error_app2 in E by auto. rewrite nth_error_map in E.
          destruct (nth_error ss (x - k)) as [s'|] eqn:E'; [|discriminate].
          injection E as ->. destruct (haves_nth _ _ Hws _ _ E') as (v & Hv & Hs).
          replace x with (k + (x - k)) by lia. rewrite over_new, Hv. auto.
      - apply Forall_app. split; auto. pose proof Hh as Hh'. rewrite Forall_forall in *.
        intros x Hx. eapply sat_agree; [apply C1; auto|apply over_below|apply Hh'; auto].
      - intros i E. pose proof (Hi i E) as Hi'. specialize (C3 i E).
        unfold ih_ok, is_smaller in *. intros r0. specialize (Hi' r0).
        rewrite <- (eval_agree _ r _ _ C3 (over_below r k ws)). auto.
      - exists us. split; auto. simpl in U2. rewrite Forall_forall in *. intros g Hg.
        eapply sat_agree; [apply C2; auto| |apply U2; auto].
        intros x Hx. apply over_over. symmetry. apply over_below. auto.
    Qed.
    Lemma close_ok new :
      Forall (hsat h r) new -> holds_in (extend s [] new) ->
      conclusion r (ex0 s) (exs s) (goals s).
    Proof.
      intros H. apply (extend_ok []); [constructor|]. rewrite Forall_forall in *. intros x Hx.
      eapply sat_ext; [|apply H; auto]. intros. symmetry. apply over_nil.
    Qed.

    (** Replacing a variable by an equal value changes nothing. *)
    Lemma replace_ok x t :
      known s x = true -> tall (known s) t = true -> r x = eval r t ->
      holds_in (replace s x t) -> conclusion r (ex0 s) (exs s) (goals s).
    Proof.
      intros Kx Kt E V.
      set (f y := if y =? x then t else Var y).
      assert (Same : forall r', (forall y, known s y = true -> r y = r' y) ->
                forall y, eval r' (f y) = r' y).
      { intros r' Hr y. unfold f. destruct (Nat.eqb_spec y x); auto. subst.
        rewrite <- (Hr x Kx), E. symmetry. eapply eval_agree; eauto. }
      destruct (V Hwf h r) as (us & U1 & U2); simpl; auto.
      - pose proof Hh as Hh'. rewrite Forall_forall in *. intros y Hy. apply in_map_iff in Hy.
        destruct Hy as ([m l] & <- & Hy). unfold hsat. simpl. apply sat_sub.
        eapply sat_ext; [|exact (Hh' _ Hy)]. intros z. symmetry. apply Same. auto.
      - intros i Ei. destruct (hi s) as [j|]; [|discriminate]. injection Ei as <-.
        specialize (Hi j eq_refl). unfold ih_ok, is_smaller in *. simpl. intros r0.
        specialize (Hi r0). fold f.
        replace (eval r (tsub f (ih_bound j))) with (eval r (ih_bound j)); auto.
        rewrite eval_sub. apply eval_ext. intros y. symmetry. apply Same. auto.
      - exists us. split; auto. simpl in U2. rewrite Forall_forall in *. intros g Hg.
        specialize (U2 (lsub f g) (in_map _ _ _ Hg)). apply sat_sub in U2.
        eapply sat_ext; [|exact U2]. intros y. simpl. apply Same. intros z Hz.
        unfold over. destruct (Nat.ltb_spec z (ex0 s)); auto.
        destruct (nth_error us (z - ex0 s)) eqn:Ez; auto. exfalso.
        assert (L : z - ex0 s < length (exs s))
          by (apply haves_length in U1; simpl in U1; rewrite <- U1; apply nth_error_Some; congruence).
        specialize (Hwf _ L). replace (ex0 s + (z - ex0 s)) with z in Hwf by lia.
        unfold known in Hz. rewrite Hwf in Hz. discriminate.
    Qed.

    (** Filling a statement, then naming the values that it promises. *)
    Lemma fill_ok inst ws x n : length inst = n -> forallb (tall (below k)) inst = true ->
      eval (over r k ws) (fill inst k x) = over (fun y => eval r (fill inst k y)) n ws x.
    Proof.
      intros L B. unfold fill at 1. destruct (nth_error inst x) as [t|] eqn:E.
      - assert (Lx : x < n) by (rewrite <- L; apply nth_error_Some; congruence).
        unfold over at 2. apply Nat.ltb_lt in Lx. rewrite Lx. unfold fill. rewrite E.
        symmetry. rewrite forallb_forall in B. apply nth_error_In in E.
        eapply eval_agree; [apply B; eauto|apply over_below].
      - assert (Lx : n <= x) by (rewrite <- L; apply nth_error_None; auto).
        simpl. rewrite L, over_new. unfold over. destruct (Nat.ltb_spec x n); [lia|].
        destruct (nth_error ws (x - n)); auto. unfold fill. rewrite E, L. auto.
    Qed.
  End Step.

  Lemma case_valid p rl c : nth_error (prels P) p = Some rl -> rinput rl = false ->
    In c (rclauses rl) -> valid (case_statement p c).
  Proof.
    intros E I Hc r Hr Hb. exists []. split; [constructor|]. simpl in *. constructor; auto.
    simpl. rewrite (map_ext _ (eval r)) by (intros; apply eval_ext, over_nil).
    eapply model_intro; eauto. exists r. auto.
  Qed.

  (** A derivation comes from a case. The derivations inside are smaller. *)
  Lemma unfold_mark h m p rl vs : nth_error (prels P) p = Some rl -> rinput rl = false ->
    by_mark h m p vs -> exists c, In c (rclauses rl) /\
      exists r', shaped r' (cvars c) /\ map (eval r') (chead c) = vs /\
                 Forall (fun l => hsat h r' (child m l)) (cbody c).
  Proof.
    intros E I H.
    assert (Q : exists n, deriv n p vs /\ (m = Plain \/ n <= h)).
    { destruct m; simpl in H.
      - apply HN in H. destruct H as [n H]. eauto.
      - exists h. auto.
      - destruct H as (n & L & H). exists n. split; auto. right. lia. }
    destruct Q as (n & Q & L).
    destruct (model_elim _ _ _ _ _ _ _ _ E I Q) as (c & n' & Hc & Ln & r' & R1 & R2 & R3).
    exists c. split; auto. exists r'. repeat split; auto.
    eapply Forall_impl; [|exact R3]. intros l Hl. unfold hsat, child. simpl.
    destruct l; auto. eapply sat_mono; [|exact Hl]. intros q us Hq.
    destruct m; simpl; [apply HN; eauto| |]; exists n'; split; auto;
      destruct L as [L|L]; try discriminate; lia.
  Qed.

  Lemma values_of r n ss : shaped r ss -> n = length ss -> haves (map r (seq 0 n)) ss.
  Proof.
    intros H ->. revert r H. induction ss as [|sh ss IH]; intros r H; simpl; constructor.
    - apply H. auto.
    - rewrite <- seq_shift, map_map. apply IH. intros i sh' E. apply (H (S i)). auto.
  Qed.
  Lemma nth_seq (r : env) n i : i < n -> nth_error (map r (seq 0 n)) i = Some (r i).
  Proof.
    intros L. rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite seq_length; auto).
    rewrite seq_nth; auto.
  Qed.
  Lemma read_back (r : env) k vs : map (fun i => over r k vs (k + i)) (seq 0 (length vs)) = vs.
  Proof.
    assert (H : forall d : nat -> val,
      map (fun i => match nth_error vs i with Some v => v | None => d i end)
          (seq 0 (length vs)) = vs).
    { induction vs as [|v vs IH]; intros d; simpl; auto.
      f_equal. rewrite <- seq_shift, map_map. apply (IH (fun i => d (S i))). }
    etransitivity; [|exact (H (fun i => r (k + i)))]. apply map_ext. intros. apply over_new.
  Qed.

  (** ** Each step is correct *)
  Theorem step_ok laws s a todo : Forall valid laws ->
    with_laws P laws s a = Some todo -> Forall holds_in todo -> holds_in s.
  Proof.
    intros HL E T Hwf h r G Hh Hi. unfold with_laws in E.
    destruct (closed s) eqn:Hcl; [simpl in E|discriminate].
    pose proof (hyps_true _ _ _ Hh) as Ht.
    pose proof (extend_ok s Hcl h r Hwf G Hh Hi) as Ext.
    pose proof (close_ok s Hcl h r Hwf G Hh Hi) as Add.
    pose proof (replace_ok s h r Hwf G Hh Hi) as Rep.
    destruct a as [ws evs|src inst evs|i|x|l|e|l ev|i|i|i flip|x t ev|i|i j|i|c].
    - (* Exact *)
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate] end.
      apply andb_true_iff in B. destruct B as [B1 B2].
      exists (map (eval r) ws). split; [eapply tshapes_ok; eauto|].
      apply forallb2_Forall2 in B2. clear - B2 Ht.
      induction B2 as [|g ev gs evs H _ IH]; constructor; auto.
      apply (holds_ok _ _ _ _ Ht) in H. apply sat_sub in H. eapply sat_ext; [|exact H].
      intros x. simpl. unfold over. destruct (x <? ex0 s); auto. rewrite nth_error_map.
      destruct (nth_error ws (x - ex0 s)); auto.
    - (* Use *)
      match type of E with match ?o with _ => _ end = _ => destruct o as [st|] eqn:Est; [|discriminate] end.
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate] end.
      injection E as <-. apply andb_true_iff in B. destruct B as [B Bh].
      apply andb_true_iff in B. destruct B as [B Bk]. apply andb_true_iff in B.
      destruct B as [Bi Bs]. set (r0 := fun x => eval r (fill inst (length (ctx s)) x)).
      apply forallb2_Forall2 in Bs, Bh.
      assert (R0 : shaped r0 (svars st)).
      { intros i sh Ei. destruct (Forall2_nth _ _ _ Bs _ _ Ei) as (t & Et & Hs).
        unfold r0, fill. rewrite Et. eapply tshape_ok; eauto. }
      assert (H0 : Forall (true_ r0) (shyps st)).
      { clear - Bh Ht. induction Bh as [|g ev gs evs H _ IH]; constructor; auto.
        apply (holds_ok _ _ _ _ Ht) in H. apply sat_sub in H. exact H. }
      assert (C : conclusion r0 (length (svars st)) (sexs st) (sgoals st)).
      { destruct src as [p i|i|low high].
        - destruct (nth_error (prels P) p) as [rl|] eqn:Ep; [|discriminate].
          destruct (rinput rl) eqn:I; [discriminate|].
          destruct (nth_error (rclauses rl) i) as [c|] eqn:Ec; [|discriminate].
          injection Est as <-. apply nth_error_In in Ec.
          exact (case_valid _ _ _ Ep I Ec r0 R0 H0).
        - rewrite Forall_forall in HL. apply nth_error_In in Est. exact (HL _ Est r0 R0 H0).
        - destruct (hi s) as [ind|] eqn:Eh; [|discriminate]. injection Est as <-.
          apply (Hi ind eq_refl r0 R0); auto. unfold smaller in Bi. unfold is_smaller.
          destruct (ih_by ind) as [x|x|j].
          + destruct (nth_error inst x) as [t|] eqn:Ex; [|discriminate].
            unfold r0, fill. rewrite Ex. apply inside_size. auto.
          + destruct (nth_error inst x) as [t|] eqn:Ex; [|discriminate].
            apply andb_true_iff in Bi. destruct Bi as [L1 L2].
            apply (holds_ok _ _ _ _ Ht) in L1, L2. simpl in L1, L2.
            unfold r0, fill. rewrite Ex. lia.
          + destruct (nth_error (shyps (ih_st ind)) j) as [[p ts| | | |]|] eqn:Ej; try discriminate.
            destruct (nth_error evs j) as [[k| | |]|] eqn:Ev; try discriminate.
            destruct (nth_error (hyps s) k) as [[[] l']|] eqn:Ek; try discriminate.
            destruct (Forall2_nth _ _ _ Bh _ _ Ev) as (g & Eg & Hg).
            rewrite Ej in Eg. injection Eg as <-. simpl in Hg. rewrite Ek in Hg.
            apply eqb_true in Hg. subst l'. rewrite Forall_forall in Hh.
            specialize (Hh _ (nth_error_In _ _ Ek)). unfold hsat in Hh. simpl in Hh.
            destruct Hh as (n & Ln & Hn). exists p, ts, n. rewrite evals_sub in Hn. auto. }
      destruct C as (ws & Hws & Hgs). inversion T as [|? ? T1 _]; subst.
      refine (Ext ws _ _ Hws _ T1). clear - Hgs Bs Bk G.
      apply Forall_map. eapply Forall_impl; [|exact Hgs]. intros g Hg. unfold hsat, plain. simpl.
      apply sat_sub. eapply sat_ext; [|exact Hg]. intros x. symmetry. apply fill_ok; auto.
      eapply Forall2_length'; eauto.
    - (* Unfold *)
      destruct (nth_error (hyps s) i) as [[m [p ts| | | |]]|] eqn:Ei; try discriminate.
      destruct (nth_error (prels P) p) as [rl|] eqn:Ep; [|discriminate].
      destruct (rinput rl) eqn:I; [discriminate|].
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate] end.
      injection E as <-. rewrite forallb_forall in B.
      pose proof (nth_error_In _ _ Ei) as Hin. rewrite Forall_forall in Hh.
      specialize (Hh _ Hin). unfold hsat in Hh. simpl in Hh.
      destruct (unfold_mark _ _ _ _ _ Ep I Hh) as (c & Hc & r' & R1 & R2 & R3).
      specialize (B c Hc). apply andb_true_iff in B. destruct B as [L B].
      apply Nat.eqb_eq in L. unfold scoped in B. apply andb_true_iff in B.
      destruct B as [B1 B2]. rewrite forallb_forall in B1, B2.
      set (n := length (cvars c)) in *. set (k := length (ctx s)) in *.
      rewrite Forall_map, Forall_forall in T. specialize (T c Hc).
      destruct (closed_parts s Hcl) as (C1 & _). specialize (C1 _ Hin). simpl in C1.
      rewrite forallb_forall in C1.
      assert (New : forall y, below n y = true ->
                r' y = over r k (map r' (seq 0 n)) (k + y)).
      { intros y Hy. apply Nat.ltb_lt in Hy. rewrite over_new, nth_seq; auto. }
      refine (Ext (map r' (seq 0 n)) _ _ (values_of _ _ _ R1 eq_refl) _ T).
      apply Forall_app. split.
      + rewrite Forall_map, Forall_forall. intros [t hd] Hp. unfold hsat, plain, shift_t. simpl.
        rewrite eval_sub. simpl.
        rewrite <- (eval_agree _ r' _ hd (B1 _ (in_combine_r _ _ _ _ Hp)) New).
        rewrite <- (eval_agree _ r _ t (C1 _ (in_combine_l _ _ _ _ Hp)) (over_below r k _)).
        clear - Hp R2. revert ts Hp R2. induction (chead c) as [|u us IH]; intros [|w ts]; simpl;
          try tauto. intros [[= -> ->]|Hp] [= Q1 Q2]; auto. eapply IH; eauto.
      + rewrite Forall_map, Forall_forall. rewrite Forall_forall in R3. intros l Hl.
        specialize (R3 l Hl). specialize (B2 l Hl). unfold hsat, child in *. simpl in *.
        assert (Same : match m, shift k l with Plain, _ => Plain | _, LAtom _ _ => Below
                       | _, _ => Plain end =
                       match m, l with Plain, _ => Plain | _, LAtom _ _ => Below
                       | _, _ => Plain end) by (destruct m, l; auto).
        rewrite Same. apply sat_sub. simpl. eapply sat_agree; [exact B2|exact New|exact R3].
    - (* Cases *)
      destruct (nth_error (ctx s) x) as [[sh|]|] eqn:Ex; try discriminate.
      destruct (constructors P sh) as [cs|] eqn:Ec; [|discriminate]. injection E as <-.
      pose proof (G _ _ Ex) as Hx.
      assert (Q : exists c ss vs, r x = VCon c vs /\ In (c, ss) cs /\ haves vs ss).
      { inversion Hx as [z E1 E2|a v Hv E1 E2|c vs sh' cs' ss Hcs Hin Hvs E1 E2]; subst sh;
          try (simpl in Ec; discriminate).
        rewrite Hcs in Ec. injection Ec as <-. exists c, ss, vs. auto. }
      destruct Q as (c & ss & vs & Qx & Hin & Hv).
      rewrite Forall_map, Forall_forall in T. specialize (T _ Hin). simpl in T.
      refine (Ext vs _ _ Hv _ T). constructor; [|constructor]. unfold hsat, plain. simpl.
      rewrite <- over_below, Qx, map_map, <- (haves_length _ _ Hv).
      + simpl. rewrite read_back. auto.
      + apply Nat.ltb_lt, nth_error_Some. congruence.
    - (* Split *)
      destruct (lall (known s) l); [|discriminate]. injection E as <-.
      inversion T as [|? ? T1 T']; subst. inversion T' as [|? ? T2 _]; subst.
      destruct (classic (true_ r l)) as [Y|Y].
      + refine (Add _ _ T1). constructor; auto.
      + refine (Add _ _ T2). constructor; auto. apply neg_ok. auto.
    - (* Let *)
      destruct (eall (known s) e && eall (below (length (ctx s))) e) eqn:B; [|discriminate].
      injection E as <-. apply andb_true_iff in B. destruct B as [_ B].
      inversion T as [|? ? T1 _]; subst.
      refine (Ext [VInt (eeval r e)] _ _ _ _ T1); [repeat constructor|].
      constructor; [|constructor]. unfold hsat, plain. simpl.
      rewrite <- (eeval_agree _ r _ e B (over_below r _ _)).
      replace (length (ctx s)) with (length (ctx s) + 0) at 2 by lia. rewrite over_new. auto.
    - (* Note *)
      destruct (holds (hyps s) l ev) eqn:B; [|discriminate]. injection E as <-.
      inversion T as [|? ? T1 _]; subst. refine (Add _ _ T1). constructor; auto.
      eapply holds_ok; eauto.
    - (* Inject *)
      destruct (nth_error (hyps s) i) as [[m [| |[|?|c ts] [|?|d us]| |]]|] eqn:Ei; try discriminate.
      destruct (length ts =? length us); [|discriminate]. injection E as <-.
      inversion T as [|? ? T1 _]; subst. refine (Add _ _ T1).
      apply (hyp_true _ _ _ _ _ _ Hh) in Ei. simpl in Ei. injection Ei as _ Ei. clear - Ei.
      revert us Ei. induction ts as [|t ts IH]; intros [|u us]; simpl; try discriminate; auto.
      intros [= Q1 Q2]. constructor; auto.
    - (* Clash *)
      destruct (nth_error (hyps s) i) as [[m [| |a b| |]]|] eqn:Ei; try discriminate.
      destruct (apart a b) eqn:A; [|discriminate]. apply (hyp_true _ _ _ _ _ _ Hh) in Ei.
      exfalso. exact (apart_ok _ _ _ A Ei).
    - (* Subst *)
      destruct (nth_error (hyps s) i) as [[m [| |a b| |]]|] eqn:Ei; try discriminate.
      apply (hyp_true _ _ _ _ _ _ Hh) in Ei. simpl in Ei.
      assert (Q : eval r (if flip then b else a) = eval r (if flip then a else b))
        by (destruct flip; auto).
      destruct (if flip then b else a) as [x| |]; try discriminate.
      destruct (known s x && tall (known s) (if flip then a else b)) eqn:B; [|discriminate].
      injection E as <-. apply andb_true_iff in B. destruct B.
      inversion T as [|? ? T1 _]; subst. eapply Rep; eauto.
    - (* Replace *)
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate] end.
      injection E as <-. apply andb_true_iff in B. destruct B as [B B4].
      apply andb_true_iff in B. destruct B as [B B3]. apply andb_true_iff in B.
      destruct B as [B1 B2]. inversion T as [|? ? T1 _]; subst. eapply Rep; eauto.
      + simpl in B1. unfold known. destruct (nth_error (ctx s) x) as [[|]|]; auto.
      + pose proof (tshape_ok (ctx s) r (Var x) G SInt B1) as S1. pose proof (tshape_ok _ _ _ G _ B2) as S2.
        apply (holds_ok _ _ _ _ Ht) in B4. simpl in B4, S1.
        inversion S1 as [z1 Z1| |? ? ? ? ? Bad]; [|discriminate Bad]. simpl in S2.
        inversion S2 as [z2 Z2| |? ? ? ? ? Bad]; [|discriminate Bad].
        rewrite <- Z1, <- Z2 in *. simpl in B4. congruence.
    - (* Unequal *)
      destruct (nth_error (hyps s) i) as [[m [| | | |[] a b]]|] eqn:Ei; try discriminate.
      injection E as <-. apply (hyp_true _ _ _ _ _ _ Hh) in Ei. simpl in Ei.
      inversion T as [|? ? T1 T']; subst. inversion T' as [|? ? T2 _]; subst.
      destruct (Z.lt_total (eeval r a) (eeval r b)) as [L|[L|L]]; [|contradiction|].
      + refine (Add _ _ T1). constructor; [unfold hsat; simpl; lia|constructor].
      + refine (Add _ _ T2). constructor; [unfold hsat; simpl; lia|constructor].
    - (* Contradiction *)
      destruct (nth_error (hyps s) i) as [[m [p ts| | | |]]|] eqn:Ei; try discriminate.
      destruct (nth_error (hyps s) j) as [[m' [|q us| | |]]|] eqn:Ej; try discriminate.
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate] end.
      apply andb_true_iff in B. destruct B as [B1 B2]. apply Nat.eqb_eq in B1.
      apply eqb_true in B2. subst. apply (hyp_true _ _ _ _ _ _ Hh) in Ei, Ej. simpl in Ei, Ej.
      contradiction.
    - (* Irreflexive *)
      destruct (nth_error (hyps s) i) as [[m [| | |a b|]]|] eqn:Ei; try discriminate.
      destruct (eqb term_eq_dec a b) eqn:B; [|discriminate]. apply eqb_true in B. subst.
      apply (hyp_true _ _ _ _ _ _ Hh) in Ei. simpl in Ei. congruence.
    - (* Absurd *)
      destruct (is_absurd (map snd (hyps s)) c) eqn:B; [|discriminate].
      exfalso. eapply is_absurd_ok; eauto.
  Qed.
End Sound.
