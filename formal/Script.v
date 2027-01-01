(** Proofs written as scripts. A tactic names facts by what they say, never by a
    number, and leaves evidence to be found. It is translated to one step of the
    kernel, so a script cannot prove more than the kernel accepts. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax Model Arith Kernel Eval Soundness Main.
Open Scope nat_scope.

Inductive target := OnCase (p i : nat) | OnLaw (i : nat) | OnHypothesis.

Inductive tactic :=
| TDone (ws : list term)                (* the values that the goal asks for *)
| TUse (t : target) (inst : list term)
| TOpen (l : lit)                       (* which case gave this fact? *)
| TCases (x : nat)
| TSplit (l : lit)
| TLet (e : expr)
| THave (l : lit)
| TInject (l : lit) | TClash (l : lit)
| TSubst (l : lit) (flip : bool)
| TReplace (x : nat) (t : term)
| TUnequal (l : lit)
| TContradiction (p : nat) (ts : list term)
| TIrreflexive (l : lit)
| TAbsurd.

(** [Hole] is written [?]: a proof under construction. *)
Inductive script := Hole | Do (t : tactic) (branches : list script).

Definition rank m := match m with Plain => 0 | Upto => 1 | Below => 2 end.
Definition mark_eq_dec : forall a b : mark, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Fixpoint find_index {A} (f : A -> bool) (l : list A) : option nat :=
  match l with
  | [] => None
  | a :: l => if f a then Some 0 else option_map S (find_index f l)
  end.

Section Script.
  Variable P : program.
  Variable laws : list statement.
  (** The arithmetic solver. Nothing is assumed about it. *)
  Variable solve : list lit -> lit -> option (list cert).
  Variable refute : list lit -> option cert.

  (** A fact is found by what it says; the smallest derivation is preferred. *)
  Definition pick (hs : list hyp) (l : lit) : option nat :=
    let at_ m := find_index (fun h => eqb mark_eq_dec (fst h) m && eqb lit_eq_dec (snd h) l) hs in
    match at_ Below with
    | Some i => Some i
    | None => match at_ Upto with Some i => Some i | None => at_ Plain end
    end.
  Definition decide (hs : list hyp) (l : lit) : option evidence :=
    match pick hs l with
    | Some i => Some (EHyp i)
    | None =>
        if holds hs l ESame then Some ESame else
        if holds hs l EClash then Some EClash else
        option_map EArith (solve (map snd hs) l)
    end.
  Fixpoint decide_all hs (ls : list lit) : option (list evidence) :=
    match ls with
    | [] => Some []
    | l :: ls => match decide hs l, decide_all hs ls with
                 | Some e, Some es => Some (e :: es) | _, _ => None end
    end.

  Definition statement_of (s : sequent) (t : target) : option statement :=
    match t with
    | OnCase p i => match nth_error (prels P) p with
                    | Some r => if rinput r then None else
                        option_map (case_statement p) (nth_error (rclauses r) i)
                    | None => None end
    | OnLaw i => nth_error laws i
    | OnHypothesis => option_map ih_st (hi s)
    end.
  Definition source_of (s : sequent) (t : target) (inst : list term) : option source :=
    match t with
    | OnCase p i => Some (SCase p i)
    | OnLaw i => Some (SLaw i)
    | OnHypothesis =>
        match hi s with
        | Some i =>
            match ih_by i with
            | MInt x =>
                match nth_error inst x with
                | Some t =>
                    match decide (hyps s) (LCmp Le (ETerm (Int 0)) (ETerm t)),
                          decide (hyps s) (LCmp Lt (ETerm t) (ETerm (ih_bound i))) with
                    | Some a, Some b => Some (SInd a b) | _, _ => None end
                | None => None end
            | _ => Some (SInd ESame ESame) end
        | None => None end
    end.
  Definition witness (s : sequent) (ws : list term) (x : nat) : term :=
    if x <? ex0 s then Var x else
    match nth_error ws (x - ex0 s) with Some t => t | None => Var x end.

  Definition compile (s : sequent) (t : tactic) : option step :=
    let hs := hyps s in
    match t with
    | TDone ws => option_map (Exact ws) (decide_all hs (map (lsub (witness s ws)) (goals s)))
    | TUse t inst =>
        match statement_of s t, source_of s t inst with
        | Some st, Some src =>
            option_map (Use src inst)
              (decide_all hs (map (lsub (fill inst (length (ctx s)))) (shyps st)))
        | _, _ => None end
    | TOpen l => option_map Unfold (pick hs l)
    | TCases x => Some (Cases x)
    | TSplit l => Some (Split l)
    | TLet e => Some (Let e)
    | THave l => option_map (Note l) (decide hs l)
    | TInject l => option_map Inject (pick hs l)
    | TClash l => option_map Clash (pick hs l)
    | TSubst l flip => option_map (fun i => Subst i flip) (pick hs l)
    | TReplace x t => option_map (Replace x t) (decide hs (LCmp Eq (ETerm (Var x)) (ETerm t)))
    | TUnequal l => option_map Unequal (pick hs l)
    | TContradiction p ts =>
        match pick hs (LAtom p ts), pick hs (LNo p ts) with
        | Some i, Some j => Some (Contradiction i j) | _, _ => None end
    | TIrreflexive l => option_map Irreflexive (pick hs l)
    | TAbsurd => option_map Absurd (refute (map snd hs))
    end.

  (** What remains to be proved, one sequent for each [?]. [None] is an error. *)
  Fixpoint remaining (s : sequent) (sc : script) {struct sc} : option (list sequent) :=
    match sc with
    | Hole => Some [s]
    | Do t branches =>
        match compile s t with
        | Some a =>
            match with_laws P laws s a with
            | Some todo =>
                (fix go todo bs {struct bs} :=
                   match todo, bs with
                   | [], [] => Some []
                   | s :: todo, b :: bs =>
                       match remaining s b, go todo bs with
                       | Some a, Some b => Some (a ++ b) | _, _ => None end
                   | _, _ => None end) todo branches
            | None => None end
        | None => None end
    end.
  Definition provable s := exists p, check P laws s p = true.

  (** ** What is shown is enough: closing each [?] closes the proof. *)
  Theorem enough : forall sc s left, remaining s sc = Some left ->
    (forall g, In g left -> provable g) -> provable s.
  Proof.
    fix go 1. intros [|t bs] s left; simpl.
    - intros [= <-] H. apply H. simpl. auto.
    - destruct (compile s t) as [a|]; [|discriminate].
      destruct (with_laws P laws s a) as [todo|] eqn:E; [|discriminate]. intros H HL.
      assert (Q : exists ps, (fix go (todo : list sequent) (ps : list proof) {struct ps} : bool :=
                 match todo, ps with
                 | [], [] => true
                 | s :: todo, p :: ps => check P laws s p && go todo ps
                 | _, _ => false end) todo ps = true).
      { clear E. revert todo left H HL. induction bs as [|b bs IH]; intros [|g todo] left H HL;
          try discriminate; [exists []; auto|].
        destruct (remaining g b) as [l1|] eqn:E1; [|discriminate].
        match type of H with match ?x with _ => _ end = _ => destruct x as [l2|] eqn:E2; [|discriminate] end.
        injection H as <-.
        destruct (go b g l1 E1) as [p Hp]; [intros; apply HL, in_or_app; auto|].
        destruct (IH todo l2 E2) as [ps Hps]; [intros; apply HL, in_or_app; auto|].
        exists (p :: ps). rewrite Hp, Hps. auto. }
      destruct Q as [ps Hps]. exists (Node a ps). simpl. rewrite E. exact Hps.
  Qed.

  (** A finished script proves a law, however wrong the solver is. *)
  Theorem script_ok W D N st m sc : model P W D N -> Forall (valid P D N) laws ->
    match m with Some (MData x) | Some (MInt x) => x < length (svars st) | _ => True end ->
    remaining (start st m) sc = Some [] -> valid P D N st.
  Proof.
    intros HN HL Hm H. destruct (enough _ _ _ H) as [p Hp]; [simpl; tauto|].
    apply (prove_ok P W D N HN laws st m p HL). unfold prove. rewrite Hp, andb_true_r.
    destruct m as [[x|x|j]|]; auto; apply Nat.ltb_lt; auto.
  Qed.

  (** ** Finding facts *)
  Lemma find_index_some {A} (f : A -> bool) l i :
    find_index f l = Some i -> exists a, nth_error l i = Some a /\ f a = true.
  Proof.
    revert i. induction l as [|a l IH]; simpl; [discriminate|]. intros i.
    destruct (f a) eqn:E; [intros [= <-]; simpl; eauto|].
    destruct (find_index f l); [|discriminate]. intros [= <-]. simpl. auto.
  Qed.
  Lemma find_index_in {A} (f : A -> bool) l a :
    In a l -> f a = true -> exists i, find_index f l = Some i.
  Proof.
    induction l as [|b l IH]; simpl; [tauto|]. intros [->|H] F.
    - rewrite F. eauto.
    - destruct (f b); eauto. destruct (IH H F) as [i ->]. simpl. eauto.
  Qed.
  Lemma eqb_refl {A} (dec : forall a b : A, {a = b} + {a <> b}) a : eqb dec a a = true.
  Proof. unfold eqb. destruct (dec a a); auto. Qed.
  Lemma pick_some hs l i : pick hs l = Some i -> exists m, nth_error hs i = Some (m, l).
  Proof.
    unfold pick. intros H.
    assert (Q : exists m, find_index (fun h : hyp =>
              eqb mark_eq_dec (fst h) m && eqb lit_eq_dec (snd h) l) hs = Some i).
    { repeat match type of H with match ?x with _ => _ end = _ => destruct x eqn:? end; eauto;
        injection H as <-; eauto. }
    destruct Q as [m Q]. apply find_index_some in Q. destruct Q as ([m' l'] & E & F).
    apply andb_true_iff in F. destruct F as [_ F]. apply eqb_true in F. simpl in F. subst. eauto.
  Qed.
  Lemma pick_best hs l m : In (m, l) hs ->
    exists i m', pick hs l = Some i /\ nth_error hs i = Some (m', l) /\ rank m <= rank m'.
  Proof.
    intros H. unfold pick.
    assert (S : forall m0 i, find_index (fun h : hyp =>
              eqb mark_eq_dec (fst h) m0 && eqb lit_eq_dec (snd h) l) hs = Some i ->
              nth_error hs i = Some (m0, l)).
    { intros m0 i Q. apply find_index_some in Q. destruct Q as ([m' l'] & E & F).
      apply andb_true_iff in F. destruct F as [F1 F2]. apply eqb_true in F1, F2. simpl in *.
      congruence. }
    destruct (find_index_in (fun h : hyp =>
              eqb mark_eq_dec (fst h) m && eqb lit_eq_dec (snd h) l) hs (m, l) H) as [i Hi];
      [simpl; rewrite !eqb_refl; auto|].
    repeat match goal with |- context [match find_index ?f ?h with _ => _ end] =>
      destruct (find_index f h) eqn:? end;
      destruct m; try congruence;
      match goal with
      | E : find_index _ hs = Some ?j |- exists i m', Some ?j = Some i /\ _ =>
          exists j; eexists; split; [reflexivity|split; [apply S; exact E|simpl; lia]]
      | _ => exists i, Plain; split; [exact Hi|split; [apply S; exact Hi|simpl; lia]]
      end.
  Qed.

  (** ** More facts *)
  Definition better (hs hs' : list hyp) : Prop :=
    forall m l, In (m, l) hs -> exists m', In (m', l) hs' /\ rank m <= rank m'.

  Lemma better_incl hs hs' : better hs hs' -> incl (map snd hs) (map snd hs').
  Proof.
    intros B l H. apply in_map_iff in H. destruct H as ([m l'] & <- & H).
    destruct (B _ _ H) as (m' & H' & _). apply (in_map snd) in H'. exact H'.
  Qed.

  (** A certificate stays correct when facts are added or moved. *)
  Definition moved_used (g : nat -> nat) (u : used) : used :=
    match u with UHyp i => UHyp (g i) | u => u end.
  Definition moved_part (g : nat -> nat) (p : part) : part :=
    {| product := map (moved_used g) (product p); by_ := by_ p |}.
  Definition moved_split (g : nat -> nat) (s : split) : split :=
    match s with SInteger p => SInteger p | SUnequal i => SUnequal (g i) end.
  Fixpoint moved (g : nat -> nat) (c : cert) : cert :=
    match c with
    | End => End
    | Line ps c => Line (map (moved_part g) ps) (moved g c)
    | Either s l h => Either (moved_split g s) (moved g l) (moved g h)
    end.
  Lemma get_moved L L' g : (forall i l, nth_error L i = Some l -> nth_error L' (g i) = Some l) ->
    forall ls us cs, get L ls us = Some cs -> get L' ls (map (moved_used g) us) = Some cs.
  Proof.
    intros G ls. induction us as [|u us IH]; simpl; auto. intros cs.
    destruct (said L ls u) as [c|] eqn:K; [|discriminate].
    assert (K' : said L' ls (moved_used g u) = Some c).
    { destruct u as [i|i|p]; simpl in *; auto.
      destruct (nth_error L i) as [l|] eqn:E; [|discriminate]. rewrite (G _ _ E). auto. }
    rewrite K'. destruct (get L ls us); [|discriminate]. rewrite (IH _ eq_refl). auto.
  Qed.
  Lemma total_moved L L' g ls ps c :
    (forall i l, nth_error L i = Some l -> nth_error L' (g i) = Some l) ->
    total L ls ps = Some c ->
    total L' ls (map (moved_part g) ps) = Some c.
  Proof.
    intros G. revert c. induction ps as [|q ps IH]; simpl; auto. intros c.
    destruct (part_constr L ls q) as [a|] eqn:Pq; [|discriminate].
    destruct (total L ls ps); [|discriminate]. rewrite (IH _ eq_refl).
    assert (Q : part_constr L' ls (moved_part g q) = Some a); [|rewrite Q; auto].
    unfold part_constr, moved_part in *. simpl. destruct (product q) as [|u us] eqn:Ei; [discriminate|].
    destruct (get L ls (u :: us)) as [cs|] eqn:E; [|discriminate].
    apply (get_moved L L' g G) in E. simpl map in *. rewrite E. auto.
  Qed.
  Lemma sides_moved L L' g s x : (forall i l, nth_error L i = Some l -> nth_error L' (g i) = Some l) ->
    sides L s = Some x -> sides L' (moved_split g s) = Some x.
  Proof.
    intros G. destruct s as [p|i]; cbn [sides moved_split]; auto.
    destruct (nth_error L i) as [l|] eqn:E; [|discriminate]. rewrite (G _ _ E). auto.
  Qed.
  Lemma absurd_moved L L' g c :
    (forall i l, nth_error L i = Some l -> nth_error L' (g i) = Some l) ->
    is_absurd L c = true -> is_absurd L' (moved g c) = true.
  Proof.
    intros G. unfold is_absurd. generalize (@nil constr) as ls.
    induction c as [|ps c IH|s l IHl h IHh]; cbn [refutes moved]; auto; intros ls.
    - destruct (total L ls ps) as [l|] eqn:T; [|discriminate].
      rewrite (total_moved _ _ _ _ _ _ G T). auto.
    - destruct (sides L s) as [[x y]|] eqn:S; [|discriminate].
      rewrite (sides_moved _ _ _ _ _ G S). intros Q. apply andb_true_iff in Q.
      destruct Q as [Q1 Q2]. apply andb_true_iff. auto.
  Qed.
  Definition mover (L L' : list lit) (i : nat) : nat :=
    match nth_error L i with
    | Some l => match find_index (eqb lit_eq_dec l) L' with Some j => j | None => 0 end
    | None => 0 end.
  Lemma mover_ok L L' : incl L L' ->
    forall i l, nth_error L i = Some l -> nth_error L' (mover L L' i) = Some l.
  Proof.
    intros I i l E. unfold mover. rewrite E.
    destruct (find_index_in (eqb lit_eq_dec l) L' l) as [j Hj];
      [apply I; eapply nth_error_In; eauto|apply eqb_refl|]. rewrite Hj.
    apply find_index_some in Hj. destruct Hj as (l' & E' & F). apply eqb_true in F. congruence.
  Qed.
  Lemma absurd_more L L' c : incl L L' -> is_absurd L c = true ->
    exists c', is_absurd L' c' = true.
  Proof. intros I H. eexists. eapply absurd_moved; [apply mover_ok; exact I|exact H]. Qed.
  Lemma arith_more hs hs' l cs : better hs hs' -> holds hs l (EArith cs) = true ->
    exists cs', holds hs' l (EArith cs') = true.
  Proof.
    intros B H. destruct l as [| | | |o a b]; try discriminate. simpl in *.
    apply better_incl in B.
    revert cs H. induction (opposites o) as [|o' os IH]; intros [|c cs]; simpl; try discriminate.
    - exists []. auto.
    - intros H. apply andb_true_iff in H. destruct H as [H1 H2].
      destruct (IH _ H2) as [cs' H'].
      assert (I : incl (LCmp o' a b :: map snd hs) (LCmp o' a b :: map snd hs'))
        by (intros x [<-|Hx]; simpl; auto).
      destruct (absurd_more _ _ _ I H1) as [c' Hc]. exists (c' :: cs'). simpl. rewrite Hc. auto.
  Qed.

  (** ** Scripts resist new facts, and reach whatever the kernel accepts. Here the
      solver must be complete: it finds a certificate when there is one. *)
  Hypothesis solve_all : forall hs l cs, holds hs l (EArith cs) = true ->
    exists cs', solve (map snd hs) l = Some cs' /\ holds hs l (EArith cs') = true.
  Hypothesis refute_all : forall ls c, is_absurd ls c = true ->
    exists c', refute ls = Some c' /\ is_absurd ls c' = true.

  Definition is_below (hs : list hyp) (e : evidence) : bool :=
    match e with
    | EHyp k => match nth_error hs k with Some (Below, _) => true | _ => false end
    | _ => false end.

  Lemma decide_more hs hs' l ev : better hs hs' -> holds hs l ev = true ->
    exists ev', decide hs' l = Some ev' /\ holds hs' l ev' = true /\
                (is_below hs ev = true -> is_below hs' ev' = true).
  Proof.
    intros B H. unfold decide.
    assert (Found : forall m, In (m, l) hs' -> exists i m', pick hs' l = Some i /\
              nth_error hs' i = Some (m', l) /\ rank m <= rank m' /\ holds hs' l (EHyp i) = true).
    { intros m Hm. destruct (pick_best _ _ _ Hm) as (i & m' & E1 & E2 & E3).
      exists i, m'. repeat split; auto. simpl. rewrite E2. apply eqb_refl. }
    destruct (pick hs' l) as [i|] eqn:Pi.
    { destruct (pick_some _ _ _ Pi) as [m0 Hm0].
      exists (EHyp i). split; auto. split; [simpl; rewrite Hm0; apply eqb_refl|].
      destruct ev as [k| | |]; simpl; try discriminate.
      simpl in H. destruct (nth_error hs k) as [[m l']|] eqn:Ek; [|discriminate].
      apply eqb_true in H. subst l'. apply nth_error_In in Ek. destruct m; try discriminate.
      intros _. destruct (B _ _ Ek) as (m' & Hm' & R).
      destruct (Found _ Hm') as (i' & m2 & E1 & E2 & R' & _). injection E1 as <-.
      rewrite E2. destruct m', m2; simpl in *; auto; lia. }
    destruct ev as [k| | |cs].
    - exfalso. simpl in H. destruct (nth_error hs k) as [[m l']|] eqn:Ek; [|discriminate].
      apply eqb_true in H. subst l'. apply nth_error_In in Ek.
      destruct (B _ _ Ek) as (m' & Hm' & _). destruct (Found _ Hm') as (i & ? & E & _).
      discriminate.
    - assert (S : holds hs' l ESame = true) by exact H. rewrite S.
      exists ESame. split; [reflexivity|split; [exact S|discriminate]].
    - assert (C : holds hs' l EClash = true) by exact H.
      destruct (holds hs' l ESame) eqn:E.
      + exists ESame. split; [reflexivity|split; [exact E|discriminate]].
      + rewrite C. exists EClash. split; [reflexivity|split; [exact C|discriminate]].
    - destruct l; try discriminate.
      destruct (arith_more _ _ _ _ B H) as [cs1 H1].
      destruct (solve_all _ _ _ H1) as (cs2 & E & H2).
      change (holds hs' (LCmp o a b) ESame) with false.
      change (holds hs' (LCmp o a b) EClash) with false. rewrite E.
      exists (EArith cs2). split; [reflexivity|split; [exact H2|discriminate]].
  Qed.
  Lemma decide_all_more hs hs' f ls evs : better hs hs' ->
    forallb2 (fun l ev => holds hs (lsub f l) ev) ls evs = true ->
    exists evs', decide_all hs' (map (lsub f) ls) = Some evs' /\
      forallb2 (fun l ev => holds hs' (lsub f l) ev) ls evs' = true /\
      forall j e, nth_error evs j = Some e -> is_below hs e = true ->
        exists e', nth_error evs' j = Some e' /\ is_below hs' e' = true.
  Proof.
    intros B. revert evs. induction ls as [|l ls IH]; intros [|ev evs]; simpl; try discriminate.
    - exists []. repeat split; auto. intros [|j]; discriminate.
    - intros H. apply andb_true_iff in H. destruct H as [H1 H2].
      destruct (decide_more _ _ _ _ B H1) as (e' & E1 & E2 & E3).
      destruct (IH _ H2) as (es' & F1 & F2 & F3). exists (e' :: es').
      rewrite E1, F1. simpl. rewrite E2, F2. repeat split; auto.
      intros [|j] e; simpl; [intros [= <-]; eauto|eauto].
  Qed.

  (** [s'] is [s] with more facts. *)
  Record more (s s' : sequent) : Prop :=
    { m_ctx : ctx s' = ctx s; m_ex0 : ex0 s' = ex0 s; m_exs : exs s' = exs s;
      m_goals : goals s' = goals s; m_hi : hi s' = hi s; m_hyps : better (hyps s) (hyps s');
      m_closed : forall h, In h (hyps s') -> lall (below (length (ctx s))) (snd h) = true }.

  Lemma closed_iff s : closed s = true <->
    (forall h, In h (hyps s) -> lall (below (length (ctx s))) (snd h) = true) /\
    forallb (lall (below (length (ctx s)))) (goals s) = true /\
    match hi s with Some i => tall (below (length (ctx s))) (ih_bound i) | None => true end = true.
  Proof. unfold closed. rewrite !andb_true_iff, forallb_forall. tauto. Qed.
  Lemma more_refl s : closed s = true -> more s s.
  Proof.
    intros H. apply closed_iff in H. destruct H as [H _].
    constructor; auto. intros m l I. eauto.
  Qed.
  Lemma more_closed s s' : more s s' -> closed s = true -> closed s' = true.
  Proof.
    intros [E1 E2 E3 E4 E5 _ C] H. apply closed_iff in H. destruct H as (_ & H2 & H3).
    apply closed_iff. rewrite E1, E4, E5. auto.
  Qed.
  Lemma below_more k n x : below k x = true -> below (k + n) x = true.
  Proof. unfold below. rewrite !Nat.ltb_lt. lia. Qed.
  Lemma tall_weak (p q : nat -> bool) t : (forall x, p x = true -> q x = true) ->
    tall p t = true -> tall q t = true.
  Proof.
    intros I. induction t as [x|z|c ts IH] using term_ind'; simpl; auto.
    rewrite !forallb_forall. rewrite Forall_forall in IH. auto.
  Qed.
  Lemma lall_weak (p q : nat -> bool) l : (forall x, p x = true -> q x = true) ->
    lall p l = true -> lall q l = true.
  Proof.
    intros I. assert (E : forall e, eall p e = true -> eall q e = true).
    { induction e; simpl; rewrite ?andb_true_iff; intuition eauto using tall_weak. }
    destruct l; simpl; rewrite ?andb_true_iff, ?forallb_forall; intuition eauto using tall_weak.
  Qed.
  Lemma tall_sub (p q : nat -> bool) f t : (forall x, p x = true -> tall q (f x) = true) ->
    tall p t = true -> tall q (tsub f t) = true.
  Proof.
    intros I. induction t as [x|z|c ts IH] using term_ind'; simpl; auto.
    rewrite !forallb_forall. rewrite Forall_forall in IH. intros H t Ht.
    apply in_map_iff in Ht. destruct Ht as (u & <- & Hu). auto.
  Qed.
  Lemma lall_sub (p q : nat -> bool) f l : (forall x, p x = true -> tall q (f x) = true) ->
    lall p l = true -> lall q (lsub f l) = true.
  Proof.
    intros I. assert (T : forall t, tall p t = true -> tall q (tsub f t) = true)
      by (intros; eapply tall_sub; eauto).
    assert (E : forall e, eall p e = true -> eall q (esub f e) = true).
    { induction e; simpl; rewrite ?andb_true_iff; intuition auto. }
    destruct l; simpl; rewrite ?andb_true_iff, ?forallb_forall; intuition auto;
      apply in_map_iff in H0; destruct H0 as (u & <- & Hu); auto.
  Qed.

  Definition stronger (a b : hyp) : Prop := snd b = snd a /\ rank (fst a) <= rank (fst b).
  Lemma extend_more s s' ss new new' : more s s' -> Forall2 stronger new new' ->
    closed (extend s ss new) = true -> more (extend s ss new) (extend s' ss new').
  Proof.
    intros [E1 E2 E3 E4 E5 B C] F H. apply closed_iff in H. destruct H as (H & _). simpl in H.
    constructor; simpl; auto; try congruence.
    - intros m l I. apply in_app_or in I. destruct I as [I|I].
      + destruct (B _ _ I) as (m' & I' & R). exists m'. split; auto. apply in_or_app. auto.
      + clear - F I. induction F as [|[m1 l1] [m2 l2] n n' [Q1 Q2] _ IH]; simpl in *; [tauto|].
        destruct I as [[= -> ->]|I].
        * subst. exists m2. split; auto. apply in_or_app. simpl. auto.
        * destruct (IH I) as (m' & I' & R). exists m'. split; auto.
          apply in_app_or in I'. apply in_or_app. simpl. tauto.
    - intros h I. apply in_app_or in I. destruct I as [I|I].
      + rewrite app_length. eapply lall_weak; [|apply C; exact I]. intros. apply below_more. auto.
      + assert (Q : exists h0, In h0 new /\ snd h = snd h0).
        { clear - F I. induction F as [|a b n n' [Q _] _ IH]; simpl in *; [tauto|].
          destruct I as [<-|I]; [eauto|]. destruct (IH I) as (h0 & ? & ?). eauto. }
        destruct Q as (h0 & I0 & ->). apply H. apply in_or_app. auto.
  Qed.
  Lemma same_new new : Forall2 stronger new new.
  Proof. induction new; constructor; auto. split; auto. Qed.
  Lemma known_below s x : known s x = true -> below (length (ctx s)) x = true.
  Proof.
    unfold known, below. destruct (nth_error (ctx s) x) eqn:E; [|discriminate]. intros _.
    apply Nat.ltb_lt, nth_error_Some. congruence.
  Qed.
  Lemma replace_more s s' x t : more s s' -> tall (known s) t = true ->
    more (replace s x t) (replace s' x t).
  Proof.
    intros [E1 E2 E3 E4 E5 B C] Kt. constructor; simpl; auto; try congruence.
    - rewrite E5. auto.
    - intros m l I. apply in_map_iff in I. destruct I as ([m0 l0] & [= <- <-] & I).
      destruct (B _ _ I) as (m' & I' & R). exists m'. split; auto.
      apply in_map_iff. exists (m', l0). auto.
    - intros h I. apply in_map_iff in I. destruct I as ([m0 l0] & <- & I). simpl.
      eapply lall_sub; [|exact (C _ I)]. intros y Hy. simpl. destruct (y =? x); [|exact Hy].
      eapply tall_weak; [|exact Kt]. intros. apply known_below. auto.
  Qed.

  (** Which step a tactic stands for, whatever the evidence. *)
  Definition cites (s : sequent) (i : nat) (l : lit) := exists m, nth_error (hyps s) i = Some (m, l).
  Definition same_target (t : target) (src : source) :=
    match t, src with
    | OnCase p i, SCase q j => p = q /\ i = j
    | OnLaw i, SLaw j => i = j
    | OnHypothesis, SInd _ _ => True
    | _, _ => False end.
  Definition describes (s : sequent) (t : tactic) (a : step) : Prop :=
    match t, a with
    | TDone ws, Exact ws' _ => ws = ws'
    | TUse t inst, Use src inst' _ => inst = inst' /\ same_target t src
    | TOpen l, Unfold i | TInject l, Inject i | TClash l, Clash i
    | TUnequal l, Unequal i | TIrreflexive l, Irreflexive i => cites s i l
    | TCases x, Cases y => x = y
    | TSplit l, Split l' | THave l, Note l' _ => l = l'
    | TLet e, Let e' => e = e'
    | TSubst l flip, Subst i flip' => flip = flip' /\ cites s i l
    | TReplace x t, Replace y u _ => x = y /\ t = u
    | TContradiction p ts, Contradiction i j => cites s i (LAtom p ts) /\ cites s j (LNo p ts)
    | TAbsurd, Absurd _ => True
    | _, _ => False
    end.

  Lemma compile_describes s t a : compile s t = Some a -> describes s t a.
  Proof.
    destruct t; simpl; intros H;
      try (injection H as <-; reflexivity);
      try (match type of H with option_map _ ?x = _ => destruct x eqn:E; [|discriminate] end;
           injection H as <-; simpl;
           first [exact I | reflexivity | exact (pick_some _ _ _ E)
                 | split; [reflexivity|]; first [reflexivity | exact (pick_some _ _ _ E)]]).
    - destruct (statement_of s t); [|discriminate].
      destruct (source_of s t inst) as [src|] eqn:Es; [|discriminate].
      match type of H with option_map _ ?x = _ => destruct x eqn:E; [|discriminate] end.
      injection H as <-. split; auto. destruct t; simpl in *; try (injection Es as <-; auto).
      destruct (hi s) as [i|]; [|discriminate]. destruct (ih_by i); try (injection Es as <-; exact I).
      repeat match type of Es with match ?x with _ => _ end = _ => destruct x; [|discriminate] end.
      injection Es as <-. exact I.
    - destruct (pick (hyps s) (LAtom p ts)) eqn:E1; [|discriminate].
      destruct (pick (hyps s) (LNo p ts)) eqn:E2; [|discriminate].
      injection H as <-. simpl. split; eapply pick_some; eauto.
  Qed.
  Lemma step_described s a todo : with_laws P laws s a = Some todo -> exists t, describes s t a.
  Proof.
    unfold with_laws. destruct (closed s); [simpl|discriminate].
    destruct a as [ws evs|src inst evs|i|x|l|e|l ev|i|i|i flip|x t ev|i|i j|i|c]; intros H.
    1: exists (TDone ws); reflexivity.
    1: { exists (TUse match src with SCase p i => OnCase p i | SLaw i => OnLaw i
                                | SInd _ _ => OnHypothesis end inst). destruct src; simpl; auto. }
    2: exists (TCases x); reflexivity.
    2: exists (TSplit l); reflexivity.
    2: exists (TLet e); reflexivity.
    2: exists (THave l); reflexivity.
    5: exists (TReplace x t); split; reflexivity.
    8: exists TAbsurd; exact I.
    all: destruct (nth_error (hyps s) i) as [[m l]|] eqn:E; [|discriminate].
    - exists (TOpen l). exists m. exact E.
    - exists (TInject l). exists m. exact E.
    - exists (TClash l). exists m. exact E.
    - exists (TSubst l flip). split; auto. exists m. exact E.
    - exists (TUnequal l). exists m. exact E.
    - destruct l; try discriminate.
      destruct (nth_error (hyps s) j) as [[m' [|q us| | |]]|] eqn:E'; try discriminate.
      destruct ((p =? q) && eqb (list_eq_dec term_eq_dec) ts us) eqn:Q; [|discriminate].
      apply andb_true_iff in Q. destruct Q as [Q1 Q2]. apply Nat.eqb_eq in Q1.
      apply eqb_true in Q2. subst. exists (TContradiction q us). split; eexists; eauto.
    - exists (TIrreflexive l). exists m. exact E.
  Qed.

  Lemma cite_more s s' i l : more s s' -> cites s i l ->
    exists j m m', pick (hyps s') l = Some j /\ nth_error (hyps s') j = Some (m', l) /\
      nth_error (hyps s) i = Some (m, l) /\ rank m <= rank m'.
  Proof.
    intros M [m E]. destruct (m_hyps _ _ M _ _ (nth_error_In _ _ E)) as (m' & I & R).
    destruct (pick_best _ _ _ I) as (j & m2 & E1 & E2 & R'). exists j, m, m2.
    repeat split; auto. lia.
  Qed.

  Definition all_closed (l : list sequent) := Forall (fun s => closed s = true) l.

  (** The same tactic does the same thing with more facts. *)
  Lemma tactic_more s s' t a todo : more s s' -> describes s t a ->
    with_laws P laws s a = Some todo -> all_closed todo ->
    exists a' todo', compile s' t = Some a' /\ with_laws P laws s' a' = Some todo' /\
                     Forall2 more todo todo'.
  Proof.
    intros M De E Cl.
    assert (Hc : closed s = true) by (unfold with_laws in E; destruct (closed s); auto; discriminate).
    pose proof (more_closed _ _ M Hc) as Hc'.
    unfold with_laws in *. rewrite Hc in E. rewrite Hc'. simpl in E |- *.
    pose proof (m_hyps _ _ M) as B.
    assert (Kn : forall x, known s' x = known s x) by (intros; unfold known; rewrite (m_ctx _ _ M); auto).
    assert (Knt : forall u, tall (known s') u = tall (known s) u).
    { intros u. apply eq_true_iff_eq. split; apply tall_weak; intros x; rewrite Kn; auto. }
    assert (Knl : forall l, lall (known s') l = lall (known s) l).
    { intros u. apply eq_true_iff_eq. split; apply lall_weak; intros x; rewrite Kn; auto. }
    assert (Ext1 : forall ss new, all_closed [extend s ss new] ->
              Forall2 more [extend s ss new] [extend s' ss new]).
    { intros ss new H. constructor; [|constructor]. apply extend_more; auto using same_new.
      exact (Forall_inv H). }
    destruct t, a; simpl in De; try contradiction.
    - (* done *)
      subst ws0. match type of E with (if ?b then _ else _) = _ => destruct b eqn:Q; [|discriminate] end.
      apply andb_true_iff in Q. destruct Q as [Q1 Q2]. injection E as <-.
      destruct (decide_all_more _ _ _ _ _ B Q2) as (evs' & F1 & F2 & _).
      exists (Exact ws evs'), []. unfold compile. rewrite (m_goals _ _ M).
      unfold witness. rewrite (m_ex0 _ _ M). rewrite F1. split; auto.
      rewrite (m_ctx _ _ M), (m_exs _ _ M). rewrite Q1, F2. auto.
    - (* use *)
      destruct De as [<- Tg].
      match type of E with match ?o with _ => _ end = _ => destruct o as [st|] eqn:Est; [|discriminate] end.
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:Q; [|discriminate] end.
      injection E as <-. apply andb_true_iff in Q. destruct Q as [Q Qh].
      apply andb_true_iff in Q. destruct Q as [Q Qk]. apply andb_true_iff in Q.
      destruct Q as [Qi Qs].
      destruct (decide_all_more _ _ _ _ _ B Qh) as (evs' & F1 & F2 & F3).
      assert (St : statement_of s' t = Some st).
      { destruct t, s0; simpl in Tg; try contradiction; simpl in Est |- *.
        - destruct Tg; subst. auto.
        - subst. auto.
        - rewrite (m_hi _ _ M). auto. }
      assert (Src : exists src', source_of s' t inst = Some src' /\ same_target t src' /\
                match src', hi s' with
                | SInd low high, Some i => smaller (hyps s') i inst evs' low high
                | SInd _ _, None => false | _, _ => true end = true).
      { destruct t, s0; simpl in Tg; try contradiction; simpl.
        - eexists; repeat split; auto.
        - eexists; repeat split; auto.
        - rewrite (m_hi _ _ M). destruct (hi s) as [i|]; [|discriminate]. unfold smaller in *.
          destruct (ih_by i) as [x|x|j] eqn:Ib.
          + exists (SInd ESame ESame); split; [reflexivity|split; [exact I|exact Qi]].
          + destruct (nth_error inst x) as [u|]; [|discriminate].
            apply andb_true_iff in Qi. destruct Qi as [L1 L2].
            destruct (decide_more _ _ _ _ B L1) as (e1 & D1 & H1 & _).
            destruct (decide_more _ _ _ _ B L2) as (e2 & D2 & H2 & _).
            rewrite D1, D2. exists (SInd e1 e2).
            split; [reflexivity|split; [exact I|rewrite H1, H2; reflexivity]].
          + exists (SInd ESame ESame); split; [reflexivity|split; [exact I|]].
            destruct (nth_error (shyps (ih_st i)) j) as [[p ts| | | |]|]; try discriminate.
            destruct (nth_error evs j) as [[k| | |]|] eqn:Ej; try discriminate.
            destruct (F3 j _ Ej) as (e' & E' & B'); [exact Qi|]. rewrite E'.
            unfold is_below in B'. destruct e'; try discriminate. exact B'. }
      destruct Src as (src' & S1 & S2 & S3).
      exists (Use src' inst evs'), [extend s' (sexs st) (map (fun g =>
        plain (lsub (fill inst (length (ctx s))) g)) (sgoals st))].
      unfold compile. rewrite St, S1, (m_ctx _ _ M), F1. split; auto. split; [|apply Ext1; exact Cl].
      assert (St' : match src' with
                    | SCase p i => match nth_error (prels P) p with
                        | Some r => if rinput r then None else
                            option_map (case_statement p) (nth_error (rclauses r) i)
                        | None => None end
                    | SLaw i => nth_error laws i
                    | SInd _ _ => option_map ih_st (hi s') end = Some st).
      { destruct t, src'; simpl in S2; try contradiction; simpl in St; auto.
        - destruct S2; subst. auto.
        - subst. auto. }
      rewrite St', S3, Qs, Qk, F2. auto.
    - (* open *)
      destruct (cite_more _ _ _ _ M De) as (j & m & m' & E1 & E2 & E3 & R).
      exists (Unfold j). unfold compile. rewrite E1. rewrite E2. rewrite E3 in E.
      destruct l as [p ts| | | |]; try discriminate.
      destruct (nth_error (prels P) p) as [rl|]; [|discriminate].
      destruct (rinput rl); [discriminate|].
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:Q; [|discriminate] end.
      injection E as <-. eexists. split; auto. split; [reflexivity|].
      rewrite (m_ctx _ _ M). clear Q E1 E2 E3 De.
      induction (rclauses rl) as [|c cs IH]; simpl; constructor.
      + apply extend_more; auto; [|exact (Forall_inv Cl)].
        apply Forall2_app; [apply same_new|].
        induction (cbody c) as [|l ls IHl]; simpl; constructor; auto.
        split; [reflexivity|]. clear - R. simpl. destruct m, m', (shift (length (ctx s)) l); simpl in *; lia.
      + apply IH. exact (Forall_inv_tail Cl).
    - (* cases *)
      subst x0. exists (Cases x). rewrite (m_ctx _ _ M).
      destruct (nth_error (ctx s) x) as [[sh|]|]; try discriminate.
      destruct (constructors P sh) as [cs|]; [|discriminate]. injection E as <-.
      eexists. split; [reflexivity|]. split; [reflexivity|].
      induction cs as [|[c ss] cs IH]; simpl; constructor.
      + apply extend_more; auto using same_new. exact (Forall_inv Cl).
      + apply IH. exact (Forall_inv_tail Cl).
    - (* split *)
      subst l0. exists (Split l). rewrite Knl. destruct (lall (known s) l); [|discriminate].
      injection E as <-. eexists. split; [reflexivity|]. split; [reflexivity|].
      constructor; [|constructor; [|constructor]]; apply extend_more; auto using same_new.
      + exact (Forall_inv Cl).
      + exact (Forall_inv (Forall_inv_tail Cl)).
    - (* let *)
      subst e0. exists (Let e). rewrite (m_ctx _ _ M).
      assert (Ke : eall (known s') e = eall (known s) e).
      { pose proof (Knl (LCmp Eq e e)) as K. simpl in K. rewrite !andb_diag in K. auto. }
      rewrite Ke. match type of E with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
      injection E as <-. eexists. split; [reflexivity|]. split; [reflexivity|]. auto.
    - (* have *)
      subst l0. destruct (holds (hyps s) l ev) eqn:Q; [|discriminate]. injection E as <-.
      destruct (decide_more _ _ _ _ B Q) as (e' & D1 & D2 & _).
      exists (Note l e'). unfold compile. rewrite D1, D2.
      eexists. split; [reflexivity|]. split; [reflexivity|]. auto.
    - (* inject *)
      destruct (cite_more _ _ _ _ M De) as (j & m & m' & E1 & E2 & E3 & R).
      exists (Inject j). unfold compile. rewrite E1, E2. rewrite E3 in E.
      destruct l as [| |[|?|c ts] [|?|d us]| |]; try discriminate.
      destruct (length ts =? length us); [|discriminate]. injection E as <-.
      eexists. split; [reflexivity|]. split; [reflexivity|]. auto.
    - (* clash *)
      destruct (cite_more _ _ _ _ M De) as (j & m & m' & E1 & E2 & E3 & R).
      exists (Clash j). unfold compile. rewrite E1, E2. rewrite E3 in E.
      destruct l as [| |a b| |]; try discriminate. destruct (apart a b); [|discriminate].
      injection E as <-. eexists. split; [reflexivity|]. split; [reflexivity|]. constructor.
    - (* subst *)
      destruct De as [<- De]. destruct (cite_more _ _ _ _ M De) as (j & m & m' & E1 & E2 & E3 & R).
      exists (Subst j flip). unfold compile. rewrite E1, E2. rewrite E3 in E.
      destruct l as [| |a b| |]; try discriminate.
      destruct (if flip then b else a) as [x| |]; try discriminate.
      rewrite Kn, Knt. destruct (known s x && tall (known s) (if flip then a else b)) eqn:Q; [|discriminate].
      apply andb_true_iff in Q. injection E as <-.
      eexists. split; [reflexivity|]. split; [reflexivity|].
      constructor; [|constructor]. apply replace_more; tauto.
    - (* replace *)
      destruct De as [<- <-]. rewrite (m_ctx _ _ M).
      match type of E with (if ?b then _ else _) = _ => destruct b eqn:Q; [|discriminate] end.
      injection E as <-. apply andb_true_iff in Q. destruct Q as [Q Q4].
      apply andb_true_iff in Q. destruct Q as [Q Q3].
      destruct (decide_more _ _ _ _ B Q4) as (e' & D1 & D2 & _).
      exists (Replace x t e'). unfold compile. rewrite D1, Knt.
      eexists. split; [reflexivity|]. rewrite Q, Q3, D2. split; [reflexivity|].
      constructor; [|constructor]. apply replace_more; auto.
    - (* unequal *)
      destruct (cite_more _ _ _ _ M De) as (j & m & m' & E1 & E2 & E3 & R).
      exists (Unequal j). unfold compile. rewrite E1, E2. rewrite E3 in E.
      destruct l as [| | | |[] a b]; try discriminate. injection E as <-.
      eexists. split; [reflexivity|]. split; [reflexivity|].
      constructor; [|constructor; [|constructor]]; apply extend_more; auto using same_new.
      + exact (Forall_inv Cl).
      + exact (Forall_inv (Forall_inv_tail Cl)).
    - (* contradiction *)
      destruct De as [D1 D2].
      destruct (cite_more _ _ _ _ M D1) as (i' & ? & ? & E1 & E2 & E3 & _).
      destruct (cite_more _ _ _ _ M D2) as (j' & ? & ? & F1 & F2 & F3 & _).
      exists (Contradiction i' j'), []. unfold compile. rewrite E1, F1, E2, F2.
      rewrite E3, F3 in E. rewrite Nat.eqb_refl, eqb_refl in *. injection E as <-. auto.
    - (* irreflexive *)
      destruct (cite_more _ _ _ _ M De) as (j & m & m' & E1 & E2 & E3 & R).
      exists (Irreflexive j). unfold compile. rewrite E1, E2. rewrite E3 in E.
      destruct l as [| | |a b|]; try discriminate. destruct (eqb term_eq_dec a b); [|discriminate].
      injection E as <-. eexists. split; [reflexivity|]. split; [reflexivity|]. constructor.
    - (* absurd *)
      destruct (is_absurd (map snd (hyps s)) c) eqn:Q; [|discriminate]. injection E as <-.
      destruct (absurd_more _ _ _ (better_incl _ _ B) Q) as [c1 Q1].
      destruct (refute_all _ _ Q1) as (c2 & D1 & D2).
      exists (Absurd c2), []. unfold compile. rewrite D1, D2. auto.
  Qed.

  Lemma finished_closed sc s : remaining s sc = Some [] -> closed s = true.
  Proof.
    destruct sc as [|t bs]; simpl; [discriminate|].
    destruct (compile s t); [|discriminate]. unfold with_laws.
    destruct (closed s); [reflexivity|discriminate].
  Qed.

  (** A finished script stays finished when facts are added. *)
  Theorem robust : forall sc s s', more s s' ->
    remaining s sc = Some [] -> remaining s' sc = Some [].
  Proof.
    fix go 1. intros [|t bs] s s' M; [discriminate|]. simpl.
    destruct (compile s t) as [a|] eqn:C; [|discriminate].
    destruct (with_laws P laws s a) as [todo|] eqn:E; [|discriminate]. intros H.
    set (run := fix go todo bs {struct bs} :=
                   match todo, bs with
                   | [], [] => Some []
                   | s :: todo, b :: bs =>
                       match remaining s b, go todo bs with
                       | Some a, Some b => Some (a ++ b) | _, _ => None end
                   | _, _ => None end) in *.
    assert (Cl : all_closed todo /\ forall todo', Forall2 more todo todo' -> run todo' bs = Some []).
    { clear C E. revert todo H. induction bs as [|b bs IH]; intros [|g todo] H; try discriminate.
      - split; [constructor|]. intros todo' F. inversion F. auto.
      - simpl in H. destruct (remaining g b) as [l1|] eqn:E1; [|discriminate].
        destruct (run todo bs) as [l2|] eqn:E2; [|discriminate].
        injection H as H. apply app_eq_nil in H. destruct H as [-> ->].
        destruct (IH _ E2) as [K1 K2]. split.
        + constructor; auto. eapply finished_closed; eauto.
        + intros todo' F. inversion F as [|? g' ? todo2 M1 M2]; subst. simpl.
          rewrite (go b g g' M1 E1), (K2 _ M2). auto. }
    destruct Cl as [Cl K].
    destruct (tactic_more _ _ _ _ _ M (compile_describes _ _ _ C) E Cl) as (a' & todo' & C' & E' & F).
    rewrite C', E'. auto.
  Qed.

  (** Whatever the kernel accepts can be written as a script. *)
  Theorem complete : forall p s, check P laws s p = true ->
    exists sc, remaining s sc = Some [].
  Proof.
    fix go 1. intros [a ps] s. simpl.
    destruct (with_laws P laws s a) as [todo|] eqn:E; [|discriminate]. intros H.
    assert (Q : exists bs, all_closed todo /\ forall todo', Forall2 more todo todo' ->
              (fix go todo bs {struct bs} :=
                   match todo, bs with
                   | [], [] => Some []
                   | s :: todo, b :: bs =>
                       match remaining s b, go todo bs with
                       | Some a, Some b => Some (a ++ b) | _, _ => None end
                   | _, _ => None end) todo' bs = Some []).
    { clear E. revert todo H. induction ps as [|p ps IH]; intros [|g todo] H; try discriminate.
      - exists []. split; [constructor|]. intros todo' F. inversion F. auto.
      - apply andb_true_iff in H. destruct H as [H1 H2].
        destruct (go p g H1) as [b Hb]. destruct (IH _ H2) as (bs & K1 & K2).
        exists (b :: bs). split; [constructor; auto; eapply finished_closed; eauto|].
        intros todo' F. inversion F as [|? g' ? todo2 M1 M2]; subst.
        rewrite (robust b g g' M1 Hb), (K2 _ M2). auto. }
    destruct Q as (bs & Cl & K).
    assert (Hc : closed s = true) by (unfold with_laws in E; destruct (closed s); auto; discriminate).
    destruct (step_described _ _ _ E) as [t De].
    destruct (tactic_more _ _ _ _ _ (more_refl s Hc) De E Cl) as (a' & todo' & C' & E' & F).
    exists (Do t bs). simpl. rewrite C', E'. auto.
  Qed.
End Script.
Print Assumptions script_ok.
Print Assumptions complete.
