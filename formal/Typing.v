(** Programs with types, as they are written, and what the compiler makes of them.
    [Types.v] is about one value and one type. Here are the closest common type, the rules,
    the laws, the result that disappears, and the conditions that can be left out. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax Model Arith Kernel Eval Soundness Types.
Open Scope nat_scope.

(** ** Inclusion can be computed *)
Definition ty_eq_dec : forall a b : ty, {a = b} + {a <> b}.
Proof. decide equality; auto using Nat.eq_dec, list_eq_dec, lit_eq_dec. Defined.

(** The types that include [a], the closest first. *)
Fixpoint supers (a : ty) : list ty :=
  match a with
  | TWhere b _ => a :: supers b
  | TList b => map TList (supers b)
  | _ => [a]
  end.
Definition includedb a b := existsb (eqb ty_eq_dec b) (supers a).
(** The closest common type. *)
Definition common a b := find (includedb b) (supers a).

Lemma supers_ok a : forall b, In b (supers a) <-> included a b.
Proof.
  induction a as [|k|d|a IH|a IH p]; intros b; simpl.
  1-3: split; [intros [<-|[]]; constructor|intros H; inversion H; auto].
  - rewrite in_map_iff. split.
    + intros (c & <- & H). constructor. apply IH. auto.
    + intros H. inversion H; subst; [exists a|exists b0]; split; auto; apply IH; auto. constructor.
  - split.
    + intros [<-|H]; constructor. apply IH. auto.
    + intros H. inversion H; subst; auto. right. apply IH. auto.
Qed.
Theorem included_decides a b : includedb a b = true <-> included a b.
Proof.
  rewrite <- supers_ok. unfold includedb. rewrite existsb_exists. split.
  - intros (c & H & E). apply eqb_true in E. subst. auto.
  - intros H. exists b. split; auto. unfold eqb. destruct (ty_eq_dec b b); congruence.
Qed.

(** They form a chain: each one is included in those that follow. *)
Lemma supers_chain a : forall l b m, supers a = l ++ b :: m -> forall c, In c (b :: m) -> included b c.
Proof.
  assert (One : forall x l (b : ty) m, [x] = l ++ b :: m -> b = x /\ m = []).
  { intros x [|y [|z l]] b m E; inversion E; auto. }
  induction a as [|k|d|a IH|a IH p]; intros l b m E c H; simpl in E.
  1-3: apply One in E; destruct E as [-> ->]; destruct H as [<-|[]]; constructor.
  - apply map_eq_app in E. destruct E as (l1 & l2 & E & <- & E2).
    destruct l2 as [|b' m']; simpl in E2; [discriminate|]. injection E2 as <- <-.
    destruct H as [<-|H]; [constructor|]. apply in_map_iff in H. destruct H as (c' & <- & H).
    constructor. apply (IH _ _ _ E). simpl. auto.
  - destruct l as [|x l]; simpl in E; injection E as E1 E2; subst.
    + destruct H as [<-|H]; constructor. apply supers_ok. auto.
    + apply (IH _ _ _ E2). auto.
Qed.
Lemma find_split {A} (f : A -> bool) l x : find f l = Some x ->
  exists l1 l2, l = l1 ++ x :: l2 /\ f x = true /\ forall y, In y l1 -> f y = false.
Proof.
  induction l as [|a l IH]; simpl; [discriminate|]. destruct (f a) eqn:E.
  - intros [= ->]. exists [], l. repeat split; auto. intros y [].
  - intros H. destruct (IH H) as (l1 & l2 & -> & Fx & F). exists (a :: l1), l2.
    repeat split; auto. intros y [<-|Hy]; auto.
Qed.

(** Two types included in each other are the same. *)
Theorem included_antisym a b : included a b -> included b a -> a = b.
Proof.
  assert (S : forall x y, included x y -> x = y \/ length (supers y) < length (supers x)).
  { induction 1 as [x|x y p _ IH|x y _ IH]; auto; simpl.
    - right. destruct IH as [->|]; lia.
    - rewrite !map_length. destruct IH as [->|]; auto. }
  intros H1 H2. destruct (S _ _ H1) as [|L1]; auto. destruct (S _ _ H2) as [|L2]; auto. lia.
Qed.

Theorem common_includes a b c : common a b = Some c -> included a c /\ included b c.
Proof.
  intros H. apply find_some in H. destruct H as [H1 H2].
  split; [apply supers_ok|apply included_decides]; auto.
Qed.
Theorem common_closest a b c d :
  common a b = Some c -> included a d -> included b d -> included c d.
Proof.
  intros H Ha Hb. apply find_split in H. destruct H as (l1 & l2 & E & _ & F).
  apply (supers_chain a l1 c l2 E). apply supers_ok in Ha. rewrite E in Ha.
  apply in_app_or in Ha. destruct Ha as [Ha|Ha]; auto.
  apply F in Ha. apply included_decides in Hb. congruence.
Qed.
Fixpoint bare (a : ty) : ty :=
  match a with TWhere b _ => bare b | TList b => TList (bare b) | _ => a end.
Lemma bare_included a : included a (bare a).
Proof. induction a; simpl; constructor; auto. Qed.
Fixpoint of_shape (s : shape) : ty :=
  match s with
  | SInt => TInt | SOpaque a => TOpaque a | SData d => TData d | SList s => TList (of_shape s)
  end.
Lemma bare_of a : bare a = of_shape (erase a).
Proof. induction a; simpl; congruence. Qed.
Lemma bare_erase a b : erase a = erase b -> bare a = bare b.
Proof. intros E. rewrite !bare_of, E. auto. Qed.
(** Two types of the same shape always have one. *)
Theorem common_exists a b : erase a = erase b -> exists c, common a b = Some c.
Proof.
  intros E. destruct (common a b) as [c|] eqn:C; [eauto|]. exfalso.
  pose proof (find_none _ _ C (bare a)) as H. rewrite supers_ok in H.
  specialize (H (bare_included a)). rewrite (bare_erase a b E) in H.
  pose proof (bare_included b) as I. apply included_decides in I. congruence.
Qed.

(** ** A program as it is written *)
(** [tsuch]: a condition on the arguments and the result together, such as [d <= price].
    Argument [i] is variable [i]. *)
Record tcase := { tvars : list ty; thead : list term; tbody : list lit }.
Record trel := { tparams : list ty; tsuch : list lit; tinput : bool; tcases : list tcase }.
Record tlaw := { lvars : list ty; lhyps : list lit; lexs : list ty; lgoals : list lit }.

Section Translate.
  Variable idx : ty -> nat.
  Variable src : nat -> option trel.

  Fixpoint args (ts : list term) (Ts : list ty) : list lit :=
    match ts, Ts with t :: ts, T :: Ts => cond idx T t ++ args ts Ts | _, _ => [] end.
  (** Using a relation says that its arguments have the right types, even under [not]. *)
  Definition use (l : lit) : list lit :=
    match l with
    | LAtom q ts | LNo q ts => match src q with Some R => args ts (tparams R) | None => [] end
    | _ => []
    end ++ [l].
  Definition such (R : trel) (ts : list term) : list lit :=
    map (lsub (fun i => nth i ts (Int 0))) (tsuch R).
  Definition compile (R : trel) (c : tcase) : clause :=
    {| cvars := map erase (tvars c); chead := thead c;
       cbody := conds idx 0 (tvars c) ++ args (thead c) (tparams R) ++ such R (thead c)
                ++ flat_map use (tbody c) |}.
  Definition compile_law (l : tlaw) : statement :=
    {| svars := map erase (lvars l); shyps := conds idx 0 (lvars l) ++ flat_map use (lhyps l);
       sexs := map erase (lexs l);
       sgoals := conds idx (length (lvars l)) (lexs l) ++ flat_map use (lgoals l) |}.
End Translate.

Section Meaning.
  Variable P : program.
  Variable W : interp.
  Variable D : nat -> val -> Prop.
  Variable N : interp.
  Variable G : decls.
  Hypothesis HN : model P W D N.
  Notation inh := (inh D N G).
  Notation inhs := (inhs D N G).

  (** The same assumptions as in [Types.v], about the types. *)
  Variable U : ty -> Prop.
  Variable idx : ty -> nat.
  Hypothesis Ufields : forall t cs c f, U t -> tcons G t = Some cs -> In c cs ->
    In f (tfields c) -> U f.
  Hypothesis Uwhere : forall a p, U (TWhere a p) -> U a.
  Hypothesis Shapes : forall t cs, U t -> tcons G t = Some cs ->
    constructors P (erase t) = Some (map erase_con cs).
  Hypothesis Gen : forall t cs, U t -> tcons G t = Some cs ->
    exists r, nth_error (prels P) (idx t) = Some r /\ rinput r = false /\
              rclauses r = map (type_case idx) cs.
  Hypothesis Scoped : forall t cs c l, U t -> tcons G t = Some cs -> In c cs ->
    In l (twhere c) -> lall (below (length (tfields c))) l = true.

  (** The relations of the program, each one translated. *)
  Variable src : nat -> option trel.
  Hypothesis Uparams : forall p R T, src p = Some R -> In T (tparams R) -> U T.
  Hypothesis Uvars : forall p R c T, src p = Some R -> In c (tcases R) -> In T (tvars c) -> U T.
  Hypothesis Compiled : forall p R, src p = Some R ->
    exists r, nth_error (prels P) p = Some r /\ rinput r = tinput R /\
              (tinput R = false -> rclauses r = map (compile idx src R) (tcases R)).

  (** What the type checker guarantees: shapes only. *)
  Definition ctx_of (Ts : list ty) := map (fun T => Some (erase T)) Ts.
  Definition shaped_args g ts Ts := forallb2 (tshape P g) ts (map erase Ts) = true.
  Definition shaped_lit g l :=
    match l with
    | LAtom q ts | LNo q ts => forall R, src q = Some R -> shaped_args g ts (tparams R)
    | _ => True
    end.
  Hypothesis Checked : forall p R c, src p = Some R -> In c (tcases R) ->
    shaped_args (ctx_of (tvars c)) (thead c) (tparams R) /\
    Forall (shaped_lit (ctx_of (tvars c))) (tbody c).
  (** Data is checked when it is loaded. *)
  Hypothesis Loaded : forall p R vs, src p = Some R -> tinput R = true -> N p vs ->
    inhs vs (tparams R) /\ Forall (sat N N (fields vs)) (tsuch R).

  (** *** Meaning, without any translation *)
  Definition typed (r : env) i Ts := forall j T, nth_error Ts j = Some T -> inh (r (i + j)) T.
  Definition means (r : env) (l : lit) : Prop :=
    match l with
    | LAtom q ts | LNo q ts =>
        forall R, src q = Some R -> inhs (map (eval r) ts) (tparams R)
    | _ => True
    end /\ sat N N r l.
  Definition by_case (R : trel) (c : tcase) (vs : list val) : Prop :=
    exists r, typed r 0 (tvars c) /\ map (eval r) (thead c) = vs /\ inhs vs (tparams R) /\
              Forall (sat N N (fields vs)) (tsuch R) /\ Forall (means r) (tbody c).
  Definition law_holds (l : tlaw) : Prop :=
    forall r, typed r 0 (lvars l) -> Forall (means r) (lhyps l) ->
      exists ws, inhs ws (lexs l) /\
                 Forall (means (over r (length (lvars l)) ws)) (lgoals l).

  Lemma type_ok T v : U T ->
    (inh v T <-> hasShape P D v (erase T) /\
                 Forall (sat N N (fun _ => v)) (cond idx T (Var 0))).
  Proof. intros H. eapply translation; eauto. Qed.
  Lemma cond_ok r T t : U T -> hasShape P D (eval r t) (erase T) ->
    (Forall (sat N N r) (cond idx T t) <-> inh (eval r t) T).
  Proof.
    intros H S. rewrite (type_ok T _ H).
    rewrite (cond_sat N idx N r T t (eval r t) eq_refl). tauto.
  Qed.
  Lemma args_ok r ts Ts : (forall T, In T Ts -> U T) ->
    haveShapes P D (map (eval r) ts) (map erase Ts) ->
    (Forall (sat N N r) (args idx ts Ts) <-> inhs (map (eval r) ts) Ts).
  Proof.
    revert Ts. induction ts as [|t ts IH]; intros [|T Ts] H S; simpl in *; inversion S; subst.
    - split; constructor.
    - rewrite Forall_app, (cond_ok r T t), (IH Ts); auto. split.
      + intros []. constructor; auto.
      + intros Q. inversion Q; auto.
  Qed.
  Lemma shapes_nth vs ss : haveShapes P D vs ss -> forall i s d, nth_error ss i = Some s ->
    hasShape P D (match nth_error vs i with Some v => v | None => d end) s.
  Proof.
    induction 1; intros [|i] s' d E; simpl in *; try discriminate; eauto. congruence.
  Qed.
  Lemma conds_inhs vs Ts : (forall T, In T Ts -> U T) -> haveShapes P D vs (map erase Ts) ->
    (Forall2 (fun v T => Forall (sat N N (fun _ => v)) (cond idx T (Var 0))) vs Ts <-> inhs vs Ts).
  Proof.
    revert Ts. induction vs as [|v vs IH]; intros [|T Ts] H S; inversion S; subst.
    - split; constructor.
    - assert (UT : U T) by (apply H; simpl; auto).
      assert (E := IH Ts (fun T' h => H T' (or_intror h)) H5).
      pose proof (type_ok T v UT). split; intros Q; inversion Q; subst; constructor; tauto.
  Qed.
  Lemma inhs_shapes vs Ts : (forall T, In T Ts -> U T) -> inhs vs Ts ->
    haveShapes P D vs (map erase Ts).
  Proof.
    intros H Q. induction Q; simpl; constructor; simpl in H.
    - apply type_ok; auto.
    - apply IHQ. auto.
  Qed.
  Lemma vars_ok r Ts : (forall T, In T Ts -> U T) -> forall i,
    typed r i Ts <-> (forall j s, nth_error (map erase Ts) j = Some s -> hasShape P D (r (i + j)) s)
                     /\ Forall (sat N N r) (conds idx i Ts).
  Proof.
    induction Ts as [|T Ts IH]; intros H i.
    - split; [|intros _ [|j] ? E; discriminate].
      intros _. split; [intros [|j] s E; discriminate|constructor].
    - assert (H' : forall T, In T Ts -> U T) by (intros; apply H; simpl; auto).
      specialize (IH H' (S i)). assert (UT : U T) by (apply H; simpl; auto). simpl.
      assert (Q : typed r i (T :: Ts) <-> inh (r i) T /\ typed r (S i) Ts).
      { split.
        - intros Q. split; [specialize (Q 0 T eq_refl); rewrite Nat.add_0_r in Q; auto|].
          intros j T' E. specialize (Q (S j) T' E). rewrite Nat.add_succ_r in Q. auto.
        - intros [Q1 Q2] [|j] T' E; simpl in E.
          + injection E as <-. rewrite Nat.add_0_r. auto.
          + rewrite Nat.add_succ_r. apply (Q2 j T' E). }
      rewrite Q, IH, Forall_app, (type_ok T _ UT), (cond_sat N idx N r T (Var i) (r i) eq_refl).
      split.
      + intros [[A B] [C E]]. repeat split; auto. intros [|j] s X; simpl in X.
        * injection X as <-. rewrite Nat.add_0_r. auto.
        * rewrite Nat.add_succ_r. apply (C j s X).
      + intros [A [B C]]. repeat split; auto.
        * specialize (A 0 _ eq_refl). rewrite Nat.add_0_r in A. auto.
        * intros j s X. specialize (A (S j) s X). rewrite Nat.add_succ_r in A. auto.
  Qed.
  Lemma ctx_ok r Ts : (forall j s, nth_error (map erase Ts) j = Some s -> hasShape P D (r j) s) ->
    in_ctx P D r (ctx_of Ts).
  Proof.
    intros H x s E. unfold ctx_of in E. rewrite <- (map_map erase Some), nth_error_map in E.
    destruct (nth_error (map erase Ts) x) eqn:Q; [|discriminate]. injection E as <-. auto.
  Qed.
  Lemma typed_ctx r Ts : (forall T, In T Ts -> U T) -> typed r 0 Ts -> in_ctx P D r (ctx_of Ts).
  Proof. intros H Q. apply ctx_ok. apply (vars_ok r Ts H 0) in Q. apply Q. Qed.
  Lemma use_ok g r l : in_ctx P D r g -> shaped_lit g l ->
    (Forall (sat N N r) (use idx src l) <-> means r l).
  Proof.
    intros C S. unfold use, means. rewrite Forall_app.
    assert (E : Forall (sat N N r) [l] <-> sat N N r l)
      by (split; [apply Forall_inv|intros; constructor; auto]).
    rewrite E. apply and_iff_compat_r.
    destruct l as [q ts|q ts| | | ]; simpl in S; try (split; auto; fail);
      (destruct (src q) as [R|] eqn:Q; [|split; [intros _ ? X; discriminate|auto]];
       rewrite args_ok;
       [split; [intros H ? [= <-]; auto|auto]|eauto|
        eapply tshapes_ok; [exact C|apply (S R eq_refl)]]).
  Qed.
  Lemma uses_ok g r ls : in_ctx P D r g -> Forall (shaped_lit g) ls ->
    (Forall (sat N N r) (flat_map (use idx src) ls) <-> Forall (means r) ls).
  Proof.
    intros C S. induction S as [|l ls Sl _ IH]; simpl; [split; constructor|].
    rewrite Forall_app, IH, (use_ok g r l C Sl). split.
    - intros []. constructor; auto.
    - intros H. inversion H; auto.
  Qed.
  Lemma such_ok R r ts :
    Forall (sat N N r) (such R ts) <-> Forall (sat N N (fields (map (eval r) ts))) (tsuch R).
  Proof.
    unfold such. rewrite Forall_map.
    assert (E : forall i, eval r (nth i ts (Int 0)) = fields (map (eval r) ts) i)
      by (intros i; unfold fields; rewrite <- (map_nth (eval r)); auto).
    split; intros H; (eapply Forall_impl; [|exact H]); intros l Hl.
    - apply sat_sub in Hl. eapply sat_ext; [|exact Hl]. exact E.
    - apply sat_sub. eapply sat_ext; [|exact Hl]. intros; symmetry; apply E.
  Qed.

  (** *** A rule means what is written *)
  Lemma case_ok p R c vs : src p = Some R -> In c (tcases R) ->
    (by_clause P D N N (compile idx src R c) vs <-> by_case R c vs).
  Proof.
    intros Hp Hc. destruct (Checked p R c Hp Hc) as [Sh Sb].
    assert (Uv : forall T, In T (tvars c) -> U T) by eauto.
    unfold by_clause, by_case. simpl. split.
    - intros (r & H1 & H2 & H3). rewrite !Forall_app in H3. destruct H3 as (B1 & B2 & B3 & B4).
      assert (T : typed r 0 (tvars c)) by (apply (vars_ok r _ Uv 0); auto).
      pose proof (typed_ctx r _ Uv T) as C. exists r. subst vs. repeat split; auto.
      + apply args_ok; eauto. eapply tshapes_ok; eauto.
      + apply such_ok. auto.
      + eapply uses_ok; eauto.
    - intros (r & T & H2 & H3 & H4 & H5). pose proof (typed_ctx r _ Uv T) as C. subst vs.
      exists r. apply (vars_ok r _ Uv 0) in T. destruct T as [T1 T2]. repeat split; auto.
      rewrite !Forall_app. repeat split; auto.
      + apply args_ok; eauto. eapply tshapes_ok; eauto.
      + apply such_ok. auto.
      + eapply uses_ok; eauto.
  Qed.
  Theorem rule_meaning p R vs : src p = Some R -> tinput R = false ->
    (N p vs <-> exists c, In c (tcases R) /\ by_case R c vs).
  Proof.
    intros Hp I. destruct (Compiled p R Hp) as (r & R1 & R2 & R3). specialize (R3 I). split.
    - intros H. apply HN in H. destruct H as [n H].
      destruct (model_elim P W D N n p r vs R1 (eq_trans R2 I) H) as (cl & m & Hc & _ & e & E).
      rewrite R3 in Hc. apply in_map_iff in Hc. destruct Hc as (c & <- & Hc).
      exists c. split; auto. apply (case_ok p); auto. exists e. destruct E as (E1 & E2 & E3).
      repeat split; auto. eapply Forall_impl; [|exact E3]. intros l. apply sat_mono.
      intros q us Hq. apply HN. eauto.
    - intros (c & Hc & H). apply (case_ok p R c vs Hp Hc) in H.
      refine (model_intro P W D N HN p r _ vs R1 (eq_trans R2 I) _ H). rewrite R3.
      apply in_map. auto.
  Qed.

  (** A relation only holds for values of the types of its header. *)
  Theorem domain p R vs : src p = Some R -> N p vs ->
    inhs vs (tparams R) /\ Forall (sat N N (fields vs)) (tsuch R).
  Proof.
    intros Hp H. destruct (tinput R) eqn:I; [eauto|].
    apply (rule_meaning p R vs Hp I) in H. destruct H as (c & _ & r & _ & _ & A & B & _). auto.
  Qed.
  (** So the condition added by [use] says nothing new, except under [not]. *)
  Corollary use_positive r q ts : means r (LAtom q ts) <-> N q (map (eval r) ts).
  Proof.
    unfold means. simpl. split; [tauto|]. intros H. split; auto. intros R Hq.
    eapply domain; eauto.
  Qed.

  (** *** A law means what is written *)
  Theorem law_meaning l : (forall T, In T (lvars l ++ lexs l) -> U T) ->
    Forall (shaped_lit (ctx_of (lvars l))) (lhyps l) ->
    Forall (shaped_lit (ctx_of (lvars l ++ lexs l))) (lgoals l) ->
    (valid P D N (compile_law idx src l) <-> law_holds l).
  Proof.
    intros Ul Sh Sg. set (k := length (lvars l)).
    assert (Uv : forall T, In T (lvars l) -> U T) by (intros; apply Ul, in_or_app; auto).
    assert (Ue : forall T, In T (lexs l) -> U T) by (intros; apply Ul, in_or_app; auto).
    assert (Goals : forall r ws, typed r 0 (lvars l) -> haveShapes P D ws (map erase (lexs l)) ->
      (Forall (sat N N (over r k ws)) (sgoals (compile_law idx src l)) <->
       inhs ws (lexs l) /\ Forall (means (over r k ws)) (lgoals l))).
    { intros r ws T S. simpl. rewrite Forall_app.
      assert (L : length ws = length (lexs l)).
      { clear - S. remember (map erase (lexs l)) as ss eqn:E. revert E. generalize (lexs l).
        induction S; intros [|T Ts] E; try discriminate; simpl; auto.
        injection E as -> ->. auto. }
      assert (V : forall j w, nth_error ws j = Some w -> over r k ws (k + j) = w)
        by (intros j w E; rewrite over_new, E; auto).
      assert (A : Forall (sat N N (over r k ws)) (conds idx k (lexs l)) <-> inhs ws (lexs l))
        by (rewrite (conds_sat N idx N _ ws (lexs l) k V L); apply conds_inhs; auto).
      fold k. rewrite A. apply and_iff_compat_l. eapply uses_ok; [|exact Sg].
      apply ctx_ok. intros j s E. rewrite map_app in E.
      destruct (Nat.lt_ge_cases j k) as [Lj|Lj].
      - rewrite nth_error_app1 in E by (rewrite map_length; auto).
        apply (vars_ok r _ Uv 0) in T. destruct T as [T _].
        rewrite <- over_below; [apply (T j s E)|]. apply Nat.ltb_lt. auto.
      - rewrite nth_error_app2 in E by (rewrite map_length; auto). rewrite map_length in E.
        replace j with (k + (j - k)) by lia. rewrite over_new. fold k in E.
        exact (shapes_nth ws _ S _ _ _ E). }
    assert (K : length (svars (compile_law idx src l)) = k) by (simpl; apply map_length).
    unfold valid, law_holds, conclusion. rewrite K. split.
    - intros H r T Hh. pose proof T as T'. apply (vars_ok r _ Uv 0) in T'. destruct T' as [T1 T2].
      destruct (H r) as (ws & S & Q).
      + exact T1.
      + simpl. apply Forall_app. split; auto. eapply uses_ok; eauto using typed_ctx.
      + exists ws. apply Goals; auto.
    - intros H r S Hh. simpl in Hh. apply Forall_app in Hh. destruct Hh as [C Hh].
      assert (T : typed r 0 (lvars l)) by (apply (vars_ok r _ Uv 0); auto).
      destruct (H r T) as (ws & I & Q).
      + eapply uses_ok in Hh; eauto using typed_ctx.
      + exists ws. pose proof (inhs_shapes _ _ Ue I) as Sw. split; [exact Sw|].
        apply Goals; auto.
  Qed.

  (** *** The result that disappears *)
  (** Case [c] applies and computes a result: its type is not looked at. The first [k]
      arguments are the parameters. *)
  Definition computes k (R : trel) (c : tcase) (vs : list val) : Prop :=
    exists r, typed r 0 (tvars c) /\ map (eval r) (thead c) = vs /\
              inhs (firstn k vs) (firstn k (tparams R)) /\ Forall (means r) (tbody c).
  (** The result has its type: this is what is asked for each case. *)
  Definition keeps k (R : trel) (c : tcase) : Prop := forall vs, computes k R c vs ->
    inhs vs (tparams R) /\ Forall (sat N N (fields vs)) (tsuch R).
  (** It is exactly what is needed for no result to be lost. *)
  Theorem nothing_lost p R k : src p = Some R -> tinput R = false ->
    ((forall c, In c (tcases R) -> keeps k R c) <->
     (forall c vs, In c (tcases R) -> computes k R c vs -> N p vs)).
  Proof.
    intros Hp I. split.
    - intros H c vs Hc Q. destruct (H c Hc vs Q) as [A B]. apply (rule_meaning p R vs Hp I).
      exists c. split; auto. destruct Q as (r & Q1 & Q2 & _ & Q4). exists r. auto.
    - intros H c Hc vs Q. eapply domain; eauto.
  Qed.
End Meaning.

(** ** Conditions that can be left out *)
Section Drop.
  Variables P Q : program.
  Variable W : interp.
  Variable D : nat -> val -> Prop.
  Variable N : interp.
  Hypothesis HN : model P W D N.

  (** [d] is [c] without conditions that the others imply, in the meaning of the program. The
      reason can be the relation itself, in a recursive call. *)
  Definition lighter (c d : clause) : Prop :=
    cvars d = cvars c /\ chead d = chead c /\ incl (cbody d) (cbody c) /\
    forall r, shapes P D r (cvars c) -> Forall (sat N N r) (cbody d) ->
      Forall (sat N N r) (cbody c).
  Hypothesis Same : pdatas Q = pdatas P.
  Hypothesis Lighter : Forall2 (fun a b => rinput b = rinput a /\
    Forall2 lighter (rclauses a) (rclauses b)) (prels P) (prels Q).

  Lemma same_constructors s : constructors Q s = constructors P s.
  Proof. destruct s; simpl; rewrite ?Same; auto. Qed.
  Lemma same_shape v : forall s, hasShape P D v s <-> hasShape Q D v s.
  Proof.
    assert (X : forall A B, (forall s, constructors A s = constructors B s) ->
      forall n v, vsize v < n -> forall s, hasShape A D v s -> hasShape B D v s).
    { intros A B E. induction n as [|n IH]; intros w L s H; [lia|].
      inversion H as [| |c vs s' cs ss E1 E2 E3]; subst; try (constructor; auto; fail).
      econstructor; [rewrite <- E; eauto|eauto|].
      assert (Lv : forall u, In u vs -> vsize u < n)
        by (intros u Hu; pose proof (size_in u vs c Hu); lia).
      clear - E3 Lv IH. induction E3; constructor; simpl in Lv; auto. }
    intros s. split; eapply X; eauto; intros; rewrite same_constructors; auto.
  Qed.
  Lemma Forall2_at {A B} (R : A -> B -> Prop) l m : Forall2 R l m -> forall i,
    match nth_error l i, nth_error m i with
    | Some a, Some b => R a b | None, None => True | _, _ => False
    end.
  Proof. induction 1; intros [|i]; simpl; auto. apply IHForall2. Qed.
  Lemma Forall2_in {A B} (R : A -> B -> Prop) l m : Forall2 R l m ->
    (forall a, In a l -> exists b, In b m /\ R a b) /\ (forall b, In b m -> exists a, In a l /\ R a b).
  Proof.
    induction 1 as [|a b l m H _ [I1 I2]]; [split; intros ? []|].
    split; intros x [<-|Hx]; [exists b|destruct (I1 x Hx) as (y & ? & ?); exists y|
      exists a|destruct (I2 x Hx) as (y & ? & ?); exists y]; simpl; auto.
  Qed.

  (** The program without them has the same meaning. *)
  Theorem conditions_left_out : model Q W D N.
  Proof.
    intros p vs. rewrite (HN p vs). split; intros [n H].
    - exists n. revert p vs H. induction n as [|n IH]; intros p vs H; simpl in *; auto.
      pose proof (Forall2_at _ _ _ Lighter p) as L.
      destruct (nth_error (prels P) p) as [a|]; [|destruct H].
      destruct (nth_error (prels Q) p) as [b|]; [|destruct L]. destruct L as [L1 L2].
      rewrite L1. destruct (rinput a); auto. destruct H as (c & Hc & r & H1 & H2 & H3).
      destruct (proj1 (Forall2_in _ _ _ L2) c Hc) as (d & Hd & E1 & E2 & E3 & _).
      exists d. split; auto. exists r. repeat split; [|congruence|].
      + rewrite E1. intros i s E. apply same_shape. eauto.
      + rewrite Forall_forall in *. intros l Hl. eapply sat_mono; [exact IH|]. auto.
    - apply HN. revert p vs H. induction n as [|n IH]; intros p vs H; simpl in H; [destruct H|].
      pose proof (Forall2_at _ _ _ Lighter p) as L.
      destruct (nth_error (prels Q) p) as [b|]; [|destruct H].
      destruct (nth_error (prels P) p) as [a|] eqn:Ea; [|destruct L]. destruct L as [L1 L2].
      rewrite L1 in H. destruct (rinput a) eqn:I.
      + apply HN. exists 1. simpl. rewrite Ea, I. auto.
      + destruct H as (d & Hd & r & H1 & H2 & H3).
        destruct (proj2 (Forall2_in _ _ _ L2) d Hd) as (c & Hc & E1 & E2 & _ & E4).
        eapply (model_intro P W D N HN); eauto. exists r.
        assert (S : shapes P D r (cvars c))
          by (intros i s E; apply same_shape, H1; rewrite E1; auto).
        repeat split; [exact S|congruence|]. apply E4; auto.
        eapply Forall_impl; [|exact H3]. intros l. apply sat_mono. auto.
  Qed.
End Drop.

(** ** Examples *)
Definition at_least z := [LCmp Ge (ETerm (Var 0)) (ETerm (Int z))].
Definition at_most z := [LCmp Le (ETerm (Var 0)) (ETerm (Int z))].
Definition Nat_ := TWhere TInt (at_least 0).
Definition Percent := TWhere Nat_ (at_most 100).
Definition Rate := TWhere Nat_ (at_most 1).
Example percent_nat : common Percent Nat_ = Some Nat_. Proof. reflexivity. Qed.
Example percent_rate : common (TList Percent) (TList Rate) = Some (TList Nat_).
Proof. reflexivity. Qed.
Example nat_int : common Nat_ TInt = Some TInt. Proof. reflexivity. Qed.
(** Inclusion follows declarations: the numbers from 5 are not included in [Nat_]. *)
Example five : includedb (TWhere TInt (at_least 5)) Nat_ = false. Proof. reflexivity. Qed.
Example int_list : common TInt (TList TInt) = None. Proof. reflexivity. Qed.

(** The assumptions of this file can be met: [minus(a: Nat, b: Nat): Nat?], with the only case
    [minus(a, b) = a - b]. Its result is lost for 2 and 5, and [keeps] says so. *)
Section Minus.
  Definition minus_case : tcase :=
    {| tvars := [Nat_; Nat_; TInt]; thead := [Var 0; Var 1; Var 2];
       tbody := [LCmp Eq (ETerm (Var 2)) (ESub (ETerm (Var 0)) (ETerm (Var 1)))] |}.
  Definition minus : trel :=
    {| tparams := [Nat_; Nat_; Nat_]; tsuch := []; tinput := false; tcases := [minus_case] |}.
  Definition minus_src p := match p with 0 => Some minus | _ => None end.
  Definition no_idx (_ : ty) := 0.
  Definition minus_program : program :=
    {| pdatas := []; prels := [{| rinput := false; rlevel := 0;
         rclauses := [compile no_idx minus_src minus minus_case] |}] |}.
  Definition used t := t = Nat_ \/ t = TInt.
  Variables (W N : interp) (D : nat -> val -> Prop).
  Hypothesis HN : model minus_program W D N.

  Lemma minus_meaning vs : N 0 vs <-> by_case D N (fun _ => []) minus_src minus minus_case vs.
  Proof.
    rewrite (rule_meaning minus_program W D N (fun _ => []) HN used no_idx) with
      (src := minus_src) (R := minus); auto.
    - split; [intros (c & [<-|[]] & H); auto|intros H; exists minus_case; split; simpl; auto].
    - intros t cs c f [->| ->] E; discriminate.
    - intros a p [E|E]; inversion E; subst. right. auto.
    - intros t cs [->| ->] E; discriminate.
    - intros t cs [->| ->] E; discriminate.
    - intros t cs c l [->| ->] E; discriminate.
    - intros [|p] R T [= <-] [<-|[<-|[<-|[]]]]; left; auto.
    - intros [|p] R c T [= <-] [<-|[]] [<-|[<-|[<-|[]]]]; [left|left|right]; auto.
    - intros [|p] R [= <-]. eexists. repeat split.
    - intros [|p] R c [= <-] [<-|[]]. split; [reflexivity|]. constructor; simpl; auto.
  Qed.
  Lemma nat_in z : (0 <= z)%Z -> inh D N (fun _ => []) (VInt z) Nat_.
  Proof. intros H. constructor; [constructor|]. constructor; auto. simpl. lia. Qed.
  Lemma nat_out z : inh D N (fun _ => []) (VInt z) Nat_ -> (0 <= z)%Z.
  Proof.
    intros H. inversion H as [| | |v a p _ C]; subst. apply Forall_inv in C. simpl in C. lia.
  Qed.

  Example minus_5_2 : N 0 [VInt 5; VInt 2; VInt 3].
  Proof.
    apply minus_meaning. exists (fields [VInt 5; VInt 2; VInt 3]). repeat split; simpl; auto.
    - intros [|[|[|[|j]]]] T E; try discriminate; injection E as <-; simpl;
        try (apply nat_in; lia); constructor.
    - repeat (constructor; try (apply nat_in; lia)).
    - constructor; auto. split; simpl; auto.
  Qed.
  Example minus_2_5 v : ~ N 0 [VInt 2; VInt 5; v].
  Proof.
    intros H. apply minus_meaning in H. destruct H as (r & _ & E & I & _ & B).
    simpl in E. injection E as E0 E1 E2. apply Forall_inv in B. destruct B as [_ B].
    simpl in B. rewrite E0, E1, E2 in B. simpl in B.
    inversion I as [|? ? ? ? _ I1]; subst. inversion I1 as [|? ? ? ? _ I2]; subst.
    inversion I2 as [|? ? ? ? V _]; subst.
    assert (X : exists z, r 2 = VInt z).
    { inversion V; subst; [discriminate|].
      match goal with X : inh _ _ _ _ TInt |- _ => inversion X; subst; [eauto|discriminate] end. }
    destruct X as [z X]. rewrite X in *. apply nat_out in V. simpl in B. lia.
  Qed.
  Example minus_refused : ~ keeps D N (fun _ => []) minus_src 2 minus minus_case.
  Proof.
    intros K. destruct (K [VInt 2; VInt 5; VInt (-3)]) as [I _].
    - exists (fields [VInt 2; VInt 5; VInt (-3)]). repeat split; simpl; auto.
      + intros [|[|[|[|j]]]] T E; try discriminate; injection E as <-; simpl;
          try (apply nat_in; lia); constructor.
      + repeat (constructor; try (apply nat_in; lia)).
      + constructor; auto. split; simpl; auto.
    - inversion I as [|? ? ? ? _ I1]; subst. inversion I1 as [|? ? ? ? _ I2]; subst.
      inversion I2 as [|? ? ? ? V _]; subst. apply nat_out in V. lia.
  Qed.
End Minus.

Print Assumptions rule_meaning.
Print Assumptions law_meaning.
Print Assumptions nothing_lost.
Print Assumptions conditions_left_out.
