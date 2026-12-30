(** Types with conditions, and their translation: a shape, and literals about it.
    The kernel never sees a [ty]. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax Model Arith Kernel Eval.
Open Scope nat_scope.

(** [TWhere A p]: the values of [A] that satisfy [p], where they are variable 0. *)
Inductive ty :=
| TInt | TOpaque (a : nat) | TData (d : nat) | TList (a : ty)
| TWhere (a : ty) (p : list lit).

(** A constructor: its fields, and the condition that links them. The value of
    field [i] is variable [i]. *)
Record tcon := { tname : nat; tfields : list ty; twhere : list lit }.
Definition decls := nat -> list tcon.

Fixpoint erase (t : ty) : shape :=
  match t with
  | TInt => SInt | TOpaque a => SOpaque a | TData d => SData d
  | TList a => SList (erase a) | TWhere a _ => erase a
  end.
Definition tcons (G : decls) (t : ty) : option (list tcon) :=
  match t with
  | TData d => Some (G d)
  | TList a => Some [{| tname := 0; tfields := []; twhere := [] |};
                     {| tname := 1; tfields := [a; TList a]; twhere := [] |}]
  | _ => None
  end.
Definition erase_con (c : tcon) := (tname c, map erase (tfields c)).

(** ** Translation *)
Section Translate.
  Variable idx : ty -> nat.   (* the relation "is a value of this type" *)
  Fixpoint cond (t : ty) (x : term) : list lit :=
    match t with
    | TInt | TOpaque _ => []
    | TData _ | TList _ => [LAtom (idx t) [x]]
    | TWhere a p => cond a x ++ map (lsub (fun _ => x)) p
    end.
  Fixpoint conds i (ts : list ty) : list lit :=
    match ts with [] => [] | t :: ts => cond t (Var i) ++ conds (S i) ts end.
  Definition type_case (c : tcon) : clause :=
    let n := length (tfields c) in
    {| cvars := map erase (tfields c); chead := [Con (tname c) (map Var (seq 0 n))];
       cbody := conds 0 (tfields c) ++ twhere c |}.
End Translate.

(** ** Inclusion follows declarations *)
Inductive included : ty -> ty -> Prop :=
| IRefl a : included a a
| IWhere a b p : included a b -> included (TWhere a p) b
| IList a b : included a b -> included (TList a) (TList b).

Lemma included_erase a b : included a b -> erase a = erase b.
Proof. induction 1; simpl; congruence. Qed.
Lemma included_trans a b c : included a b -> included b c -> included a c.
Proof.
  intros H. revert c. induction H as [a|a b p H IH|a b H IH]; intros c Hc; auto.
  - constructor. auto.
  - remember (TList b) as l eqn:E. revert b H IH E.
    induction Hc; intros b0 H0 IH E; subst; try discriminate; constructor; auto.
    injection E as ->. auto.
Qed.

Section Meaning.
  Variable P : program.
  Variable W : interp.
  Variable D : nat -> val -> Prop.
  Variable N : interp.
  Variable G : decls.
  Hypothesis HN : model P W D N.

  (** What a type means, without any translation. *)
  Definition fields (vs : list val) : env := fun i => nth i vs (VInt 0).
  Inductive inh : val -> ty -> Prop :=
  | InInt z : inh (VInt z) TInt
  | InOpaque a v : D a v -> inh v (TOpaque a)
  | InCon t cs c vs : tcons G t = Some cs -> In c cs -> inhs vs (tfields c) ->
      Forall (sat N N (fields vs)) (twhere c) -> inh (VCon (tname c) vs) t
  | InWhere v a p : inh v a -> Forall (sat N N (fun _ => v)) p -> inh v (TWhere a p)
  with inhs : list val -> list ty -> Prop :=
  | InNil : inhs [] []
  | InCons v vs t ts : inh v t -> inhs vs ts -> inhs (v :: vs) (t :: ts).
  Scheme inh_mut := Induction for inh Sort Prop
  with inhs_mut := Induction for inhs Sort Prop.

  (** The types in use, and the relations generated for them. *)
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
  (** A condition between fields only uses these fields. *)
  Hypothesis Scoped : forall t cs c l, U t -> tcons G t = Some cs -> In c cs ->
    In l (twhere c) -> lall (below (length (tfields c))) l = true.

  Lemma cond_sat A r t x v : eval r x = v ->
    (Forall (sat A N r) (cond idx t x) <-> Forall (sat A N (fun _ => v)) (cond idx t (Var 0))).
  Proof.
    intros E. induction t; simpl.
    - split; constructor.
    - split; constructor.
    - split; intros H; constructor; auto; apply Forall_inv in H; simpl in *; congruence.
    - split; intros H; constructor; auto; apply Forall_inv in H; simpl in *; congruence.
    - rewrite !Forall_app, IHt, !Forall_map. apply and_iff_compat_l.
      split; intros H; (eapply Forall_impl; [|exact H]); intros l Hl; apply sat_sub in Hl;
        apply sat_sub; eapply sat_ext; [|exact Hl| |exact Hl]; intros; simpl; congruence.
  Qed.
  Lemma conds_sat A r vs ts i :
    (forall j v, nth_error vs j = Some v -> r (i + j) = v) -> length vs = length ts ->
    (Forall (sat A N r) (conds idx i ts) <->
     Forall2 (fun v t => Forall (sat A N (fun _ => v)) (cond idx t (Var 0))) vs ts).
  Proof.
    revert vs i. induction ts as [|t ts IH]; intros [|v vs] i R L; try discriminate.
    - simpl. split; auto.
    - simpl. rewrite Forall_app, (cond_sat A r t (Var i) v), (IH vs (S i)).
      + split; [intros []; auto|]. intros H. inversion H; auto.
      + intros j w E. rewrite <- (R (S j) w E). f_equal. lia.
      + simpl in L. lia.
      + simpl. rewrite <- (R 0 v eq_refl). f_equal. lia.
  Qed.

  Lemma inhs_length vs ts : inhs vs ts -> length vs = length ts.
  Proof. induction 1; simpl; auto. Qed.
  Lemma fields_nth vs j v : nth_error vs j = Some v -> fields vs j = v.
  Proof. intros. apply nth_error_nth. auto. Qed.
  Lemma fields_all vs : map (fields vs) (seq 0 (length vs)) = vs.
  Proof.
    induction vs as [|v vs IH]; simpl; auto. f_equal.
    rewrite <- seq_shift, map_map. exact IH.
  Qed.
  Lemma fields_shapes vs ss : haveShapes P D vs ss -> shapes P D (fields vs) ss.
  Proof.
    induction 1 as [|v vs s ss H _ IH]; intros [|i] s'; simpl; try discriminate.
    - intros [= <-]. auto.
    - apply IH.
  Qed.

  (** A value of a type has its shape and satisfies its conditions... *)
  Lemma inh_translated v t : inh v t -> U t ->
    hasShape P D v (erase t) /\ Forall (sat N N (fun _ => v)) (cond idx t (Var 0)).
  Proof.
    intros H. pattern v, t, H. apply inh_mut with
      (P0 := fun vs ts _ => (forall t, In t ts -> U t) -> haveShapes P D vs (map erase ts) /\
         Forall2 (fun v t => Forall (sat N N (fun _ => v)) (cond idx t (Var 0))) vs ts);
      clear v t H.
    - intros z _. split; [constructor|simpl; auto].
    - intros a v Ha _. split; [constructor; auto|simpl; auto].
    - intros t cs c vs Hcs Hc Hvs IH Hw Ut.
      destruct IH as [IH1 IH2]; [eauto|]. split.
      + econstructor; [eapply Shapes; eauto| |exact IH1].
        apply (in_map erase_con) in Hc. exact Hc.
      + assert (Q : N (idx t) [VCon (tname c) vs]).
        { destruct (Gen t cs Ut Hcs) as (r & R1 & R2 & R3).
          eapply (model_intro P W D N HN); [exact R1|exact R2| |].
          - rewrite R3. apply in_map. exact Hc.
          - exists (fields vs). repeat split.
            + apply fields_shapes. exact IH1.
            + simpl. rewrite map_map. simpl. rewrite <- (inhs_length _ _ Hvs), fields_all. auto.
            + simpl. apply Forall_app. split; auto.
              apply (conds_sat N (fields vs) vs); auto using fields_nth, inhs_length. }
        destruct t; try discriminate; simpl; constructor; auto.
    - intros v a p Ha IH Hp Ut. destruct (IH (Uwhere _ _ Ut)) as [IH1 IH2]. split; auto.
      simpl. apply Forall_app. split; auto. rewrite Forall_map.
      eapply Forall_impl; [|exact Hp]. intros l Hl. apply sat_sub. simpl. auto.
    - split; constructor.
    - intros v vs t ts _ IH1 _ IH2 Ht. simpl in Ht.
      destruct (IH1 (Ht t (or_introl eq_refl))). destruct IH2; auto.
      split; simpl; constructor; auto.
  Qed.

  (** ... and the opposite. *)
  Lemma translated_inh : forall n t v, U t -> hasShape P D v (erase t) ->
    Forall (sat (F P W D N n) N (fun _ => v)) (cond idx t (Var 0)) -> inh v t.
  Proof.
    assert (Step : forall m, (forall t v, U t -> hasShape P D v (erase t) ->
        Forall (sat (F P W D N m) N (fun _ => v)) (cond idx t (Var 0)) -> inh v t) ->
      forall t cs v, U t -> tcons G t = Some cs -> F P W D N (S m) (idx t) [v] -> inh v t).
    { intros m IH t cs v Ut Hcs H.
      destruct (Gen t cs Ut Hcs) as (r & R1 & R2 & R3). simpl in H.
      rewrite R1, R2, R3 in H. destruct H as (cl & Hcl & e & E1 & E2 & E3).
      apply in_map_iff in Hcl. destruct Hcl as (c & <- & Hc). simpl in *.
      injection E2 as <-. rewrite map_map. simpl. set (k := length (tfields c)) in *.
      set (vs := map (fun x => e x) (seq 0 k)).
      assert (Lv : length vs = k) by (unfold vs; rewrite map_length, seq_length; auto).
      assert (Nv : forall j w, nth_error vs j = Some w -> e j = w).
      { intros j w Ew. assert (Lj : j < k) by (rewrite <- Lv; apply nth_error_Some; congruence).
        unfold vs in Ew. rewrite nth_error_map, (nth_error_nth' _ 0) in Ew
          by (rewrite seq_length; auto). rewrite seq_nth in Ew by auto. simpl in Ew. congruence. }
      apply Forall_app in E3. destruct E3 as [B1 B2].
      apply (conds_sat _ e vs) in B1; auto.
      econstructor; eauto.
      - assert (S : forall j t, nth_error (tfields c) j = Some t ->
                  hasShape P D (e j) (erase t)).
        { intros j t' Ej. apply E1. rewrite nth_error_map, Ej. auto. }
        assert (S' : forall j t w, nth_error (tfields c) j = Some t ->
                  nth_error vs j = Some w -> hasShape P D w (erase t))
          by (intros j t' w Ej Ew; rewrite <- (Nv j w Ew); auto).
        assert (Uf : forall f, In f (tfields c) -> U f) by eauto.
        clear - B1 S' Uf IH. induction B1 as [|w f ws fs H _ IHf]; constructor.
        + apply IH; [apply Uf; simpl; auto|apply (S' 0 f w); auto|exact H].
        + apply IHf; [|intros; apply Uf; simpl; auto].
          intros j t w' Ej Ew. exact (S' (S j) t w' Ej Ew).
      - rewrite Forall_forall in *. intros l Hl.
        eapply sat_mono; [intros q us Hq; apply HN; exists m; exact Hq|].
        eapply sat_agree; [eapply Scoped; eauto| |exact (B2 l Hl)].
        intros x Hx. apply Nat.ltb_lt in Hx. unfold fields.
        destruct (nth_error vs x) as [w|] eqn:Ew.
        + rewrite (nth_error_nth _ _ _ Ew). auto.
        + apply nth_error_None in Ew. lia. }
    induction n as [|m IHn]; intros t; induction t as [|a|d|a _|a IHa p]; intros v Ut S H.
    1, 6: inversion S; subst; [constructor|discriminate].
    1, 5: inversion S; subst; [constructor; auto|discriminate].
    1, 2: apply Forall_inv in H; destruct H.
    2: exact (Step m IHn (TData d) _ v Ut eq_refl (Forall_inv H)).
    2: exact (Step m IHn (TList a) _ v Ut eq_refl (Forall_inv H)).
    all: simpl in H; apply Forall_app in H; destruct H as [H1 H2]; constructor;
      [apply IHa; eauto|].
    all: rewrite Forall_map in H2; eapply Forall_impl; [|exact H2]; intros l Hl;
      apply sat_sub in Hl; eapply sat_mono; [|exact Hl]; intros p0 vs H.
    - destruct H.
    - apply HN. exists (Datatypes.S m). exact H.
  Qed.

  Lemma some_height ls r : Forall (sat N N r) ls -> exists n, Forall (sat (F P W D N n) N r) ls.
  Proof.
    induction 1 as [|l ls H _ [n IH]]; [exists 0; auto|].
    assert (Q : exists m, sat (F P W D N m) N r l).
    { destruct l; simpl in H; try (exists 0; exact H). apply HN in H. exact H. }
    destruct Q as [m Q]. exists (max n m). constructor.
    - eapply sat_mono; [|exact Q]. intros ? ?. apply F_mono. lia.
    - eapply Forall_impl; [|exact IH]. intros ?. apply sat_mono. intros ? ?. apply F_mono. lia.
  Qed.

  (** The translation is exact. *)
  Theorem translation t v : U t ->
    (inh v t <-> hasShape P D v (erase t) /\ Forall (sat N N (fun _ => v)) (cond idx t (Var 0))).
  Proof.
    intros Ut. split; [intros; apply inh_translated; auto|]. intros [S H].
    apply some_height in H. destruct H as [n H]. eapply translated_inh; eauto.
  Qed.

  (** An included type can be used instead of the other: nothing to check. *)
  Theorem inclusion a b : included a b -> forall v, inh v a -> inh v b.
  Proof.
    induction 1 as [a|a b p _ IH|a b _ IH]; intros v H; auto.
    - inversion H; subst; auto. discriminate.
    - assert (Q : forall n v, vsize v < n -> inh v (TList a) -> inh v (TList b)).
      { clear v H. induction n as [|n IHn]; intros v L H; [lia|].
        inversion H as [| |t cs c vs Hcs Hc Hvs Hw|]; subst. injection Hcs as <-.
        destruct Hc as [<-|[<-|[]]]; simpl in *.
        - inversion Hvs; subst.
          eapply (InCon (TList b) _ {| tname := 0; tfields := []; twhere := [] |});
            [reflexivity|simpl; auto|constructor|constructor].
        - inversion Hvs as [|x ? ? ? Hx Hr]; subst. inversion Hr as [|r ? ? ? Hr' Hn]; subst.
          inversion Hn; subst.
          eapply (InCon (TList b) _ {| tname := 1; tfields := [b; TList b]; twhere := [] |});
            [reflexivity|simpl; auto| |constructor].
          constructor; auto. constructor; [|constructor]. apply IHn; auto. simpl in L. lia. }
      eauto.
  Qed.
  Corollary inclusion_translated a b v : included a b -> U a -> U b ->
    hasShape P D v (erase a) -> Forall (sat N N (fun _ => v)) (cond idx a (Var 0)) ->
    Forall (sat N N (fun _ => v)) (cond idx b (Var 0)).
  Proof.
    intros I Ua Ub S H. apply translation; auto. eapply inclusion; eauto. apply translation; auto.
  Qed.
End Meaning.
Print Assumptions translation.
