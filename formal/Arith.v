(** Certificates for integers, as in [src/kernel/arith.rs]. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax Model.
Open Scope Z_scope.
Arguments Z.mul : simpl never.
Arguments Z.add : simpl never.
Arguments Z.opp : simpl never.

Definition mono := list nat.
Definition poly := list (Z * mono).

Fixpoint mev (r : env) (m : mono) : Z :=
  match m with [] => 1 | x :: m => zval (r x) * mev r m end.
Fixpoint pev (r : env) (p : poly) : Z :=
  match p with [] => 0 | (c, m) :: p => c * mev r m + pev r p end.

Fixpoint minsert x (m : mono) : mono :=
  match m with [] => [x] | y :: m' => if (x <=? y)%nat then x :: m else y :: minsert x m' end.
Definition msort (m : mono) := fold_right minsert [] m.
Fixpoint pinsert c m (p : poly) : poly :=
  match p with
  | [] => [(c, m)]
  | (d, n) :: p => if list_eq_dec Nat.eq_dec m n then (c + d, n) :: p else (d, n) :: pinsert c m p
  end.
Definition norm (p : poly) : poly := fold_right (fun '(c, m) q => pinsert c (msort m) q) [] p.
Definition scale c (m : mono) (p : poly) : poly := map (fun '(d, n) => (c * d, m ++ n)) p.
Definition pmul (p q : poly) : poly := flat_map (fun '(c, m) => scale c m q) p.
Definition popp := scale (-1) [].

Lemma mev_insert r x m : mev r (minsert x m) = zval (r x) * mev r m.
Proof. induction m; simpl; auto. destruct (x <=? a)%nat; simpl; auto. rewrite IHm. ring. Qed.
Lemma mev_sort r m : mev r (msort m) = mev r m.
Proof. induction m; simpl; auto. rewrite mev_insert, IHm. auto. Qed.
Lemma mev_app r m n : mev r (m ++ n) = mev r m * mev r n.
Proof. induction m; simpl; [ring|]. rewrite IHm. ring. Qed.
Lemma pev_insert r c m p : pev r (pinsert c m p) = c * mev r m + pev r p.
Proof.
  induction p as [|[d n] p IH]; simpl; auto.
  destruct (list_eq_dec Nat.eq_dec m n); subst; simpl; [ring|]. rewrite IH. ring.
Qed.
Lemma pev_norm r p : pev r (norm p) = pev r p.
Proof. induction p as [|[c m] p IH]; simpl; auto. rewrite pev_insert, mev_sort, IH. auto. Qed.
Lemma pev_app r p q : pev r (p ++ q) = pev r p + pev r q.
Proof. induction p as [|[c m] p IH]; simpl; auto. rewrite IH. ring. Qed.
Lemma pev_scale r c m p : pev r (scale c m p) = c * mev r m * pev r p.
Proof.
  unfold scale. induction p as [|[d n] p IH]; simpl; [ring|]. rewrite IH, mev_app. ring.
Qed.
Lemma pev_mul r p q : pev r (pmul p q) = pev r p * pev r q.
Proof.
  unfold pmul. induction p as [|[c m] p IH]; simpl; auto. rewrite pev_app, pev_scale, IH. ring.
Qed.
Lemma pev_opp r p : pev r (popp p) = - pev r p.
Proof. unfold popp. rewrite pev_scale. simpl. ring. Qed.

(** An expression is a polynomial, unless it contains data. *)
Fixpoint poly_of (e : expr) : option poly :=
  match e with
  | ETerm (Var x) => Some [(1, [x])]
  | ETerm (Int z) => Some [(z, [])]
  | ETerm (Con _ _) => None
  | EAdd a b => match poly_of a, poly_of b with Some p, Some q => Some (p ++ q) | _, _ => None end
  | ESub a b =>
      match poly_of a, poly_of b with Some p, Some q => Some (p ++ popp q) | _, _ => None end
  | EMul a b => match poly_of a, poly_of b with Some p, Some q => Some (pmul p q) | _, _ => None end
  end.
Lemma poly_of_ok r e p : poly_of e = Some p -> pev r p = eeval r e.
Proof.
  revert p. induction e as [t|a IHa b IHb|a IHa b IHb|a IHa b IHb]; simpl; intros p.
  - destruct t; intros [= <-]; simpl; ring.
  - destruct (poly_of a), (poly_of b); intros [= <-]. rewrite pev_app, IHa, IHb; auto.
  - destruct (poly_of a), (poly_of b); intros [= <-]. rewrite pev_app, pev_opp, IHa, IHb; auto; ring.
  - destruct (poly_of a), (poly_of b); intros [= <-]. rewrite pev_mul, IHa, IHb; auto.
Qed.

(** A constraint is [p <= 0], or [p = 0] when the boolean is true. *)
Definition constr := (poly * bool)%type.
Definition csem r (c : constr) : Prop := if snd c then pev r (fst c) = 0 else pev r (fst c) <= 0.
Definition constraint (l : lit) : option constr :=
  match l with
  | LCmp o a b =>
      match poly_of a, poly_of b with
      | Some p, Some q =>
          match o with
          | Ne => None
          | Eq => Some (p ++ popp q, true)
          | Le => Some (p ++ popp q, false)
          | Lt => Some ((1, []) :: p ++ popp q, false)
          | Ge => Some (q ++ popp p, false)
          | Gt => Some ((1, []) :: q ++ popp p, false)
          end
      | _, _ => None
      end
  | _ => None
  end.
Lemma constraint_ok A N r l c : constraint l = Some c -> sat A N r l -> csem r c.
Proof.
  destruct l; simpl; try discriminate.
  destruct (poly_of a) as [p|] eqn:Ea; [|discriminate].
  destruct (poly_of b) as [q|] eqn:Eb; [|discriminate].
  apply (poly_of_ok r) in Ea. apply (poly_of_ok r) in Eb.
  destruct o; intros [= <-]; unfold csem; simpl; intros H;
    rewrite pev_app, pev_opp, Ea, Eb; lia.
Qed.

(** The product of the opposites. *)
Fixpoint opposite (cs : list constr) : poly :=
  match cs with [] => [(1, [])] | c :: cs => pmul (popp (fst c)) (opposite cs) end.
Lemma opposite_pos r cs : Forall (csem r) cs -> 0 <= pev r (opposite cs).
Proof.
  induction 1 as [|[p b] cs H _ IH]; simpl; [lia|]. rewrite pev_mul, pev_opp.
  apply Z.mul_nonneg_nonneg; auto. destruct b; unfold csem in H; simpl in *; lia.
Qed.
Lemma opposite_zero r cs :
  Forall (csem r) cs -> existsb snd cs = true -> pev r (opposite cs) = 0.
Proof.
  induction 1 as [|[p b] cs H _ IH]; simpl; [discriminate|]. rewrite pev_mul, pev_opp.
  destruct b; unfold csem in H; simpl in *.
  - intros _. rewrite H. ring.
  - intros E. rewrite IH; auto. ring.
Qed.

Record part := { product : list nat; by_ : poly }.
Definition cert := list part.

Definition is_constant (p : poly) : option Z :=
  match filter (fun '(c, _) => negb (c =? 0)) (norm p) with
  | [] => Some 0 | [(c, [])] => Some c | _ => None
  end.
Lemma is_constant_ok r p c : is_constant p = Some c -> pev r p = c.
Proof.
  unfold is_constant. rewrite <- (pev_norm r p).
  assert (H : pev r (norm p) = pev r (filter (fun '(c, _) => negb (c =? 0)) (norm p))).
  { induction (norm p) as [|[d m] q IH]; simpl; auto.
    destruct (d =? 0) eqn:E; simpl; rewrite IH; auto. apply Z.eqb_eq in E. subst. ring. }
  rewrite H. destruct (filter _ _) as [|[d [|]] [|]]; intros [= <-]; simpl; ring.
Qed.

Fixpoint get (hyps : list lit) (is : list nat) : option (list constr) :=
  match is with
  | [] => Some []
  | i :: is =>
      match nth_error hyps i with
      | Some l => match constraint l, get hyps is with
                  | Some c, Some cs => Some (c :: cs) | _, _ => None end
      | None => None
      end
  end.

(** What one part adds to a sum that is at most 0. *)
Definition part_poly (hyps : list lit) (p : part) : option poly :=
  match product p, get hyps (product p) with
  | [], _ | _, None => None
  | _, Some cs =>
      let sign := match is_constant (by_ p) with Some k => 0 <=? k | None => false end in
      if existsb snd cs || sign then Some (pmul (popp (opposite cs)) (by_ p)) else None
  end.
Fixpoint total (hyps : list lit) (c : cert) : option poly :=
  match c with
  | [] => Some []
  | p :: c => match part_poly hyps p, total hyps c with
              | Some a, Some b => Some (a ++ b) | _, _ => None end
  end.
Definition is_absurd (hyps : list lit) (c : cert) : bool :=
  match total hyps c with
  | Some p => match is_constant p with Some k => 0 <? k | None => false end
  | None => false
  end.

Lemma get_ok A N r hyps is cs :
  Forall (sat A N r) hyps -> get hyps is = Some cs -> Forall (csem r) cs.
Proof.
  intros H. revert cs. induction is as [|i is IH]; simpl; intros cs; [intros [= <-]; auto|].
  destruct (nth_error hyps i) eqn:E; [|discriminate].
  destruct (constraint l) eqn:C; [|discriminate].
  destruct (get hyps is); [|discriminate]. intros [= <-]. constructor; auto.
  eapply constraint_ok; eauto. rewrite Forall_forall in H. apply H. eapply nth_error_In; eauto.
Qed.

Theorem is_absurd_ok A N r hyps c :
  Forall (sat A N r) hyps -> is_absurd hyps c = true -> False.
Proof.
  intros H. unfold is_absurd. destruct (total hyps c) as [p|] eqn:T; [|discriminate].
  assert (Hp : pev r p <= 0).
  { revert p T. induction c as [|q c IH]; simpl; intros p; [intros [= <-]; simpl; lia|].
    destruct (part_poly hyps q) as [a|] eqn:Q; [|discriminate].
    destruct (total hyps c); [|discriminate]. intros [= <-]. rewrite pev_app.
    assert (pev r a <= 0); [|specialize (IH _ eq_refl); lia].
    unfold part_poly in Q. destruct (product q) as [|i is] eqn:Ei; [discriminate|].
    destruct (get hyps (i :: is)) as [cs|] eqn:G; [|discriminate].
    apply (get_ok A N r) in G; auto.
    destruct (existsb snd cs) eqn:X; simpl in Q.
    - injection Q as <-. rewrite pev_mul, pev_opp, (opposite_zero r cs); auto; lia.
    - destruct (is_constant (by_ q)) as [k|] eqn:K; [|discriminate].
      destruct (0 <=? k) eqn:S; [|discriminate]. injection Q as <-.
      rewrite pev_mul, pev_opp, (is_constant_ok r _ _ K). apply (opposite_pos r) in G.
      apply Z.leb_le in S. nia. }
  destruct (is_constant p) as [k|] eqn:K; [|discriminate].
  apply (is_constant_ok r) in K. intros L. apply Z.ltb_lt in L. lia.
Qed.
