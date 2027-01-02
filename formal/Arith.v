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

(** A part multiplies hypotheses, lines of the certificate that come before, or squares. *)
Inductive used := UHyp (i : nat) | ULine (i : nat) | USquare (p : poly).
Record part := { product : list used; by_ : poly }.
(** Each line is a sum of parts, then rounded. At the end, the last one is absurd. [Either]
    continues with [p <= 0] and with [p >= 1], or with both sides of [a <> b]. *)
Inductive split := SInteger (p : poly) | SUnequal (i : nat).
Inductive cert := End | Line (ps : list part) (c : cert) | Either (s : split) (low high : cert).
Definition sums : list (list part) -> cert := fold_right Line End.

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

Definition said (hyps : list lit) (lines : list constr) (u : used) : option constr :=
  match u with
  | UHyp i => match nth_error hyps i with Some l => constraint l | None => None end
  | ULine i => nth_error lines i
  | USquare p => Some (popp (pmul p p), false)
  end.
Fixpoint get (hyps : list lit) (lines : list constr) (us : list used) : option (list constr) :=
  match us with
  | [] => Some []
  | u :: us => match said hyps lines u, get hyps lines us with
               | Some c, Some cs => Some (c :: cs) | _, _ => None end
  end.

(** What one part adds to a sum that is at most 0, or exactly 0. *)
Definition part_constr (hyps : list lit) (lines : list constr) (p : part) : option constr :=
  match product p, get hyps lines (product p) with
  | [], _ | _, None => None
  | _, Some cs =>
      let sign := match is_constant (by_ p) with Some k => 0 <=? k | None => false end in
      if existsb snd cs || sign
      then Some (pmul (popp (opposite cs)) (by_ p), existsb snd cs) else None
  end.
Fixpoint total (hyps : list lit) (lines : list constr) (ps : list part) : option constr :=
  match ps with
  | [] => Some ([], true)
  | p :: ps => match part_constr hyps lines p, total hyps lines ps with
               | Some a, Some b => Some (fst a ++ fst b, snd a && snd b) | _, _ => None end
  end.

(** Rounding: the unknowns are integers, so [1 <= 2 * x] becomes [1 <= x]. *)
Definition is_number (t : Z * mono) : bool := match snd t with [] => true | _ => false end.
Definition unknowns (p : poly) := filter (fun t => negb (is_number t)) (norm p).
Definition number (p : poly) : Z :=
  fold_right (fun t n => fst t + n) 0 (filter is_number (norm p)).
Definition common (p : poly) : Z := fold_right (fun t g => Z.gcd (fst t) g) 0 (unknowns p).
Definition divided (g : Z) (p : poly) : poly := map (fun t => (fst t / g, snd t)) p.
Definition rounded (c : constr) : constr :=
  let g := common (fst c) in
  if g <=? 1 then c
  else if snd c && negb (number (fst c) mod g =? 0) then ([(1, [])], true)
  else ((- (- number (fst c) / g), []) :: divided g (unknowns (fst c)), snd c).

Lemma split_ok r p : pev r p = number p + pev r (unknowns p).
Proof.
  rewrite <- (pev_norm r p). unfold number, unknowns.
  induction (norm p) as [|[c [|x m]] q IH]; simpl in *; auto; rewrite IH; ring.
Qed.
Lemma divided_ok r g p : (forall t, In t p -> (g | fst t)) -> pev r p = g * pev r (divided g p).
Proof.
  intros H. destruct (Z.eq_dec g 0) as [->|G].
  - induction p as [|[c m] p IH]; simpl; auto. rewrite IH by (intros; apply H; right; auto).
    destruct (H (c, m) (or_introl eq_refl)) as [k K]. simpl in K. rewrite K. ring.
  - induction p as [|[c m] p IH]; simpl; [ring|]. rewrite IH by (intros; apply H; right; auto).
    destruct (H (c, m) (or_introl eq_refl)) as [k K]. simpl in K. subst c.
    rewrite Z.div_mul; auto. ring.
Qed.
Lemma common_ok p t : In t (unknowns p) -> (common p | fst t).
Proof.
  unfold common. induction (unknowns p) as [|u q IH]; simpl; [tauto|]. intros [->|H].
  - apply Z.gcd_divide_l.
  - eapply Z.divide_trans; [apply Z.gcd_divide_r|auto].
Qed.
Lemma rounded_ok r c : csem r c -> csem r (rounded c).
Proof.
  destruct c as [p e]. unfold rounded, csem. simpl. destruct (common p <=? 1) eqn:G; auto.
  apply Z.leb_gt in G. rewrite (split_ok r p), (divided_ok r (common p) _ (common_ok p)).
  set (n := number p). set (v := pev r (divided (common p) (unknowns p))).
  set (g := common p) in *. destruct e; simpl.
  - intros H. assert (N : n = (- v) * g) by lia. rewrite N, Z.mod_mul by lia. simpl.
    fold v. replace (- (- v * g)) with (v * g) by ring. rewrite Z.div_mul by lia. ring.
  - fold v. intros H. assert (v <= - n / g) by (apply Z.div_le_lower_bound; lia). lia.
Qed.

Definition absurd_constr (c : constr) : bool :=
  match is_constant (fst c) with
  | Some k => if snd c then negb (k =? 0) else 0 <? k
  | None => false
  end.
Definition sides (hyps : list lit) (s : split) : option (constr * constr) :=
  match s with
  | SInteger p => Some ((p, false), ((1, []) :: popp p, false))
  | SUnequal i =>
      match nth_error hyps i with
      | Some (LCmp Ne a b) => match constraint (LCmp Lt a b), constraint (LCmp Gt a b) with
                              | Some l, Some h => Some (l, h) | _, _ => None end
      | _ => None
      end
  end.
Fixpoint refutes (hyps : list lit) (lines : list constr) (c : cert) : bool :=
  match c with
  | End => match rev lines with l :: _ => absurd_constr l | [] => false end
  | Line ps c => match total hyps lines ps with
                 | Some l => refutes hyps (lines ++ [rounded l]) c | None => false end
  | Either s low high =>
      match sides hyps s with
      | Some (l, h) => refutes hyps (lines ++ [l]) low && refutes hyps (lines ++ [h]) high
      | None => false
      end
  end.
Definition is_absurd (hyps : list lit) (c : cert) : bool := refutes hyps [] c.

Lemma get_ok A N r hyps lines us cs :
  Forall (sat A N r) hyps -> Forall (csem r) lines ->
  get hyps lines us = Some cs -> Forall (csem r) cs.
Proof.
  intros H L. revert cs. induction us as [|u us IH]; simpl; intros cs; [intros [= <-]; auto|].
  destruct (said hyps lines u) as [c|] eqn:K; [|discriminate].
  destruct (get hyps lines us); [|discriminate]. intros [= <-]. constructor; auto.
  destruct u as [i|i|p]; simpl in K.
  - destruct (nth_error hyps i) eqn:E; [|discriminate]. eapply constraint_ok; eauto.
    rewrite Forall_forall in H. apply H. eapply nth_error_In; eauto.
  - rewrite Forall_forall in L. apply L. eapply nth_error_In; eauto.
  - injection K as <-. unfold csem. simpl. rewrite pev_opp, pev_mul. nia.
Qed.
Lemma sides_ok A N r hyps s l h :
  Forall (sat A N r) hyps -> sides hyps s = Some (l, h) -> csem r l \/ csem r h.
Proof.
  intros H. destruct s as [p|i]; cbn [sides].
  - intros [= <- <-]. unfold csem. simpl. rewrite pev_opp. lia.
  - destruct (nth_error hyps i) as [x|] eqn:E; [|discriminate].
    destruct x as [| | | |o a b]; try discriminate. destruct o; try discriminate.
    destruct (constraint (LCmp Lt a b)) as [l'|] eqn:L; [|discriminate].
    destruct (constraint (LCmp Gt a b)) as [h'|] eqn:G; [|discriminate]. intros [= <- <-].
    assert (S : sat A N r (LCmp Ne a b)).
    { rewrite Forall_forall in H. apply H. eapply nth_error_In; eauto. }
    assert (D : sat A N r (LCmp Lt a b) \/ sat A N r (LCmp Gt a b)) by (simpl in *; lia).
    destruct D; [left|right]; eapply constraint_ok; eauto.
Qed.

Lemma part_ok A N r hyps lines p c :
  Forall (sat A N r) hyps -> Forall (csem r) lines ->
  part_constr hyps lines p = Some c -> csem r c.
Proof.
  intros H L Q. unfold part_constr in Q. destruct (product p) as [|u us] eqn:Ei; [discriminate|].
  destruct (get hyps lines (u :: us)) as [cs|] eqn:G; [|discriminate].
  apply (get_ok A N r) in G; auto. unfold csem.
  destruct (existsb snd cs) eqn:X; simpl in Q.
  - injection Q as <-. simpl. rewrite pev_mul, pev_opp, (opposite_zero r cs); auto; lia.
  - destruct (is_constant (by_ p)) as [k|] eqn:K; [|discriminate].
    destruct (0 <=? k) eqn:S; [|discriminate]. injection Q as <-. simpl.
    rewrite pev_mul, pev_opp, (is_constant_ok r _ _ K). apply (opposite_pos r) in G.
    apply Z.leb_le in S. nia.
Qed.
Lemma csem_le r c : csem r c -> pev r (fst c) <= 0.
Proof. unfold csem. destruct (snd c); lia. Qed.
Lemma total_ok A N r hyps lines ps c :
  Forall (sat A N r) hyps -> Forall (csem r) lines -> total hyps lines ps = Some c -> csem r c.
Proof.
  intros H L. revert c. induction ps as [|p ps IH]; simpl; intros c; [intros [= <-]; reflexivity|].
  destruct (part_constr hyps lines p) as [a|] eqn:P; [|discriminate].
  destruct (total hyps lines ps) as [b|]; [|discriminate]. intros [= <-].
  apply (part_ok A N r) in P; auto. specialize (IH _ eq_refl).
  pose proof (csem_le _ _ P). pose proof (csem_le _ _ IH). unfold csem in *. simpl.
  rewrite pev_app. destruct (snd a), (snd b); simpl; lia.
Qed.

Theorem is_absurd_ok A N r hyps c :
  Forall (sat A N r) hyps -> is_absurd hyps c = true -> False.
Proof.
  intros H. unfold is_absurd. assert (L : Forall (csem r) []) by constructor.
  revert L. generalize (@nil constr) as lines.
  induction c as [|ps c IH|s l IHl h IHh]; cbn [refutes]; intros lines L.
  - destruct (rev lines) as [|l ls] eqn:E; [discriminate|].
    assert (S : csem r l).
    { rewrite Forall_forall in L. apply L. apply in_rev. rewrite E. left. auto. }
    unfold absurd_constr. destruct (is_constant (fst l)) as [k|] eqn:K; [|discriminate].
    apply (is_constant_ok r) in K. unfold csem in S. rewrite K in S. destruct (snd l); intros Q.
    + subst k. discriminate.
    + apply Z.ltb_lt in Q. lia.
  - destruct (total hyps lines ps) as [l|] eqn:T; [|discriminate].
    apply IH. apply Forall_app. split; auto. constructor; auto.
    apply rounded_ok. eapply total_ok; eauto.
  - destruct (sides hyps s) as [[x y]|] eqn:S; [|discriminate].
    intros Q. apply andb_true_iff in Q. destruct Q as [Q1 Q2].
    destruct (sides_ok A N r _ _ _ _ H S);
      [apply (IHl (lines ++ [x]))|apply (IHh (lines ++ [y]))]; auto;
      apply Forall_app; split; auto.
Qed.

(** What is true only for integers, and what rounding must not prove. *)
Definition one_line (k : Z) (i : nat) : list part := [{| product := [UHyp i]; by_ := [(k, [])] |}].
Definition double : expr := EMul (ETerm (Int 2)) (ETerm (Var 0)).
Example parity : is_absurd [LCmp Eq double (ETerm (Int 1))] (sums [one_line 1 0]) = true.
Proof. vm_compute. reflexivity. Qed.
(** [1 <= 2 * x] gives [1 <= x], so not [x <= 0]. *)
Example round_up : is_absurd [LCmp Le (ETerm (Int 1)) double; LCmp Le (ETerm (Var 0)) (ETerm (Int 0))]
  (sums [one_line 1 0; [{| product := [ULine 0]; by_ := [(1, [])] |}; {| product := [UHyp 1]; by_ := [(1, [])] |}]])
  = true.
Proof. vm_compute. reflexivity. Qed.
(** [-1 <= 2 * x] gives [0 <= x], and not [1 <= x]. *)
Example round_negative : is_absurd [LCmp Le (ETerm (Int (-1))) double; LCmp Le (ETerm (Var 0)) (ETerm (Int 0))]
  (sums [one_line 1 0; [{| product := [ULine 0]; by_ := [(1, [])] |}; {| product := [UHyp 1]; by_ := [(1, [])] |}]])
  = false.
Proof. vm_compute. reflexivity. Qed.
(** A square is not negative, and [x <> 0] has two sides. Alone, each of them proves nothing. *)
Definition var0 : expr := ETerm (Var 0).
Definition use u : part := {| product := [u]; by_ := [(1, [])] |}.
Example square : is_absurd [LCmp Lt (EMul var0 var0) (ETerm (Int 0))]
  (sums [[use (UHyp 0); use (USquare [(1, [0%nat])])]]) = true.
Proof. vm_compute. reflexivity. Qed.
Definition two_sides s : cert :=
  Either s (sums [[use (ULine 0); use (UHyp 1)]]) (sums [[use (ULine 0); use (UHyp 2)]]).
Definition zero : expr := ETerm (Int 0).
Example unequal : is_absurd [LCmp Ne var0 zero; LCmp Ge var0 zero; LCmp Le var0 zero]
  (two_sides (SUnequal 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example only_unequal : is_absurd [LCmp Le var0 zero; LCmp Ge var0 zero; LCmp Le var0 zero]
  (two_sides (SUnequal 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example around_one : is_absurd [LCmp Ge var0 zero; LCmp Ge var0 (ETerm (Int 1)); LCmp Le var0 zero]
  (two_sides (SInteger [(1, [0%nat])])) = true.
Proof. vm_compute. reflexivity. Qed.
Example one_side : is_absurd [LCmp Ge var0 zero; LCmp Ge var0 zero; LCmp Le var0 zero]
  (two_sides (SInteger [(1, [0%nat])])) = false.
Proof. vm_compute. reflexivity. Qed.
