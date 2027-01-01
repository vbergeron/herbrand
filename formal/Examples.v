(** Proofs given to the checker: right ones, then forged ones. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax Model Arith Kernel Soundness Main Types Script.
Open Scope nat_scope.

Notation "'v' x" := (Var x) (at level 9).
Definition ev x := ETerm (Var x).
Definition en z := ETerm (Int z).
Definition nil_ := Con 0 [].
Definition cons_ a l := Con 1 [a; l].
Definition c i k : part := {| product := [UHyp i]; by_ := [(k, [])] |}.
(** A chain of steps that leave one sequent, then a last proof. *)
Fixpoint chain (l : list step) (p : proof) : proof :=
  match l with [] => p | a :: l => Node a [chain l p] end.
Definition last a := Node a [].
Definition rule n l := {| rinput := false; rlevel := n; rclauses := l |}.
Definition st a b e g := {| svars := a; shyps := b; sexs := e; sgoals := g |}.
Definition cl a b d := {| cvars := a; chead := b; cbody := d |}.

(** ** [even], by steps of 2, and induction on a derivation *)
Definition even_p : program := {| pdatas := []; prels := [rule 0
  [cl [] [Int 0] [];
   cl [SInt; SInt] [v 0]
      [LCmp Eq (ev 1) (ESub (ev 0) (en 2)); LCmp Le (en 0) (ev 1); LAtom 0 [v 1]]]] |}.
(** [even(n), k = n + 1 -> not even(k)] *)
Definition alternate :=
  st [SInt; SInt] [LAtom 0 [v 0]; LCmp Eq (ev 1) (EAdd (ev 0) (en 1))] [] [LNo 0 [v 1]].
Definition alternate_with (inst : list term) (evs : list evidence) :=
  Node (Split (LAtom 0 [v 1])) [
    Node (Unfold 0) [
      chain [Subst 3 false] (Node (Unfold 2) [
        chain [Subst 4 false] (last (Absurd (sums [[c 1 (-1)]])));
        chain [Subst 4 false] (last (Absurd (sums [[c 6 1; c 5 1; c 1 1]])))]);
      chain [Subst 3 false] (Node (Unfold 2) [
        chain [Subst 7 false] (last (Absurd (sums [[c 5 1; c 4 1; c 1 (-1)]])));
        chain [Subst 7 false; Use (SInd ESame ESame) inst evs] (last (Contradiction 10 11))])];
    last (Exact [] [EHyp 2])].
Definition by_ih := EArith (map sums [[[c 0 1; c 9 (-1); c 2 (-1); c 5 1]]; [[c 0 1; c 9 1; c 2 1; c 5 (-1)]]]).
Example alternate_ok : prove even_p [] alternate (Some (MDeriv 0))
  (alternate_with [v 3; v 5] [EHyp 6; by_ih]) = true.
Proof. vm_compute. reflexivity. Qed.

(** So it is true, by the theorem and not by looking at [even]. *)
Corollary alternate_true W D N : model even_p W D N -> valid even_p D N alternate.
Proof. intros H. eapply prove_ok; [exact H|constructor|exact alternate_ok]. Qed.

(** The same proof as a script: facts are named by what they say, and the solver,
    here a list of guesses, finds the arithmetic. *)
Definition guess (l : list (list cert)) (hs : list lit) (g : lit) : option (list cert) :=
  find (fun cs => holds (map plain hs) g (EArith cs)) l.
Definition guess_absurd (l : list cert) (hs : list lit) : option cert := find (is_absurd hs) l.
Fixpoint tactics (l : list tactic) (sc : script) : script :=
  match l with [] => sc | t :: l => Do t [tactics l sc] end.
Definition even a := LAtom 0 [a].
Definition alternate_script (last_step : script) :=
  Do (TSplit (even (v 1))) [
    Do (TOpen (even (v 0))) [
      tactics [TSubst (LEq (v 0) (Int 0)) false] (Do (TOpen (even (v 1))) [
        tactics [TSubst (LEq (v 1) (Int 0)) false] (Do TAbsurd []);
        tactics [TSubst (LEq (v 1) (v 2)) false] (Do TAbsurd [])]);
      tactics [TSubst (LEq (v 0) (v 2)) false] (Do (TOpen (even (v 1))) [
        tactics [TSubst (LEq (v 1) (Int 0)) false] (Do TAbsurd []);
        tactics [TSubst (LEq (v 1) (v 4)) false; TUse OnHypothesis [v 3; v 5]] last_step])];
    Do (TDone []) []].
Definition run_alternate m sc := remaining even_p []
  (guess (map (map sums) [[[[c 0 1; c 9 (-1); c 2 (-1); c 5 1]]; [[c 0 1; c 9 1; c 2 1; c 5 (-1)]]]]))
  (guess_absurd (map sums [[[c 1 (-1)]]; [[c 6 1; c 5 1; c 1 1]]; [[c 5 1; c 4 1; c 1 (-1)]]]))
  (start alternate m) sc.
Example alternate_scripted :
  run_alternate (Some (MDeriv 0)) (alternate_script (Do (TContradiction 0 [v 5]) [])) = Some [].
Proof. vm_compute. reflexivity. Qed.
(** With [?], one sequent is left; its last fact is what the hypothesis gave. *)
Example alternate_unfinished :
  option_map (map (fun s => (nth 11 (map snd (hyps s)) (even (v 0)), goals s)))
    (run_alternate (Some (MDeriv 0)) (alternate_script Hole)) =
  Some [(LNo 0 [v 5], [LNo 0 [v 4]])].
Proof. vm_compute. reflexivity. Qed.
Example alternate_needs_induction :
  run_alternate None (alternate_script (Do (TContradiction 0 [v 5]) [])) = None.
Proof. vm_compute. reflexivity. Qed.

(** The same proof without induction, or by another one. *)
Example no_induction : prove even_p [] alternate None
  (alternate_with [v 3; v 5] [EHyp 6; by_ih]) = false.
Proof. vm_compute. reflexivity. Qed.

(** Forged: the hypothesis applied to the derivation itself "proves" [n = 7]. *)
Definition seven := st [SInt] [LAtom 0 [v 0]] [] [LCmp Eq (ev 0) (en 7)].
Example same_derivation : prove even_p [] seven (Some (MDeriv 0))
  (chain [Use (SInd ESame ESame) [v 0] [EHyp 0]] (last (Exact [] [EHyp 1]))) = false.
Proof. vm_compute. reflexivity. Qed.
(** Forged: a derivation built during the proof is not a smaller one. *)
Example rebuilt : prove even_p [] seven (Some (MDeriv 0))
  (chain [Use (SCase 0 0) [] []; Use (SInd ESame ESame) [Int 0] [EHyp 1]]
    (last (Absurd (sums [[c 2 (-1)]])))) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Types with a condition: [[Nat]] and [[Percent]] as relations *)
Definition lists_p : program := {| pdatas := []; prels :=
  [rule 0 [cl [] [nil_] [];
           cl [SInt; SList SInt] [cons_ (v 0) (v 1)] [LCmp Le (en 0) (ev 0); LAtom 0 [v 1]]];
   rule 0 [cl [] [nil_] [];
           cl [SInt; SList SInt] [cons_ (v 0) (v 1)]
              [LCmp Le (en 0) (ev 0); LCmp Le (ev 0) (en 100); LAtom 1 [v 1]]];
   rule 0 [cl [] [nil_; Int 0] [];
           cl [SInt; SList SInt; SInt; SInt] [cons_ (v 0) (v 1); v 2]
              [LAtom 2 [v 1; v 3]; LCmp Eq (ev 2) (EAdd (ev 0) (ev 3))]]] |}.
(** A [[Percent]] is a [[Nat]]: an ordinary law. *)
Definition included := st [SList SInt] [LAtom 1 [v 0]] [] [LAtom 0 [v 0]].
Definition included_proof := Node (Unfold 0) [
  chain [Subst 1 false; Use (SCase 0 0) [] []] (last (Exact [] [EHyp 2]));
  chain [Subst 1 false; Use (SInd ESame ESame) [v 2] [EHyp 4];
         Use (SCase 0 1) [v 1; v 2] [EHyp 2; EHyp 5]] (last (Exact [] [EHyp 6]))].
(** The total of a [[Nat]] is a [Nat]. *)
Definition positive := st [SList SInt; SInt] [LAtom 0 [v 0]; LAtom 2 [v 0; v 1]] []
                          [LCmp Le (en 0) (ev 1)].
Definition positive_proof := Node (Unfold 0) [
  chain [Subst 2 false] (Node (Unfold 1) [
    chain [Subst 4 false] (last (Exact [] [EArith (map sums [[[c 0 1]]])]));
    last (Clash 3)]);
  chain [Subst 2 false] (Node (Unfold 1) [
    last (Clash 5);
    chain [Inject 5; Subst 9 true; Subst 10 true; Subst 6 true;
           Use (SInd ESame ESame) [v 3; v 7] [EHyp 4; EHyp 7]]
      (last (Exact [] [EArith (map sums [[[c 0 1; c 9 (-1); c 4 1; c 12 1]]])]))])].
Example lists_ok : prove_all lists_p []
  [(included, Some (MDeriv 0), included_proof); (positive, Some (MDeriv 0), positive_proof)] = true.
Proof. vm_compute. reflexivity. Qed.
(** The other inclusion is false, and the same proof is refused. *)
Example not_included : prove lists_p []
  (st [SList SInt] [LAtom 0 [v 0]] [] [LAtom 1 [v 0]]) (Some (MDeriv 0)) (Node (Unfold 0) [
  chain [Subst 1 false; Use (SCase 1 0) [] []] (last (Exact [] [EHyp 2]));
  chain [Subst 1 false; Use (SInd ESame ESame) [v 2] [EHyp 3];
         Use (SCase 1 1) [v 1; v 2] [EHyp 2; EHyp 2; EHyp 4]] (last (Exact [] [EHyp 5]))]) = false.
Proof. vm_compute. reflexivity. Qed.

(** These relations are the ones that the translation generates, so they mean what
    the types mean. This also shows that the hypotheses of [translation] hold. *)
Definition Nat_ := TWhere TInt [LCmp Le (en 0) (ev 0)].
Definition Percent := TWhere Nat_ [LCmp Le (ev 0) (en 100)].
Definition index (t : ty) : nat := match t with TList (TWhere (TWhere _ _) _) => 1 | _ => 0 end.
Definition no_decls : decls := fun _ => [].
Lemma generated a cs : a = Nat_ \/ a = Percent -> tcons no_decls (TList a) = Some cs ->
  nth_error (prels lists_p) (index (TList a)) = Some (rule 0 (map (type_case index) cs)).
Proof. intros [->| ->] [= <-]; reflexivity. Qed.
Theorem lists_mean W D N a w : model lists_p W D N -> a = Nat_ \/ a = Percent ->
  (inh D N no_decls w (TList a) <->
   hasShape lists_p D w (SList SInt) /\ N (index (TList a)) [w]).
Proof.
  intros HN Ha.
  set (U t := t = TInt \/ t = Nat_ \/ t = Percent \/ t = TList Nat_ \/ t = TList Percent).
  assert (Lists : forall t cs, U t -> tcons no_decls t = Some cs ->
            exists b, t = TList b /\ (b = Nat_ \/ b = Percent)).
  { intros t cs [->|[->|[->|[->| ->]]]] E; try discriminate; eauto. }
  assert (T : inh D N no_decls w (TList a) <->
    hasShape lists_p D w (erase (TList a)) /\
    Forall (sat N N (fun _ => w)) (cond index (TList a) (Var 0))).
  { apply (translation lists_p W D N no_decls HN U index).
    - intros t cs cc f Ut E I F. destruct (Lists _ _ Ut E) as (b & -> & B).
      injection E as <-. unfold U.
      destruct I as [<-|[<-|[]]]; [destruct F|destruct F as [<-|[<-|[]]]];
        destruct B as [->| ->]; auto 6.
    - intros b p [E|[E|[E|[E|E]]]]; try discriminate; injection E as -> _; unfold U; auto.
    - intros t cs Ut E. destruct (Lists _ _ Ut E) as (b & -> & B). injection E as <-. reflexivity.
    - intros t cs Ut E. destruct (Lists _ _ Ut E) as (b & -> & B).
      eexists. split; [apply generated; eauto|]. split; reflexivity.
    - intros t cs cc l Ut E I L. destruct (Lists _ _ Ut E) as (b & -> & B).
      injection E as <-. destruct I as [<-|[<-|[]]]; destruct L.
    - unfold U. destruct Ha as [->| ->]; auto 6. }
  rewrite T. simpl. replace (erase a) with SInt by (destruct Ha as [->| ->]; reflexivity).
  split; intros [H1 H2]; split; auto. exact (Forall_inv H2).
Qed.

(** ** Counting down: [sum(n)] exists for each [n >= 0] *)
Definition sum_p : program := {| pdatas := []; prels := [rule 0
  [cl [] [Int 0; Int 0] [];
   cl [SInt; SInt; SInt; SInt] [v 0; v 1]
      [LCmp Eq (ev 2) (ESub (ev 0) (en 1)); LCmp Le (en 0) (ev 2); LAtom 0 [v 2; v 3];
       LCmp Eq (ev 1) (EAdd (ev 0) (ev 3))]]] |}.
Definition low := EArith (map sums [[[c 0 1; c 4 (-1); c 3 1]]]).
Definition high := EArith (map sums [[[c 0 1; c 4 1]]]).
Definition sum_exists hyps := st [SInt] hyps [SInt] [LAtom 0 [v 0; v 1]].
Definition sum_proof evs := Node (Split (LCmp Eq (ev 0) (en 0))) [
  chain [Replace 0 (Int 0) (EHyp 1); Use (SCase 0 0) [] []] (last (Exact [Int 0] [EHyp 2]));
  Node (Unequal 1) [
    last (Absurd (sums [[c 0 1; c 2 1]]));
    chain [Let (ESub (ev 0) (en 1)); Use (SInd low high) [v 2] evs; Let (EAdd (ev 0) (ev 3));
           Use (SCase 0 1) [v 0; v 4; v 2; v 3] [EHyp 3; low; EHyp 4; EHyp 5]]
      (last (Exact [v 4] [EHyp 6]))]].
Example sum_ok : prove sum_p [] (sum_exists [LCmp Le (en 0) (ev 0)]) (Some (MInt 0))
  (sum_proof [low]) = true.
Proof. vm_compute. reflexivity. Qed.
(** Below 0 there is no sum: without [n >= 0], the law is false. *)
Example sum_below_zero : prove sum_p [] (sum_exists [LCmp Eq (en 0) (en 0)]) (Some (MInt 0))
  (sum_proof [EArith (map sums [[[c 0 1]]; [[c 0 1]]])]) = false.
Proof. vm_compute. reflexivity. Qed.

(** Forged: going down for ever, below 0, "proves" [0 = 1]. *)
Example no_lower_bound : prove sum_p [] (st [SInt] [] [] [LCmp Eq (en 0) (en 1)]) (Some (MInt 0))
  (chain [Let (ESub (ev 0) (en 1)); Use (SInd ESame (EArith (map sums [[[c 0 1; c 1 1]]]))) [v 1] []]
    (last (Exact [] [EHyp 1]))) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** [examples/pricing.herbrand] *)
Definition line q p := Con 2 [q; p].
Definition Vip := Con 10 [].
Definition Standard := Con 11 [].
Definition Person := SOpaque 0.
Definition Segment := SData 0.
Definition Lines := SList (SData 1).
Definition qp q p := EMul (ev q) (ev p).
Definition pricing : program :=
  {| pdatas := [[(10, []); (11, [])]; [(2, [SInt; SInt])]]; prels :=
  [ {| rinput := true; rlevel := 0; rclauses := [] |};                      (* 0: client *)
    rule 0 [cl [SInt] [v 0; Int 0] [LCmp Ge (ev 0) (en 50)];                (* 1: shipping *)
            cl [SInt] [v 0; Int 5] [LCmp Lt (ev 0) (en 50)]];
    rule 1 [cl [Person] [v 0; Int 10] [LAtom 0 [v 0; Vip]];                 (* 2: discount *)
            cl [Person] [v 0; Int 0] [LAtom 0 [v 0; Standard]; LNo 0 [v 0; Vip]]];
    rule 0 [cl [] [nil_; Int 0] [];                                         (* 3: total *)
            cl [SInt; SInt; Lines; SInt; SInt] [cons_ (line (v 0) (v 1)) (v 2); v 3]
               [LAtom 3 [v 2; v 4]; LCmp Eq (ev 3) (EAdd (qp 0 1) (ev 4))]];
    rule 0 [cl [Lines] [nil_; v 0; v 0] [];                                 (* 4: append *)
            cl [SData 1; Lines; Lines; Lines] [cons_ (v 0) (v 1); v 2; cons_ (v 0) (v 3)]
               [LAtom 4 [v 1; v 2; v 3]]]] |}.
Definition always := EArith (map sums [[[c 0 1]]]).
Definition equal := EArith (map sums [[[c 0 1]]; [[c 0 1]]]).

Definition shipping_bounded :=
  st [SInt] [] [SInt] [LAtom 1 [v 0; v 1]; LCmp Le (ev 1) (en 5)].
Definition shipping_proof := Node (Split (LCmp Ge (ev 0) (en 50))) [
  chain [Use (SCase 1 0) [v 0] [EHyp 0]] (last (Exact [Int 0] [EHyp 1; always]));
  chain [Use (SCase 1 1) [v 0] [EHyp 0]] (last (Exact [Int 5] [EHyp 1; always]))].

Definition vip_gets_ten := st [Person] [LAtom 0 [v 0; Vip]] [] [LAtom 2 [v 0; Int 10]].
Definition vip_proof := chain [Use (SCase 2 0) [v 0] [EHyp 0]] (last (Exact [] [EHyp 1])).

(** The promise [discount(c: Person): Int?] *)
Definition discount_once := st [Person; SInt; SInt] [LAtom 2 [v 0; v 1]; LAtom 2 [v 0; v 2]] []
                               [LCmp Eq (ev 1) (ev 2)].
Definition once_proof := Node (Unfold 0) [
  chain [Subst 2 true; Subst 3 false] (Node (Unfold 1) [
    chain [Subst 6 false] (last (Exact [] [equal]));
    chain [Subst 5 true] (last (Contradiction 4 8))]);
  chain [Subst 2 true; Subst 3 false] (Node (Unfold 1) [
    chain [Subst 6 true] (last (Contradiction 8 5));
    chain [Subst 7 false] (last (Exact [] [equal]))])].

(** The promise [total(ls: [Line]): Int] *)
Definition total_exists := st [Lines] [] [SInt] [LAtom 3 [v 0; v 1]].
Definition total_proof := Node (Cases 0) [
  chain [Subst 0 false; Use (SCase 3 0) [] []] (last (Exact [Int 0] [EHyp 1]));
  chain [Cases 2; Subst 0 false; Subst 1 false; Use (SInd ESame ESame) [v 3] [];
         Let (EAdd (qp 4 5) (ev 6));
         Use (SCase 3 1) [v 4; v 5; v 3; v 7; v 6] [EHyp 2; EHyp 3]]
    (last (Exact [v 7] [EHyp 4]))].

(** [total(a ++ b) = total(a) + total(b)] *)
Definition total_concat := st [Lines; Lines] [] [Lines; SInt; SInt; SInt]
  [LAtom 4 [v 0; v 1; v 2]; LAtom 3 [v 2; v 3]; LAtom 3 [v 0; v 4]; LAtom 3 [v 1; v 5];
   LCmp Eq (ev 3) (EAdd (ev 4) (ev 5))].
Definition concat_proof := Node (Cases 0) [
  chain [Subst 0 false; Use (SLaw 3) [v 1] []; Use (SCase 4 0) [v 1] []; Use (SCase 3 0) [] []]
    (last (Exact [v 1; v 6; Int 0; v 6] [EHyp 2; EHyp 1; EHyp 3; EHyp 1; equal]));
  chain [Cases 6; Subst 0 false; Subst 1 false; Use (SInd ESame ESame) [v 7; v 1] [];
         Let (EAdd (qp 8 9) (ev 11)); Let (EAdd (qp 8 9) (ev 12));
         Use (SCase 4 1) [line (v 8) (v 9); v 7; v 1; v 10] [EHyp 2];
         Use (SCase 3 1) [v 8; v 9; v 10; v 14; v 11] [EHyp 3; EHyp 7];
         Use (SCase 3 1) [v 8; v 9; v 7; v 15; v 12] [EHyp 4; EHyp 8]]
    (last (Exact [cons_ (line (v 8) (v 9)) (v 10); v 14; v 15; v 13]
      [EHyp 9; EHyp 10; EHyp 11; EHyp 5;
       EArith (map sums [[[c 0 1; c 8 (-1); c 9 1; c 7 (-1)]]; [[c 0 1; c 8 1; c 9 (-1); c 7 1]]])]))].

Example pricing_ok : prove_all pricing []
  [(shipping_bounded, None, shipping_proof); (vip_gets_ten, None, vip_proof);
   (discount_once, None, once_proof); (total_exists, Some (MData 0), total_proof);
   (total_concat, Some (MData 0), concat_proof)] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Other forged proofs, one for each guard *)
(** The unknown of the goal is not a value: the type [Person] may be empty. *)
Example unknown_witness : prove pricing [] (st [] [] [Person] [LEq (v 0) (v 0)]) None
  (last (Exact [v 0] [ESame])) = false.
Proof. vm_compute. reflexivity. Qed.
(** Nobody knows how an input is produced. *)
Example unfold_input : prove pricing [] (st [Person] [LAtom 0 [v 0; Vip]] []
  [LAtom 0 [v 0; Standard]]) None (Node (Unfold 0) []) = false.
Proof. vm_compute. reflexivity. Qed.
(** A symbol has no list of values. *)
Example cases_symbol : prove pricing [] (st [Person] [] [] [LNe (v 0) (v 0)]) None
  (Node (Cases 0) []) = false.
Proof. vm_compute. reflexivity. Qed.
(** Each constructor needs a proof. *)
Example missing_case : prove pricing [] (st [Segment] [] [] [LEq (v 0) Vip]) None
  (Node (Cases 0) [chain [Subst 0 false] (last (Exact [] [ESame]))]) = false.
Proof. vm_compute. reflexivity. Qed.
(** A value of the wrong shape. *)
Example wrong_shape : prove pricing [] (st [] [] [SInt] [LEq (v 0) (v 0)]) None
  (last (Exact [Vip] [ESame])) = false.
Proof. vm_compute. reflexivity. Qed.
(** Induction on data for the value itself, or for a value that is not a part. *)
Example same_value : prove pricing [] total_exists (Some (MData 0))
  (chain [Use (SInd ESame ESame) [v 0] []] (last (Exact [v 2] [EHyp 0]))) = false.
Proof. vm_compute. reflexivity. Qed.
(** A law that has not been proved yet. *)
Example later_law : prove pricing [] total_concat (Some (MData 0)) concat_proof = false.
Proof. vm_compute. reflexivity. Qed.
(** [x <= 0] multiplied by -1. *)
Example negative_part : prove pricing [] (st [SInt] [LCmp Le (ev 0) (en 0)] []
  [LCmp Ge (ev 0) (en 0)]) None (last (Exact [] [EArith (map sums [[[c 0 1; c 1 (-1)]]])])) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** The hypotheses of the theorems are satisfied: the statements above hold. *)
Lemma pricing_stratified : stratified pricing.
Proof.
  intros p r cc l E Hc Hl. unfold level.
  repeat (destruct p as [|p]; [injection E as <-; simpl in Hc;
    repeat (destruct Hc as [<-|Hc]; [simpl in Hl; repeat (destruct Hl as [<-|Hl]; [simpl; lia|]);
      destruct Hl|]); destruct Hc|]).
  destruct p; discriminate.
Qed.
Theorem pricing_true W D : exists N, model pricing W D N /\
  Forall (valid pricing D N)
    [shipping_bounded; vip_gets_ten; discount_once; total_exists; total_concat].
Proof.
  destruct (model_exists pricing W D pricing_stratified) as [N HN]. exists N. split; auto.
  exact (prove_all_ok pricing W D N HN _ [] (Forall_nil _) pricing_ok).
Qed.
Print Assumptions pricing_true.
