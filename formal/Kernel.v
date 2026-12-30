(** The kernel, as a program that checks proofs. One function, [step], says what
    each step needs and what it leaves to prove. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Require Import Syntax Model Arith.
Open Scope nat_scope.

(** A hypothesis [p ts] is a derivation. During an induction on a derivation, its
    mark says how it compares with that one. *)
Inductive mark :=
| Plain           (* nothing is known *)
| Upto            (* the derivation itself, or a smaller one *)
| Below.          (* a strictly smaller one *)
Notation hyp := (mark * lit)%type.

Inductive measure :=
| MData (x : nat)     (* the size of a value *)
| MInt (x : nat)      (* an integer that stays at least 0 *)
| MDeriv (i : nat).   (* the height of the derivation of hypothesis [i] *)

(** The induction hypothesis is the whole statement. [ih_bound] is the present
    value of the variable. *)
Record ih := { ih_st : statement; ih_by : measure; ih_bound : term }.

(** [ctx]: the shape of each variable; [None] for those that the goal asks for,
    which are [ex0], [ex0 + 1]... *)
Record sequent :=
  { ctx : list (option shape); hyps : list hyp;
    ex0 : nat; exs : list shape; goals : list lit; hi : option ih }.

Inductive evidence :=
| EHyp (i : nat) | ESame | EClash | EArith (cs : list cert).

Inductive source :=
| SCase (p i : nat)               (* a case of a relation *)
| SLaw (i : nat)                  (* a law or a given *)
| SInd (low high : evidence).     (* the induction hypothesis *)

Inductive step :=
| Exact (ws : list term) (evs : list evidence)
| Use (s : source) (inst : list term) (evs : list evidence)
| Unfold (i : nat)
| Cases (x : nat)
| Split (l : lit)
| Let (e : expr)
| Note (l : lit) (ev : evidence)
| Inject (i : nat)
| Clash (i : nat)
| Subst (i : nat) (flip : bool)
| Replace (x : nat) (t : term) (ev : evidence)
| Unequal (i : nat)
| Contradiction (i j : nat)
| Irreflexive (i : nat)
| Absurd (c : cert).

Inductive proof := Node (s : step) (children : list proof).

(** ** Helpers *)
Definition eqb {A} (dec : forall a b : A, {a = b} + {a <> b}) a b := if dec a b then true else false.

Fixpoint forallb2 {A B} (f : A -> B -> bool) (l : list A) (m : list B) : bool :=
  match l, m with
  | [], [] => true | a :: l, b :: m => f a b && forallb2 f l m | _, _ => false
  end.

Definition occurs x (t : term) : bool := negb (tall (fun y => negb (y =? x)) t).

(** Two terms that no values make equal. *)
Fixpoint apart (a b : term) : bool :=
  match a, b with
  | Int z, Int w => negb (z =? w)%Z
  | Int _, Con _ _ | Con _ _, Int _ => true
  | Con c ts, Con d us =>
      negb (c =? d) || negb (length ts =? length us) ||
      (fix go ts us := match ts, us with
                       | t :: ts, u :: us => apart t u || go ts us | _, _ => false end) ts us
  | Var x, Con _ us => existsb (occurs x) us
  | Con _ ts, Var x => existsb (occurs x) ts
  | _, _ => false
  end.

(** [a] is a strict part of [b]. *)
Fixpoint inside (a b : term) : bool :=
  match b with
  | Con _ ts => existsb (fun t => eqb term_eq_dec a t || inside a t) ts
  | _ => false
  end.

Section Check.
  Variable P : program.

  Fixpoint tshape (g : list (option shape)) (t : term) (s : shape) : bool :=
    match t with
    | Var x => match nth_error g x with Some (Some s') => eqb shape_eq_dec s s' | _ => false end
    | Int _ => eqb shape_eq_dec s SInt
    | Con c ts =>
        match constructors P s with
        | Some cs =>
            existsb (fun '(d, ss) => (c =? d) &&
              (fix go ts ss := match ts, ss with
                               | [], [] => true
                               | t :: ts, s :: ss => tshape g t s && go ts ss
                               | _, _ => false end) ts ss) cs
        | None => false
        end
    end.

  Definition opposites o : list cmp := match o with Eq => [Lt; Gt] | _ => [cneg o] end.

  Definition holds (hs : list hyp) (l : lit) (ev : evidence) : bool :=
    match ev, l with
    | EHyp i, _ => match nth_error hs i with Some (_, l') => eqb lit_eq_dec l' l | None => false end
    | ESame, LEq a b => eqb term_eq_dec a b
    | EClash, LNe a b => apart a b
    | EArith cs, LCmp o a b =>
        forallb2 (fun o c => is_absurd (LCmp o a b :: map snd hs) c) (opposites o) cs
    | _, _ => false
    end.

  Definition below k (x : nat) : bool := x <? k.
  Definition closed (s : sequent) : bool :=
    let q := below (length (ctx s)) in
    forallb (fun h => lall q (snd h)) (hyps s) && forallb (lall q) (goals s) &&
    match hi s with Some i => tall q (ih_bound i) | None => true end.

  (** The variables that the goal asks for are not values that a proof can use. *)
  Definition known (s : sequent) (x : nat) : bool :=
    match nth_error (ctx s) x with Some (Some _) => true | _ => false end.

  Definition extend (s : sequent) (ss : list shape) (new : list hyp) : sequent :=
    {| ctx := ctx s ++ map Some ss; hyps := hyps s ++ new;
       ex0 := ex0 s; exs := exs s; goals := goals s; hi := hi s |}.

  Definition replace (s : sequent) (x : nat) (t : term) : sequent :=
    let f y := if y =? x then t else Var y in
    {| ctx := ctx s; hyps := map (fun '(m, l) => (m, lsub f l)) (hyps s);
       ex0 := ex0 s; exs := exs s; goals := map (lsub f) (goals s);
       hi := match hi s with
             | Some i => Some {| ih_st := ih_st i; ih_by := ih_by i;
                                 ih_bound := tsub f (ih_bound i) |}
             | None => None end |}.

  Definition close (s : sequent) := extend s [] [].
  Definition plain (l : lit) : hyp := (Plain, l).
  Definition shift k := lsub (fun x => Var (k + x)).
  Definition shift_t k := tsub (fun x => Var (k + x)).

  (** Fills the variables of a statement; the next ones are new. *)
  Definition fill (inst : list term) (k x : nat) : term :=
    match nth_error inst x with Some t => t | None => Var (k + (x - length inst)) end.

  Definition case_statement p (c : clause) : statement :=
    {| svars := cvars c; shyps := cbody c; sexs := []; sgoals := [LAtom p (chead c)] |}.

  (** A case only uses its own variables. *)
  Definition scoped (c : clause) : bool :=
    let q := below (length (cvars c)) in
    forallb (tall q) (chead c) && forallb (lall q) (cbody c).

  (** Is the instance smaller, so that the induction hypothesis applies? *)
  Definition smaller (hs : list hyp) (i : ih) (inst : list term) evs low high : bool :=
    match ih_by i with
    | MData x => match nth_error inst x with Some t => inside t (ih_bound i) | None => false end
    | MInt x => match nth_error inst x with
                | Some t => holds hs (LCmp Le (ETerm (Int 0)) (ETerm t)) low &&
                            holds hs (LCmp Lt (ETerm t) (ETerm (ih_bound i))) high
                | None => false end
    | MDeriv j => match nth_error (shyps (ih_st i)) j, nth_error evs j with
                  | Some (LAtom _ _), Some (EHyp k) =>
                      match nth_error hs k with Some (Below, _) => true | _ => false end
                  | _, _ => false end
    end.

  (** The derivations inside a derivation are smaller. *)
  Definition child (m : mark) (l : lit) : hyp :=
    (match m, l with Plain, _ => Plain | _, LAtom _ _ => Below | _, _ => Plain end, l).

  Definition with_laws (laws : list statement) (s : sequent) (a : step) : option (list sequent) :=
    let k := length (ctx s) in
    if negb (closed s) then None else
    match a with
    | Exact ws evs =>
        let f x := if x <? ex0 s then Var x else
                   match nth_error ws (x - ex0 s) with Some t => t | None => Var x end in
        if forallb2 (tshape (ctx s)) ws (exs s) &&
           forallb2 (fun g ev => holds (hyps s) (lsub f g) ev) (goals s) evs
        then Some [] else None
    | Use src inst evs =>
        let st := match src with
                  | SCase p i => match nth_error (prels P) p with
                                 | Some r => if rinput r then None else
                                     option_map (case_statement p) (nth_error (rclauses r) i)
                                 | None => None end
                  | SLaw i => nth_error laws i
                  | SInd _ _ => option_map ih_st (hi s) end in
        let ok := match src, hi s with
                  | SInd low high, Some i => smaller (hyps s) i inst evs low high
                  | SInd _ _, None => false
                  | _, _ => true end in
        match st with
        | Some st =>
            let f := fill inst k in
            if ok && forallb2 (tshape (ctx s)) inst (svars st) &&
               forallb (tall (below k)) inst &&
               forallb2 (fun h ev => holds (hyps s) (lsub f h) ev) (shyps st) evs
            then Some [extend s (sexs st) (map (fun g => plain (lsub f g)) (sgoals st))]
            else None
        | None => None end
    | Unfold i =>
        match nth_error (hyps s) i with
        | Some (m, LAtom p ts) =>
            match nth_error (prels P) p with
            | Some r =>
                if rinput r then None else
                if forallb (fun c => (length ts =? length (chead c)) && scoped c) (rclauses r) then
                  Some (map (fun c => extend s (cvars c)
                    (map (fun '(t, h) => plain (LEq t (shift_t k h))) (combine ts (chead c)) ++
                     map (fun l => child m (shift k l)) (cbody c))) (rclauses r))
                else None
            | None => None end
        | _ => None end
    | Cases x =>
        match nth_error (ctx s) x with
        | Some (Some sh) =>
            match constructors P sh with
            | Some cs => Some (map (fun '(c, ss) => extend s ss
                [plain (LEq (Var x) (Con c (map (fun i => Var (k + i)) (seq 0 (length ss)))))]) cs)
            | None => None end
        | _ => None end
    | Split l => if lall (known s) l
                 then Some [extend s [] [plain l]; extend s [] [plain (neg l)]] else None
    | Let e => if eall (known s) e && eall (below k) e
               then Some [extend s [SInt] [plain (LCmp Eq (ETerm (Var k)) e)]] else None
    | Note l ev => if holds (hyps s) l ev then Some [extend s [] [plain l]] else None
    | Inject i =>
        match nth_error (hyps s) i with
        | Some (_, LEq (Con c ts) (Con d us)) =>
            if length ts =? length us
            then Some [extend s [] (map (fun '(t, u) => plain (LEq t u)) (combine ts us))] else None
        | _ => None end
    | Clash i => match nth_error (hyps s) i with
                 | Some (_, LEq a b) => if apart a b then Some [] else None | _ => None end
    | Subst i flip =>
        match nth_error (hyps s) i with
        | Some (_, LEq a b) =>
            match (if flip then b else a), (if flip then a else b) with
            | Var x, t => if known s x && tall (known s) t then Some [replace s x t] else None
            | _, _ => None end
        | _ => None end
    | Replace x t ev =>
        if tshape (ctx s) (Var x) SInt && tshape (ctx s) t SInt && tall (known s) t &&
           holds (hyps s) (LCmp Eq (ETerm (Var x)) (ETerm t)) ev
        then Some [replace s x t] else None
    | Unequal i =>
        match nth_error (hyps s) i with
        | Some (_, LCmp Ne a b) =>
            Some [extend s [] [plain (LCmp Lt a b)]; extend s [] [plain (LCmp Gt a b)]]
        | _ => None end
    | Contradiction i j =>
        match nth_error (hyps s) i, nth_error (hyps s) j with
        | Some (_, LAtom p ts), Some (_, LNo q us) =>
            if (p =? q) && eqb (list_eq_dec term_eq_dec) ts us then Some [] else None
        | _, _ => None end
    | Irreflexive i => match nth_error (hyps s) i with
                       | Some (_, LNe a b) => if eqb term_eq_dec a b then Some [] else None
                       | _ => None end
    | Absurd c => if is_absurd (map snd (hyps s)) c then Some [] else None
    end.

  Fixpoint check (laws : list statement) (s : sequent) (p : proof) {struct p} : bool :=
    match p with
    | Node a children =>
        match with_laws laws s a with
        | Some todo =>
            (fix go (todo : list sequent) (ps : list proof) {struct ps} : bool := match todo, ps with
                               | [], [] => true
                               | s :: todo, p :: ps => check laws s p && go todo ps
                               | _, _ => false end) todo children
        | None => false end
    end.

  (** Where a proof starts, with or without induction. *)
  Definition start (st : statement) (m : option measure) : sequent :=
    let n := length (svars st) in
    {| ctx := map Some (svars st) ++ map (fun _ => None) (sexs st);
       hyps := map (fun '(i, l) =>
         (match m with Some (MDeriv j) => if i =? j then Upto else Plain | _ => Plain end, l))
         (combine (seq 0 (length (shyps st))) (shyps st));
       ex0 := n; exs := sexs st; goals := sgoals st;
       hi := match m with
             | Some m => Some {| ih_st := st; ih_by := m;
                 ih_bound := match m with MData x | MInt x => Var x | MDeriv _ => Int 0 end |}
             | None => None end |}.

  Definition prove laws (st : statement) (m : option measure) (p : proof) : bool :=
    match m with
    | Some (MData x) | Some (MInt x) => x <? length (svars st)
    | _ => true end && check laws (start st m) p.

  (** A file: each law can use the ones before it. *)
  Fixpoint prove_all laws (l : list (statement * option measure * proof)) : bool :=
    match l with
    | [] => true
    | (st, m, p) :: l => prove laws st m p && prove_all (laws ++ [st]) l
    end.
End Check.
