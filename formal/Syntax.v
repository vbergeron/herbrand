(** Shapes, terms, relations: what the kernel sees. Conditions such as [n >= 0]
    are ordinary literals, and types with conditions are ordinary relations. *)
From Coq Require Import ZArith List Bool Lia Arith.
Import ListNotations.

(** Data. A variable is an index; [Con] is a constructor, a record or a cell. *)
Inductive term :=
| Var (x : nat)
| Int (z : Z)
| Con (c : nat) (ts : list term).

(** [SOpaque] is a symbol, or a type parameter. *)
Inductive shape := SInt | SOpaque (a : nat) | SData (d : nat) | SList (s : shape).

Inductive expr :=
| ETerm (t : term)
| EAdd (a b : expr) | ESub (a b : expr) | EMul (a b : expr).

Inductive cmp := Eq | Ne | Lt | Le | Gt | Ge.

(** A literal is a type of evidence. *)
Inductive lit :=
| LAtom (p : nat) (ts : list term)
| LNo (p : nat) (ts : list term)
| LEq (a b : term)
| LNe (a b : term)
| LCmp (o : cmp) (a b : expr).

Record clause := { cvars : list shape; chead : list term; cbody : list lit }.
Record rel := { rinput : bool; rlevel : nat; rclauses : list clause }.
Record program := { pdatas : list (list (nat * list shape)); prels : list rel }.

(** For all variables, if [shyps] then there are [sexs] such that [sgoals]. The
    existential variables come after the others. *)
Record statement :=
  { svars : list shape; shyps : list lit; sexs : list shape; sgoals : list lit }.

Definition constructors (P : program) (s : shape) : option (list (nat * list shape)) :=
  match s with
  | SData d => nth_error (pdatas P) d
  | SList a => Some [(0, []); (1, [a; SList a])]
  | _ => None
  end.

(** ** Induction on terms, through the lists *)
Section TermInd.
  Variable Q : term -> Prop.
  Hypothesis HV : forall x, Q (Var x).
  Hypothesis HI : forall z, Q (Int z).
  Hypothesis HC : forall c ts, Forall Q ts -> Q (Con c ts).
  Fixpoint term_ind' (t : term) : Q t :=
    match t with
    | Var x => HV x
    | Int z => HI z
    | Con c ts => HC c ts
        ((fix go l : Forall Q l :=
            match l with [] => Forall_nil _ | a :: r => Forall_cons _ (term_ind' a) (go r) end) ts)
    end.
End TermInd.

(** ** Decidable equality *)
Definition term_eq_dec : forall a b : term, {a = b} + {a <> b}.
Proof.
  fix go 1. intros a b.
  destruct a as [x|z|c ts], b as [y|w|d us]; try (right; discriminate).
  - destruct (Nat.eq_dec x y); [left|right]; congruence.
  - destruct (Z.eq_dec z w); [left|right]; congruence.
  - destruct (Nat.eq_dec c d); [|right; congruence].
    destruct (list_eq_dec go ts us); [left|right]; congruence.
Defined.
Definition expr_eq_dec : forall a b : expr, {a = b} + {a <> b}.
Proof. decide equality. apply term_eq_dec. Defined.
Definition cmp_eq_dec : forall a b : cmp, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition lit_eq_dec : forall a b : lit, {a = b} + {a <> b}.
Proof.
  decide equality; auto using Nat.eq_dec, term_eq_dec, expr_eq_dec, cmp_eq_dec, list_eq_dec.
Defined.
Definition shape_eq_dec : forall a b : shape, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** ** Substitution, and variables below a bound *)
Fixpoint tsub (f : nat -> term) (t : term) : term :=
  match t with Var x => f x | Int z => Int z | Con c ts => Con c (map (tsub f) ts) end.
Fixpoint esub f (e : expr) : expr :=
  match e with
  | ETerm t => ETerm (tsub f t)
  | EAdd a b => EAdd (esub f a) (esub f b)
  | ESub a b => ESub (esub f a) (esub f b)
  | EMul a b => EMul (esub f a) (esub f b)
  end.
Definition lsub f (l : lit) : lit :=
  match l with
  | LAtom p ts => LAtom p (map (tsub f) ts)
  | LNo p ts => LNo p (map (tsub f) ts)
  | LEq a b => LEq (tsub f a) (tsub f b)
  | LNe a b => LNe (tsub f a) (tsub f b)
  | LCmp o a b => LCmp o (esub f a) (esub f b)
  end.

(** All the variables satisfy [q]. *)
Fixpoint tall (q : nat -> bool) (t : term) : bool :=
  match t with Var x => q x | Int _ => true | Con _ ts => forallb (tall q) ts end.
Fixpoint eall q (e : expr) : bool :=
  match e with
  | ETerm t => tall q t
  | EAdd a b | ESub a b | EMul a b => eall q a && eall q b
  end.
Definition lall q (l : lit) : bool :=
  match l with
  | LAtom _ ts | LNo _ ts => forallb (tall q) ts
  | LEq a b | LNe a b => tall q a && tall q b
  | LCmp _ a b => eall q a && eall q b
  end.

Definition cneg (o : cmp) : cmp :=
  match o with Eq => Ne | Ne => Eq | Lt => Ge | Ge => Lt | Le => Gt | Gt => Le end.
Definition neg (l : lit) : lit :=
  match l with
  | LAtom p ts => LNo p ts | LNo p ts => LAtom p ts
  | LEq a b => LNe a b | LNe a b => LEq a b
  | LCmp o a b => LCmp (cneg o) a b
  end.
