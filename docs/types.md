# Types

Status: the direction is **decided** by the owner. The details below, syntax
included, are **proposed**, and nothing here is implemented unless it says so. The
[specification](#specification) is precise enough to implement; its core is checked
in Rocq, in [`formal/`](../formal/README.md). The order of the work is in
[implementation.md](implementation.md).

Decided:

- The relation is the base, not the function. Relations become types, on the
  model of LF, the logical framework behind Twelf.
- A type can carry a condition, and a later part can depend on an earlier one
  (sigma types). The evidence for the condition does not exist at run time.
- A rule can promise several directions, and each one is checked.
- Every condition is a member of a record, with a name: a *proof member*. There is no `where`. See
  [Conditions on types](#conditions-on-types).
- A result must not disappear: without a proof that each case keeps the type of its result, the
  program is refused.

## Why

Types are simple today, and the logic lives next to them. The border has already
been crossed twice, by hand: `Nat` is an `Int` with a condition, and the result
type `: B` is a promise that the search must prove. Four needs have no answer:

| Need | Today |
| --- | --- |
| Use a `[Nat]` where an `[Int]` is expected | Accepted |
| A choice between values: a rate or an amount | A constructor takes a value |
| `len` for every type of list | One copy for each type |
| "A rebate that does not exceed the price" | A condition of the record |

## One system: values, relations, evidence

A relation is a family of types. `even(4)` is a type, and a derivation of
`even(4)`, the tree of the cases that were used, is a value of this type. A
relation that does not hold is a type without any value.

| Herbrand | Meaning |
| --- | --- |
| `rule even(n: Nat)` | A type `even n` for each `n` |
| A case of a rule | A constructor of that type |
| `input client(c, s)` | A type whose values come from outside; no constructor is known |
| `given` | A constant that is assumed |
| `law l(n): p(n) -> q(n)` | `Π n. p n → q n` |
| A call `f(x)` in a law | `Σ y. f x y`: there is a result |
| `{ x: T, valid: P }` | `Σ x : T. P x`, where only `x` exists at run time |

There are two sorts of values:

- **data**: integers, symbols, records, lists;
- **evidence**: derivations, and facts such as `n <= 5` or `not p(x)`.

Evidence is never data. It cannot be stored in a list, returned by a rule or
compared. This is what allows it to be erased: two values of `{ x: T, valid: P }` are equal
when their data is equal, however `P` was shown.

### What it is not

- Types do not compute. Instead of a type `Vec(len(l))`, one says that there is an
  `n` with `len(l) = n`. Checking a type therefore never runs a rule.
- No function is a value, and no law speaks about "every rule".
- `f(a) = f(a)` still says that `f(a)` has a result. A relation is not computed, so
  this is not free.

## Conditions on types

**Decided** by the owner: every condition is a *proof member* of a record, as in Lean or Rocq. There is
no `where`. Implemented: see [language.md](language.md#conditions-of-a-record).

```
type Percent = { n: Nat, valid: n <= 100 }
type Sale    = { price: Nat, rebate: Nat, valid: rebate <= price }

rule pay(price: Nat, rebate: Nat): Sale?
| only: rebate <= price -> pay(price, rebate) = { price: price, rebate: rebate }

law never_negative(s, r): paid([s, ..r]) = 0 -> s.price - s.rebate >= 0
proof
  use s.valid
  arith
```

The price, accepted by the owner: a `Percent` is a record, not a number. Its value is `rate.n`, and it
is not included in `Nat`.

`paid` takes a list of `Sale`, and says that `s` is one. What follows is **proposed**, and implemented:

- A member is data when a type follows its name, and a proof when a condition does. A condition can use
  the members on its left.
- Building a record gives the data only. The compiler proves each condition, and a message names
  the one that is missing: `Sale.valid`.
- In a proof, `use s.valid` gives the fact. A rule cannot read it, since it does not exist at run time.
- Two records with the same data are equal. Loaded data has no proof: the condition is checked.
- `Nat` stays a number, declared in advance: the only type with a condition that is not a record.
- **A result that depends on the parameters** is a record written in the header, whose conditions can
  use them. Only a result can be written this way:

  ```
  rule discount(price: Nat, rate: Percent): { amount: Nat, valid: amount <= price }?
  | only: 100 * a = price * rate.n -> discount(price, rate) = { amount: a }
  ```

  With a declared type, `{ price: Nat, amount: Nat, valid: amount <= price }`, nothing says that this
  `price` is the argument.

In `formal/Types.v`, the conditions of a constructor on its fields are `twhere`, and in
`formal/Typing.v`, those of a result on the parameters are `tsuch`. Only the names are new.

### Which conditions

First step, done: conditions that call nothing (comparisons, `=`, `!=`). Second step: any
relation, as in `{ order: Order, proof: paid(order) }`. A relation then cannot be used in the
type of its own arguments, directly or not.

### What a condition does

| Place | Effect |
| --- | --- |
| `input` | Checked when data is loaded, like a `given` |
| Parameter of a rule | The relation holds only for values of the type |
| Result of a rule | Same, and the check below |
| Variable of a law | A hypothesis |
| Part of a value that a proof takes apart | A hypothesis |

This generalises what `Nat` does today. A condition is part of the meaning of the
relation. So a law can rely on it, even when a search has failed somewhere else.

**A result must not disappear without a word.** With `rule minus(a: Nat, b: Nat):
Nat?` and the case `minus(a, b) = a - b`, `minus(2, 5)` would have no result, and nothing
would say so. **Decided**, and implemented: for each case, the conditions must imply the type of the
result. Without a proof it is an error. Here the author must write `a >= b`.

## One type for another

LF has no subtyping, and none is added: a value would have several types, and the
kernel would have to choose. Instead, **a value has one shape**, and a condition is
a relation on this shape:

```
nat      : Int → Type                    evidence that n >= 0
Nat      = Σ n : Int. nat n
[Nat]    = Σ l : [Int]. all nat l        `all`: every element satisfies it
```

`Int`, a symbol, a record, a type with constructors and `[A]` are shapes. Going
from `Nat` to `Int` forgets the evidence. It is erased anyway, so nothing happens
at run time. In the other direction, the evidence is needed.

### Inclusion

- `Nat` is included in `Int`. A record is not included in any other type: `Percent` is not
  included in `Nat`.
- `[A]` is included in `[B]` when `A` is included in `B`. This is safe because a
  list never changes. So a `[Nat]` is accepted as an `[Int]` (**decided**).
- Inclusion follows declarations only. It never needs a proof, so the answer is
  always yes or no.
- Where the inclusion goes the wrong way, the condition is added: `n >= 0` for an
  `Int` used as a `Nat` (decided), and in the same way `all nat l` for an `[Int]`
  used as a `[Nat]`. An `[Int]` with a negative element then gives no result, and a
  promise `: B` reports the missing case.
- Two different shapes never match: it is an error.

Written by hand as relations, these inclusions are ordinary laws that Herbrand
already proves. With `nats` and `percents` for "every element is ...":

| Law | Today |
| --- | --- |
| `percents(l) -> nats(l)` | Proved |
| `nats(l) -> total(l) >= 0` | Proved |
| `nats(a), nats(b) -> nats(a ++ b)` | Proved |
| `nats(l) -> percents(l)` | False: `l = [101]` |

### The closest common type

Each type is declared from a single other one, so two types of the same shape
always have a closest common type. It is used wherever several types meet:

| Types that meet | Result |
| --- | --- |
| `Nat` and `Nat` | `Nat` |
| `Nat` and `Int` | `Int` |

- **A variable of a law** takes the closest common type of its uses. For `Int` and
  `Nat`, it is `Int`, as already decided.
- **A type parameter** too: appending two `[Nat]` gives a `[Nat]`, not an `[Int]`.

### Reading backwards

Inclusion is about values that are given to a relation. In another direction, the
same argument is **produced**, and the relation knows nothing about the condition.
With `total(l: [Int])`:

| Query | Answer |
| --- | --- |
| `total([a, b]) = 1, a = 3`, elements in `Int` | `b = -2` |
| The same, elements in `Nat` | None |

So a condition stays attached to the variable, and applies to whatever gives it a
value. It can be left out when the other conditions of the case imply it: see
[Conditions that can be left out](#conditions-that-can-be-left-out).

### In the kernel

The kernel only knows shapes and hypotheses. It has no rule of subtyping, and no
special knowledge of `all`: the compiler generates one relation for each type that
needs it, and an inclusion such as `percents(l) -> nats(l)` is an ordinary law,
proved by induction and checked like the others. Taking a list apart gives the
condition on its first element, and the relation on the rest. See the
[specification](#specification) below.

A type that no value satisfies, such as `{ n: Int, a: n > 0, b: n < 0 }`, is an error:
every law about it would be proved.

## Choices

```
type Promo = Rate(Percent) | Amount(Nat) | None
```

Implemented: see [language.md](language.md#types).

This is a sigma type too: a tag, then a value whose type depends on the tag. A
constructor takes at most one value; several values make a record. As for records
today, a type that needs itself for ever is refused.

## Types as parameters

```
rule len(l: [a]): Nat
| none: len([]) = 0
| some: len([_, ..r]) = len(r) + 1
```

A lowercase name in the place of a type stands for any type. The only thing to do
with a value of type `a` is to compare it with `=` or `!=`. In a call, `a` is the closest
common type of what it receives.

**Proposed: one copy for each type**, as `++` does today. The kernel sees ordinary relations. A law
about `len` is written once, and its proof is checked for each copy, and for a type of which nothing
is known. This costs time, and asks nobody to trust a new theorem: see [What is not
proved](#what-is-not-proved).

`type Pair(a, b)` is left out for now.

## Several directions

Every relation can be read in any direction, but only the declared one is
guaranteed to stop and to give plain values. Proposed: declare the others.

```
rule price(q: Nat): p: Nat
  reads p -> q?
| only: price(q) = 3 * q + 2
```

| After the arrow | Promise |
| --- | --- |
| `q` | Exactly one answer |
| `q?` | At most one |
| `q*` | A finite number |

Each direction gets the checks of the header: an order of the conditions where
every value is known in time, an argument that decreases, and a proof of the number
of answers. For instance:

| Declaration | Answer |
| --- | --- |
| `price`, `reads p -> q?` | Accepted. The law behind it, `price(a) = price(b) -> a = b`, is proved today |
| `price`, `reads p -> q` | Refused: nothing gives 21 |
| `shipping`, `reads s -> t?` | Refused: 2 and 49 both give 5 |
| `shipping`, `reads s -> t*` | Refused: endless values of `t` |
| `total`, `reads n -> ls*` | Refused: longer and longer lists |
| `append(a, b, c)`, `reads c -> a, b*` | Accepted: `c` gets shorter |
| `sum(n) = s`, `reads s -> n?` | Refused, although true: `s` decreases, but the check cannot see it |

So "invertible" is not a property that every relation should have. `shipping` and
`total` lose information. It is a promise, made and proved for each direction.

## Test: `pricing` by hand

The program of `examples/pricing.herbrand`, as a signature:

```
client        : Person → Segment → Type                      no constructor
one_segment   : Π c s1 s2. client c s1 → client c s2 → s1 = s2        assumed

shipping      : Int → Int → Type
  free        : Π t. t >= 50 → shipping t 0
  paid        : Π t. t < 50  → shipping t 5

discount      : Person → Int → Type
  vip         : Π c. client c Vip → discount c 10
  std         : Π c. client c Standard → no (client c Vip) → discount c 0

total         : [Line] → Int → Type
  empty       : total [] 0
  next        : Π l r n m. total r n → m = l.qty * l.price + n → total [l, ..r] m

append        : [Line] → [Line] → [Line] → Type                `a ++ b`
  nil         : Π b. append [] b b
  cons        : Π x a b c. append a b c → append [x, ..a] b [x, ..c]
```

And the laws, with their proofs:

```
vip_gets_ten c (v : client c Vip) : discount c 10
  = vip c v

shipping_bounded t : Σ n. shipping t n × n <= 5
  = decide (t >= 50):  yes h → (0, free t h, arith)
                       no h  → (5, paid t h, arith)

total_concat a b : Σ ab r m n.
    append a b ab × total ab r × total a m × total b n × r = m + n
  by induction on a
  []         → with (n, d) = total_exists b
               (b, n, 0, n, nil b, d, empty, d, arith)
  [l, ..a']  → with (c, r, m, n, p, q, qa, qb, e) = total_concat a' b
               ([l, ..c], l.qty * l.price + r, l.qty * l.price + m, n,
                cons p, next q arith, next qa arith, qb, arith)
```

`total_exists` is the promise of `total(ls): Int`. The promise of `discount`, at
most one result, takes both derivations apart. In the mixed case, one contains
`client c Vip` and the other `no (client c Vip)`.

What this test shows:

1. **The program fits**, without any encoding. A case is a constructor, and
   `vip_gets_ten` is the constructor `vip` itself.
2. **The kernel is already close.** Using a case is applying a constructor,
   `Unfold` takes a derivation apart, `Exact` builds a tuple of a Σ. What is
   missing is a name for each derivation.
3. **LF alone is not enough.** Three things must be added, and trusted.

### What must be added to LF

| Addition | Rule | Justified by |
| --- | --- | --- |
| Arithmetic | `arith : a <= b` when a certificate is correct; `decide (a <= b)` | The present checker, `src/kernel/arith.rs` |
| Absence | `no (p x)` and `p x` contradict each other; `decide (p x)` gives one or the other | Stratification: there is exactly one model, and a relation is true or false in it. Termination is only needed for Prolog to agree with that model |
| Laws | Case analysis and induction over data and derivations | A second level above the types, as in Twelf, where laws are not values |

`decide` is a rule of the kernel. The check of stratification that justifies it is
therefore trusted, as it is today.

## Gain: induction on a derivation

**Implemented**. It gives the natural proof of this law,
since `even` moves by steps of 2:

```
law alternate(n): even(n) -> not even(n + 1)
```

With derivations as values, by induction on the derivation of `even n`:

- `zero`: `even 1` has no derivation. 1 is not 0, and 1 - 2 is not a `Nat`.
- `next`, from `d : even (n - 2)`: by hypothesis there is no `even (n - 1)`. A
  derivation of `even (n + 1)` can only come from `next`, so it contains one.

Written `induction even(n)`, where `even(n)` is a premise of the law. It is
sound because a derivation is finite. Induction on a variable, already decided,
stays as it is.

## Specification

**Proposed.** This part describes the layer below the language: what the compiler
gives to the kernel, and what the kernel accepts. Names in `code font` with a file,
such as `Main.prove_ok`, are theorems in `formal/`.

### Layers

```
types with conditions      written by the user
   |  translation          each type gives a shape and literals
relations on shapes        the only thing that the kernel knows
   |  evidence, sequents   a proof is checked, step by step
theorems
```

A type is thus never seen by the kernel. This keeps it small, and a condition is
used in a proof like any other hypothesis.

### Shapes and values

```
shape  s ::= Int | A | D | [s]           A: a symbol or a type parameter
value  v ::= integer | element of A | c(v, ..., v)
D has constructors c(s, ..., s); [s] has `[]` and `[s, ..[s]]`
```

`Int` and `A` have no constructors. Nothing is assumed about `A`: it may have no
value. A value has exactly the shape that its declaration gives, and a record is a
type with one constructor.

### Relations

```
literal  l ::= p(t, ...) | not p(t, ...) | t = u | t != u | e op e
case       ::= Π x1:s1 ... xn:sn. l1, ..., lm → p(t, ...)
statement  ::= Π x1:s1 ... xn:sn. l1, ..., lm → Σ y1:s ... yk:s. g1, ..., gj
```

`op` is one of `= != < <= > >=`, on integers. Each relation has a level: a case only
uses relations of its level or lower, and strictly lower ones under `not`. A case
uses no variable but its own.

**Meaning.** A derivation has a height. `p(v)` has a derivation of height `h + 1`
when a case gives it from derivations of height `h` at most. A *model* is a world,
for the inputs, along with relations that hold exactly when a derivation exists,
where `not p` is read in the model itself.

- A program with levels has a model (`Model.model_exists`), and only one
  (`Model.model_unique`).
- Without levels it can have none: `p if not p` (`Model.liar_has_no_model`).

### Translation of types

`shape(T)` forgets conditions. `cond(T, t)` is the list of literals that say "`t` is
a value of `T`", for a term `t` of this shape.

| Type `T` | `shape(T)` | `cond(T, t)` |
| --- | --- | --- |
| `Int`, a symbol, a parameter | itself | nothing |
| `Nat`, or any `A` with a condition `P` on its value `n` | `shape(A)` | `cond(A, t)`, then `P` where `n` is `t` |
| `[A]` | `[shape(A)]` | `valid_[A](t)` |
| a declared type `D` | `D` | `valid_D(t)` |

`valid_T` is a generated relation, with one case for each constructor:

```
valid_[A]([])
valid_[A]([x, ..r])      if cond(A, x), valid_[A](r)
valid_Sale({price, rebate})   if price >= 0, rebate >= 0, rebate <= price
```

When no condition exists anywhere in `T`, `valid_T` always holds and is not
generated. A condition that reads a field of a value, as in `{ s: Sale, cheap: s.price <=
5 }`, is a generated relation with one case, which takes the value apart.

`translation` in `Types.v` says that this loses nothing: for each `v`,

    v is a value of T   if and only if   v has shape(T) and cond(T, v) holds

It asks that a condition between fields only uses these fields.

**Where the literals go.**

| Place | Literals |
| --- | --- |
| Variable of a case, parameter, result | Conditions of the case |
| Variable of a law | Hypotheses |
| Result of a call in the conclusion of a law, promise `: B` | Goals, next to `f(x, y)` |
| `input p(x: T)` | A generated `given`: `p(x) -> cond(T, x)`, checked on the data |

A clause thus contains the conditions of its own result. This is why `minus(2, 5)`
has no result.

**Using a relation says that its arguments have the right types, even under `not`.** So
`p(t)` stands for `cond(T, t), p(t)`, and `not p(t)` for `cond(T, t), not p(t)`, where `T` is the type
in the header of `p`. With `even(n: Nat)`, `not even(-1)` does not hold, and neither does `even(-1)`:
the question has no meaning there. This is what the program does today. For `p(t)`, the condition adds
nothing, since `p` already contains it (`Typing.use_positive`). For `not p(t)`, it does.
In a goal, a message must name the condition that is missing, not only `not even(-1)`.

**A condition on the result** can use the parameters, as `amount <= price` in `discount`. It is a literal of
the case, where each name of the header is replaced by the term of the conclusion.

**Levels.** They are checked on the translated program, where `valid_T` is a relation like the others.
This refuses a rule whose own argument has a type that says `not` of this rule.

**The result of the translation** has the meaning of the program as it is written, with its types:

- a rule gives the values that one of its cases gives, for variables, arguments and a result that have
  their types (`Typing.rule_meaning`);
- a law is true exactly when it holds for all the values of the types of its variables
  (`Typing.law_meaning`).

The type checker only has to guarantee shapes (`Checked`, in `Typing.v`). If it forgets a condition
elsewhere, the kernel refuses a proof; it cannot accept a false one.

### Inclusion

`A ⊆ A`; `Nat ⊆ Int`; `[A] ⊆ [B]` when `A ⊆ B`; nothing else.

The theorems are more general: they allow a condition on any type, and a chain of them, which Rocq
writes `TWhere`. The language only needs it for `Nat`, since other conditions are in records.

| Property | Theorem |
| --- | --- |
| A program decides it, without a proof | `Typing.included_decides` |
| It is an order | `Types.included_trans`, `Typing.included_antisym` |
| It never changes the shape | `Types.included_erase` |
| Each value of the first type is a value of the second one | `Types.inclusion` |
| Two types have a common type when they have the same shape | `Typing.common_exists` |
| This common type is the closest one | `Typing.common_includes`, `Typing.common_closest` |

To find `common(A, B)`: the types that include `A` form a chain, such as `Nat`, `Int`. Take
the first one that includes `B`.

**The type of a variable** is the closest common type of its uses in the clause. An operation such as
`+` or `<` is not a use. A use with a narrower type adds its condition, by the rule above.

Inside a proof, the law `valid_[A](l) -> valid_[B](l)` is generated and proved like
any law. If it is not proved, the search is too weak; nothing false can follow.

### The result that disappears

A case *computes* a result when its variables and its parameters have their types, and its conditions
hold. Nothing is said about the type of the result. Each case must then satisfy:

    its variables and parameters have their types, its conditions hold
      ->  the result has its type, and the condition of the header holds

These statements are true for all the cases **if and only if** each computed result is an answer of
the rule (`Typing.nothing_lost`). So the check refuses nothing without a reason, and misses nothing.
`minus(a, b) = a - b` fails it, with 2 and 5 (`Typing.minus_refused`). The program is the same with or
without this proof: what is not proved can only be missing, never wrong.

### Conditions that can be left out

A case can lose a condition that its other conditions imply. This does not change the meaning of any
relation (`Typing.conditions_left_out`), even when the reason is the rule itself, in a recursive call.

So `cond(T, x)` is not needed in a case where `x` is an argument of a relation, without `not`, whose
header gives it a type included in `T`. In `len` on a `[Nat]`, `len(r)` already says that `r` is a
`[Nat]`: only `x >= 0` is left. This is for Prolog, which would otherwise read the list again at each
step. The kernel keeps all the conditions.

### What a good type system has

These are the properties that the literature asks for, and what they become here.

| Property | In Herbrand | State |
| --- | --- | --- |
| **Preservation**: a computation keeps its type (Wright and Felleisen) | Each answer of a rule has the types of its header | Proved: `Typing.domain` |
| **Progress**: a well typed program is never stuck | `f is defined`: each argument has a result, and the rule ends | A law for each rule. That rules end is checked, but the check is not modelled |
| **Consistency**: nothing absurd is proved | `0 = 1` is refused, if some data satisfies each `given` | Proved: `Main.consistent` |
| **Decidable checking** | Shapes and inclusion: always an answer, yes or no. Conditions: a proof, which may not be found | Proved for inclusion. It cannot be true for all conditions |
| **Principal types**: one best type (Damas and Milner) | The closest common type | Proved: `Typing.common_closest`. The unification of `src/types.rs` is not modelled |
| **Subtyping is an order, and is safe** | See above | Proved |
| **Coherence**: the way a type was found does not change the meaning | Going from `Nat` to `Int` changes nothing in the value | Proved: `Types.included_erase`, `Types.inclusion` |
| **Substitution**: a variable can be replaced by a value of its type | The use of a law on values | Proved: `Eval.sat_sub`, `Types.cond_sat`, and `Soundness.step_ok` for the step `Use` |
| **Weakening**: one more hypothesis breaks nothing | One more fact does not break a proof | Proved: `Script.robust` |
| **Canonical forms**: the type says how a value is built | `cases` looks at all the constructors | Proved: `Types.InCon`, `Soundness.step_ok` |
| **Erasure**: proofs cost nothing when the program runs | Evidence is never data. Some conditions are still checked | Proved: `Typing.conditions_left_out` |
| **Termination of the checker** | Types do not compute, so checking a type never runs a rule | By design |
| **Parametricity**: a generic rule does the same for all types (Reynolds) | Not claimed: one copy for each type | See below |

Two properties are **not** wanted. *Completeness*, where each true law has a proof: it is impossible
with integers and products. And *proofs as values*: see [What it is not](#what-it-is-not).

### What is not proved

- That the Rust code follows this model. Cases and forged proofs compare them.
- That Prolog gives the answers of the model: tests compare them, on random programs.
- That a law proved for a parameter `a` holds for a type put in its place. With conditions, it is not
  only a renaming: that the last element of a `[Percent]` is a `Percent` must be shown. One copy for each
  type avoids the question.
- The several directions of `reads`, except their promises, which are ordinary laws.

### Evidence

Evidence says why a literal holds under the hypotheses `H`.

| Evidence | Shows | Condition |
| --- | --- | --- |
| `Hyp i` | `H[i]` | It is exactly the literal |
| `Same` | `t = t` | Both sides are the same term |
| `Clash` | `t != u` | No value makes them equal: two constructors, two numbers, or a variable strictly inside the other side |
| `Arithmetic c` | `a op b` | `H` with the opposite of `a op b` is absurd, by certificate `c`. For `=`, two certificates: `<` and `>` |

A certificate is a sum of hypotheses, each multiplied by numbers that are not
negative, by other hypotheses, or, for an equality, by any polynomial. It is
accepted when the sum reduces to a contradiction such as `1 <= 0`
(`Arith.is_absurd_ok`).

### Sequents

```
Γ | H ⊢ Σ y:s. G          with, during an induction, the hypothesis IH
```

- `Γ`: the shape of each variable. The unknowns `y` are not values: no term of a
  proof may use them. Otherwise `Σ y:A. y = y` would be proved for an empty `A`.
- `H`: literals, each one with a mark. The mark is only useful for relations:

| Mark | Meaning, during an induction on a derivation `d` |
| --- | --- |
| *plain* | Nothing is known |
| *upto* | `d` itself |
| *below* | Strictly smaller than `d` |

A sequent is true when, for all values of `Γ` that satisfy `H`, there are values `y`
that satisfy `G`, in the model.

### Steps

[implementation.md](implementation.md) is the plan: a target program, then six steps.

1. The kernel knows induction on a derivation, and marks (**done**).
2. Any type is a shape and conditions, and `Nat` leaves the kernel (**done**).
3. Proof members without calls.
4. Constructors with a value.
5. Proof members with relations, and types as parameters.
6. `reads`, for the other directions.

Only the first two change the kernel.

## Open questions

1. The syntax of `reads`.
2. Units. A price and a quantity can already be separate records, but
   `quantity * price` must then be written with `.value`. A condition does not help:
   it takes a distinct type.
3. Which of steps 4 to 6 do the real rules need first? Milestone 2 will tell.
