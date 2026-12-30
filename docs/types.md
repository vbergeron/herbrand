# Types

Status: the direction is **decided** by the owner. The details below, syntax
included, are **proposed**, and nothing here is implemented unless it says so.

Decided:

- The relation is the base, not the function. Relations become types, on the
  model of LF, the logical framework behind Twelf.
- A type can carry a condition, and a later part can depend on an earlier one
  (sigma types). The evidence for the condition does not exist at run time.
- A rule can promise several directions, and each one is checked.

## Why

Types are simple today, and the logic lives next to them. The border has already
been crossed twice, by hand: `Nat` is an `Int` with a condition, and the result
type `: B` is a promise that the search must prove. Four needs have no answer:

| Need | Today |
| --- | --- |
| Use a `[Nat]` where an `[Int]` is expected | Refused, until step 1 below |
| A choice between values: a rate or an amount | Constructors take no argument |
| `len` for every type of list | One copy for each type |
| "A rebate that does not exceed the price" | A law next to the type |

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
| `T where P` | `Σ x : T. P x`, where only `x` exists at run time |

There are two sorts of values:

- **data**: integers, symbols, records, lists;
- **evidence**: derivations, and facts such as `n <= 5` or `not p(x)`.

Evidence is never data. It cannot be stored in a list, returned by a rule or
compared. This is what allows it to be erased: two values of `T where P` are equal
when their data is equal, however `P` was shown.

### What it is not

- Types do not compute. Instead of a type `Vec(len(l))`, one says that there is an
  `n` with `len(l) = n`. Checking a type therefore never runs a rule.
- No function is a value, and no law speaks about "every rule".
- `f(a) = f(a)` still says that `f(a)` has a result. A relation is not computed, so
  this is not free.

## Conditions on types

```
type Percent = n: Nat where n <= 100
type Sale    = { price: Nat, rebate: Nat } where rebate <= price

rule discount(price: Nat, rate: Percent): d: Nat? where d <= price
| only: 100 * d = price * rate -> discount(price, rate) = d
```

- `where` follows a shape. A record names its fields, any other shape needs a name
  such as `n`. The more usual `{ n: Int | n >= 0 }` is not proposed: it looks like a
  record with one field, and `|` already separates cases.
- A condition can use what is on its left: `rebate <= price` depends on the price.
  In a result, it can also use the parameters.
- `where` is allowed in a `type` and in a result. For a parameter, declare a type,
  or write the condition in the cases.
- `Nat` is `n: Int where n >= 0`, declared in advance.

First step: conditions that call nothing (comparisons, `=`, `!=`). Second step: any
relation, as in `o: Order where paid(o)`. A relation then cannot be used in the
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
Nat?` and the case `minus(a, b) = a - b`, `minus(2, 5)` has no result, and nothing
says so today. Proposed: for each case, prove that the conditions imply the type
of the result. Without a proof it is a warning, or an error with `--strict`; with
a counterexample it is an error. Here the author must write `a >= b`.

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

- `T where P` is included in `T`. `Percent` is thus included in `Nat`, and `Nat` in
  `Int`.
- `[A]` is included in `[B]` when `A` is included in `B`. This is safe because a
  list never changes. So a `[Nat]` is accepted as an `[Int]` (**decided**).
- Inclusion follows declarations only. It never needs a proof, so the answer is
  always yes or no. A type written `n: Int where n >= 5` is not included in `Nat`:
  declare it from `Nat`.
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
| `Percent` and `Nat` | `Nat` |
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
value. It can be left out only when the value is known before the call, and comes
from an included type.

### In the kernel

The kernel only knows shapes and hypotheses. It has no rule of subtyping, and needs
one fact about `all`: if `A` is included in `B`, then `all A l` gives `all B l`.
Taking a list apart gives the condition on its first element, and `all` on the
rest. `Nat` is no longer a special case, except for counting down.

A type that no value satisfies, such as `n: Int where n > 0, n < 0`, is an error:
every law about it would be proved.

## Choices

```
type Promo = Rate(Percent) | Amount(Nat) | None
```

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
with a value of type `a` is to compare it with `=` or `!=`. A law about `len` is
proved once, for a type of which nothing is known, not even that it has a value.
In a call, `a` is the closest common type of what it receives.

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
| Absence | `no (p x)` and `p x` contradict each other; `decide (p x)` gives one or the other | Stratification and termination: a search that fails means that there is no derivation |
| Laws | Case analysis and induction over data and derivations | A second level above the types, as in Twelf, where laws are not values |

`decide` is a rule of the kernel, not a theorem. The static checks that justify it
are therefore trusted, as they are today.

## Gain: induction on a derivation

Today this law is true, but not proved, because `even` moves by steps of 2:

```
law alternate(n): even(n) -> not even(n + 1)
```

With derivations as values, by induction on the derivation of `even n`:

- `zero`: `even 1` has no derivation. 1 is not 0, and 1 - 2 is not a `Nat`.
- `next`, from `d : even (n - 2)`: by hypothesis there is no `even (n - 1)`. A
  derivation of `even (n + 1)` can only come from `next`, so it contains one.

Proposed: `by induction(even(n))`, where `even(n)` is a premise of the law. It is
sound because a derivation is finite. Induction on a variable, already decided,
stays as it is.

## Pitfalls to test

- **A condition must not be forgotten** when a value is built: the record
  `{ price: 1, rebate: 5 }` is not a `Sale`.
- **Reading backwards, a condition must not be forgotten.** A list of `Nat` found by
  `total(l) = 3` contains no negative number, although `total` accepts them.
- **A list hides its elements.** The kernel may only use the condition on an
  element after taking the list apart.
- **The induction hypothesis on a type with a condition** applies to a smaller value
  only if it also satisfies the condition.
- **`decide` on an `input`** is allowed, but taking apart a fact of an `input` is
  not: nobody knows where it comes from.
- **`a` can be an empty type**, or a type with one value.
- **Equality depends on the type in Prolog**: `#=` for integers, `=` for the rest.
  A rule about `a` is used with both.
- **The search for counterexamples** must only generate values that satisfy the
  conditions.

## Steps

Each step is useful alone, and leaves the existing examples unchanged unless said.

1. One shape for each value, with `all` for lists: `[Nat]` is accepted as an `[Int]`.
2. `where` without calls, for records, other shapes and results. The new check on
   results changes the answer for some programs with `?`.
3. Constructors with a value.
4. `reads`, for the other directions.
5. Names for derivations in the kernel, and induction on a derivation.
6. `where` with relations.
7. Types as parameters.

Step 5 is the only one that changes the principle of the kernel. The others extend
it.

## Open questions

1. The syntax of `where` in a result, and of `reads`.
2. Is a result that can disappear an error, as proposed, or part of the meaning of
   `?`, as today?
3. Units. A price and a quantity can already be separate records, but
   `quantity * price` must then be written with `.value`. A condition does not help:
   it takes a distinct type.
4. Do these types answer a need of the real rules? Milestone 2 will tell. The steps
   after the first ones should wait for it.
