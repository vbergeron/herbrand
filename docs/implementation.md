# Implementing the type system

Status: **proposed**. This is the working plan for the
[specification](types.md#specification), which it assumes you have read. The goal is
the whole system. Accepting a `[Nat]` as an `[Int]` is not a step of its own: it is
one consequence of step 2.

## Target

This program uses the system from end to end. It is what the plan must make work;
the right column of the next table says when each part does.

```
type Percent = n: Nat where n <= 100
type Promo   = Rate(Percent) | Amount(Nat) | None
type Sale    = { price: Nat, rebate: Nat } where rebate <= price

rule discount(price: Nat, p: Promo): d: Nat? where d <= price
| rate:   100 * d = price * r -> discount(price, Rate(r)) = d
| amount: a <= price -> discount(price, Amount(a)) = a
| none:   discount(price, None) = 0

rule sale(price: Nat, p: Promo): Sale?
| only: sale(price, p) = { price: price, rebate: discount(price, p) }

rule paid(ss: [Sale]): Nat
| none: paid([]) = 0
| some: paid([s, ..r]) = s.price - s.rebate + paid(r)

rule fee(q: Nat): p: Nat
  reads p -> q?
| only: fee(q) = 3 * q + 2

rule len(l: [a]): Nat
| none: len([]) = 0
| some: len([_, ..r]) = len(r) + 1
```

`paid` shows the point of the whole system. Its result is a `Nat` only because each
`Sale` of the list satisfies `rebate <= price`: the type carries the reason, and no
law has to repeat it.

## Overview

| Step | Result | Of the target | Already proved in Rocq |
| --- | --- | --- | --- |
| 1. Kernel | The Rust kernel follows `formal/Kernel.v` | | All of it |
| 2. Types | Any type is a shape and conditions | | `Types.v` |
| 3. `where` | The user writes conditions | `Percent`, `Sale`, `sale`, `paid` | `Types.v`, except a result that depends on parameters: plain literals of the case |
| 4. Choices | Constructors with a value | `Promo`, `discount` | `Types.v`: a constructor has any fields |
| 5. Relations in `where`, type parameters | | `len` | Conditions: yes. Using a generic law at `A = [Int]`: **to prove first** |
| 6. `reads` | Other directions | `fee` | The promise is an ordinary law. Termination: not modelled |

```
1 ──> 2 ──> 3 ──> 4
      ├───> 5
      └───> 6
```

Steps 1 and 2 are the foundation: they replace what `Nat` does by hand today, and
add no syntax. After them, each step is mostly syntax and one more case in the
translation. 4, 5 and 6 can change order when the real rules arrive.

## Step 1. The kernel, once and for all

The kernel changes in this step only. Everything else in the plan is above it.

| Rust today, `src/kernel/mod.rs` | After, as in `formal/Kernel.v` |
| --- | --- |
| Terms have a `Ty`, `Nat` included | `Shape { Int, Named, List }`; `has_type` is `tshape` |
| `core::naturals` adds `n >= 0` when a sequent is built | No knowledge of conditions: they are literals of the statement |
| `Source::Induction` | Carries the evidence for `0 <= t` and `t < bound` |
| `Step::Induction(var)` | `Induction(Measure)`, with `Data(x)`, `Int(x)`, `Derivation(premise)` |
| `hyps: Vec<Lit>` | Each hypothesis has a mark: `Plain`, `Upto`, `Below` |
| `Unfold` | Marks the relations inside as `Below` |

Unchanged: `Theorem`, the evidence, `arith.rs`, and the other steps. `Equate` keeps
its unification, which Rocq cuts into `Inject`, `Clash` and `Subst`.

Around it, the least that keeps the rest working:

- `lower` and `verify` write `n >= 0` in statements and cases, where `naturals` adds
  it today. An unknown of the goal gives one more goal.
- `Program` keeps the declared types next to the shapes, for the termination check,
  the evaluator and messages. The kernel does not read them.
- `search` drops `natural_parts`, and tries induction on a derivation when the other
  forms fail. The syntax `by induction(even(n))` waits for the owner's answer.

Two pull requests: shapes and integers, then marks and derivations.

**Done when**

- `Nat` does not appear in `src/kernel`;
- the proofs of `formal/Examples.v`, accepted and forged, are in `tests/kernel.rs`,
  and removing a guard makes a test fail;
- `even(n) -> not even(n + 1)` is proved, `even(n) -> even(n + 1)` is false;
- every case of `tests/cases` gives the same answer.

## Step 2. Types above the kernel

One new module, `src/types/conditions.rs`, follows `formal/Types.v`:

| Function | Role |
| --- | --- |
| `Type { Int, Named, List, Where(Type, literals) }` | What the type checker handles |
| `shape(T)` | What the kernel sees |
| `cond(T, t)` | The literals; asks for `valid_T` when needed |
| `included(A, B)`, `common(A, B)` | Inclusion, and the closest common type |

- `Nat` becomes a declaration, `n: Int where n >= 0`. `Ty::Nat`, `core::naturals` and
  `types/naturals.rs` disappear: the pass that separates `Nat` from `Int` becomes the
  one that finds the closest common type of any two types.
- `lower` generates `valid_T`, for lists, records and trees alike, and places the
  literals as in "Where the literals go". An `input` gives a generated `given`.
- `verify` proves the inclusions that the program uses, by the ordinary search.
- `prolog` emits `valid_T` only where a call can produce a value without knowing the
  condition: see "Reading backwards".
- `eval` generates values from `Type`, so that they satisfy the conditions.
- Messages name the type of the user, never `valid_...`.

**Done when** the string `Nat` is only in the predeclared type, the termination
check and messages, and these cases pass:

| Program | Expected |
| --- | --- |
| A `[Nat]` given to a rule on `[Int]` | Accepted; today it is an error in `naturals.herbrand`. **Decided** |
| An `[Int]` given to a rule on `[Nat]`, with a promise | The missing case is reported |
| `total(l) >= 0`, `l` a `[Nat]`; then an `[Int]` | Proved; false with `l = [-1]` |
| `total(l) = 3`, elements in `Nat` | No negative element |
| The same four with a record, and with a tree | Same answers |

## Step 3. `where`

**Blocked by two answers**: open questions 1 and 2 of `types.md`.

- `parser`: `where` after a type definition, and after a named result.
- `types`: a condition only uses what is on its left, and calls nothing.
- `cond` already does the rest. A result adds its condition to each case.
- `verify`: for each case, do the conditions imply the type of the result? This is
  one more statement for the search, and `eval` looks for a counterexample.
- An empty type is an error when the search proves it.

**Done when** `Percent`, `Sale`, `sale` and `paid` work, with `discount` limited to a
`Percent`; `{ price: 1, rebate: 5 }` is refused as a `Sale`; and `paid` is refuted
when the `where` of `Sale` is removed.

## Step 4. Choices

- `TypeDef::Enum` and `TypeDef::Record` become one definition: constructors with
  fields. The kernel already reads it this way, through `constructors`.
- `parser`, `types`, `prolog` and `eval` accept `Rate(r)` in patterns and values.
- The check of types that need themselves for ever covers choices.

**Done when** `Promo` and `discount` work, and a missing case, such as `None`, is
reported for a promise `: B`.

## Step 5. Relations in `where`, and type parameters

Two pull requests, in any order.

- **Relations.** `cond` gives an atom. New check: a relation is not used in the type
  of its own arguments, directly or not.
- **Parameters.** First in Rocq: a law proved for any `A` holds for a type put in its
  place. Then a lowercase type name is a symbol without a declaration in the kernel,
  and `lower` makes one copy of the relation for each type used.

**Done when** `o: Order where paid(o)` and `len` work, and a law on `len` is proved
once.

## Step 6. `reads`

The kernel is not concerned. `statics` runs its checks of modes and termination for
each declared direction, and `verify` states its promise. **Done when** the table of
"Several directions" in `types.md` is a set of cases.

## Rules of the road

- Each pull request leaves `./check.sh` green. Only the change marked **Decided**
  above may alter an existing case.
- The Rocq model is the reference for the rules. If the Rust kernel must differ,
  change and prove the model first.
- A proof that is lost is a problem of the search. Never answer it by accepting more
  in the kernel, or by weakening the example.
- From step 2 on, `tests/fuzz.rs` also writes laws about types with conditions.
- Update `kernel.md`, `semantics.md` and `language.md` in the same pull request as
  the behaviour.

## Risks

| Risk | Watch |
| --- | --- |
| Conditions add hypotheses, and slow the search down | Time of `./check.sh` before and after steps 1 and 2 |
| The search does not find proofs through `valid_T` | The cases with trees of step 2, written first |
| Rust and Rocq drift apart | The shared examples of step 1 |

## Answers needed

| Question | Blocks |
| --- | --- |
| A result that can disappear: an error? Proposed: yes | Step 3 |
| The syntax of `where` in a result | Step 3 |
| `by induction(even(n))` | Nothing: the search tries it alone |
| The syntax of `reads` | Step 6 |
