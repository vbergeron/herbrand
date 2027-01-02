# Implementing the type system

Status: **proposed**. This is the working plan for the
[specification](types.md#specification), which it assumes you have read. The goal is
the whole system. Accepting a `[Nat]` as an `[Int]` is not a step of its own: it is
one consequence of step 2.

## Target

This program uses the system from end to end. It is what the plan must make work;
the right column of the next table says when each part does.

```
type Percent = { n: Nat, valid: n <= 100 }
type Promo   = Rate(Percent) | Amount(Nat) | None
type Sale    = { price: Nat, rebate: Nat, valid: rebate <= price }

rule discount(price: Nat, p: Promo): { amount: Nat, valid: amount <= price }?
| rate:   100 * d = price * r.n -> discount(price, Rate(r)) = { amount: d }
| amount: a <= price -> discount(price, Amount(a)) = { amount: a }
| none:   discount(price, None) = { amount: 0 }

rule sale(price: Nat, p: Promo): Sale?
| only: sale(price, p) = { price: price, rebate: discount(price, p).amount }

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
| 1. Induction (**done**) | The kernel knows three measures | | All of it |
| 2. Types | Any type is a shape and conditions; `Nat` leaves the kernel | | `Kernel.v`, `Types.v`, `Typing.v` |
| 3. Proof members | The user writes conditions | `Percent`, `Sale`, `sale`, `paid` | `Types.v`, `Typing.v` |
| 4. Choices | Constructors with a value | `Promo`, `discount` | `Types.v`: a constructor has any fields |
| 5. Relations in proof members, type parameters | | `len` | Conditions: yes. Parameters: nothing to prove, with one copy for each type |
| 6. `reads` | Other directions | `fee` | The promise is an ordinary law. Termination: not modelled |

```
1 ──> 2 ──> 3 ──> 4
      ├───> 5
      └───> 6
```

Steps 1 and 2 are the foundation: they replace what `Nat` does by hand today, and
add no syntax. After them, the kernel is finished: each step is mostly syntax and one
more case in the translation. 4, 5 and 6 can change order when the real rules arrive.

## Step 1. Induction (done)

| Rust, `src/kernel/mod.rs` | Rocq, `formal/Kernel.v` |
| --- | --- |
| `Step::Induction(Measure)`, with `Data`, `Int`, `Derivation` | `start`, with `MData`, `MInt`, `MDeriv` |
| `Source::Induction(evidence)` | `SInd low high` |
| `Sequent::marks`, only for `Upto` and `Below` | The mark of each hypothesis |
| `Unfold` marks what it finds | `child` |

The forged proofs of `types.md` about induction are in `tests/kernel.rs`: removing
any of the guards makes the right test fail. `fuzz_derivations` writes random laws
proved this way, and finds a counterexample when the guard on `Below` is removed.

**Before step 2**: written proofs of laws and promises, described in [proofs.md](proofs.md). Done.

## Step 2. Types

Taking `Nat` out of the kernel cannot be done alone. Today, opening a `[Nat]` gives
an element with `x >= 0`, because the kernel reads the type. Without it, only
`valid_[Nat](l)` gives this condition. So both come together, in this order:

1. **Types above.** One new module, `src/types/conditions.rs`, follows
   `formal/Types.v` and `formal/Typing.v`:

   | Function | Role |
   | --- | --- |
   | `Type { Int, Named, List, Where(Type, literals) }` | What the type checker handles |
   | `shape(T)` | What the kernel sees |
   | `cond(T, t)` | The literals; asks for `valid_T` when needed |
   | `included(A, B)`, `common(A, B)` | Inclusion, and the closest common type |

2. **Generated relations.** `lower` generates `valid_T` for lists, records and trees
   alike, and places the literals as in "Where the literals go". An `input` gives a
   generated `given`. An unknown of the goal gives one more goal. At this point the
   conditions are there twice, and the kernel has not changed.
3. **The kernel forgets `Nat`.** Terms have a `Shape { Int, Named, List }`;
   `has_type` is `tshape`, and `core::naturals` disappears. `Program` keeps the
   declared types next to the shapes, for the termination check, the evaluator and
   messages: the kernel does not read them. `search` drops `natural_parts`.
4. **`Nat` is a declaration**: `Int`, with the condition `n >= 0`. `types/naturals.rs` becomes the
   pass that finds the closest common type of any two types, and inclusion is
   accepted inside lists and records.

Around it:

- `verify` proves the inclusions that the program uses, by the ordinary search.
- `prolog` leaves out the conditions that the calls of the case imply: see "Conditions that can be
  left out".
- A goal `not p(x)` whose argument may be outside of the type of `p` says so in the message.
- `eval` generates values from `Type`, so that they satisfy the conditions.
- Messages name the type of the user, never `valid_...`.

**Done when** the string `Nat` is only in the predeclared type, the termination
check and messages, every case of `tests/cases` gives the same answer unless marked
**Decided**, and these cases pass:

| Program | Expected |
| --- | --- |
| A `[Nat]` given to a rule on `[Int]` | Accepted; today it is an error in `naturals.herbrand`. **Decided** |
| An `[Int]` given to a rule on `[Nat]`, with a promise | The missing case is reported |
| `total(l) >= 0`, `l` a `[Nat]`; then an `[Int]` | Proved; false with `l = [-1]` |
| `total(l) = 3`, elements in `Nat` | No negative element |
| The same four with a record, and with a tree | Same answers |

## Step 3. Proof members

**One answer is missing**, for a result that depends on the parameters: open question 1 of `types.md`.

- `parser`: proof members in a record, and a record as the result of a header.
- `s.valid` in a proof names the condition of a record.
- `types`: a condition only uses what is on its left, and calls nothing.
- `cond` already does the rest. A result adds its condition to each case.
- `verify`: for each case, do the conditions imply the type of the result? This is
  one more statement for the search.
- An empty type is an error when the search proves it.

**Done when** `Percent`, `Sale`, `sale` and `paid` work, with `discount` limited to a
`Percent`; `{ price: 1, rebate: 5 }` is refused as a `Sale`; and `paid` is not proved
when the member `valid` of `Sale` is removed.

## Step 4. Choices

- `TypeDef::Enum` and `TypeDef::Record` become one definition: constructors with
  fields. The kernel already reads it this way, through `constructors`.
- `parser`, `types`, `prolog` and `eval` accept `Rate(r)` in patterns and values.
- The check of types that need themselves for ever covers choices.

**Done when** `Promo` and `discount` work, and a missing case, such as `None`, is
reported for a promise `: B`.

## Step 5. Relations in proof members, and type parameters

Two pull requests, in any order.

- **Relations.** `cond` gives an atom. New check: a relation is not used in the type
  of its own arguments, directly or not.
- **Parameters.** `lower` makes one copy of the relation for each type used, and one for a symbol
  of which nothing is known. A law and its proof are copied too, and each copy is checked.

**Done when** `{ order: Order, proof: paid(order) }` and `len` work, and a law on `len` is written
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
- When a proof is lost, write it with tactics. Never answer by accepting more in the
  kernel, by weakening the example, or by adding a heuristic to the search.
- From step 2 on, `tests/fuzz.rs` also writes laws about types with conditions.
- Update `kernel.md`, `semantics.md` and `language.md` in the same pull request as
  the behaviour.

## Risks

| Risk | Watch |
| --- | --- |
| Conditions add hypotheses, and slow the search down | Time of `./check.sh` before and after step 2 |
| The search does not find proofs through `valid_T` | The cases with trees of step 2, written first. A translation by hand of the target, without trees, is proved by `auto`: `tests/cases/translated_types.herbrand` |
| Rust and Rocq drift apart | The same forged proofs on both sides |

## Answers needed

| Question | Blocks |
| --- | --- |
| A result that depends on the parameters: a record in the header? Proposed: yes | Step 3, for this kind of result only |
| `induction even(n)` | Done, in `proof` blocks |
| The syntax of `reads` | Step 6 |
