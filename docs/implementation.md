# Implementing the type system

Status: **proposed**. This is the working plan for the
[specification](types.md#specification), which it assumes you have read. The goal is
the whole system.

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
| none:   discount(_, None) = { amount: 0 }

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
| 2. Types (**done**) | Any type is a shape and conditions; `Nat` leaves the kernel | | `Kernel.v`, `Types.v`, `Typing.v` |
| 3. Proof members (**done**) | The user writes conditions | `Percent`, `Sale`, `sale`, `paid` | `Types.v`, `Typing.v` |
| 4. Choices (**done**) | Constructors with a value | `Promo`, `discount` | `Types.v`: a constructor has any fields |
| 5. Relations in proof members, type parameters | | `len` | Conditions: yes. Parameters: nothing to prove, with one copy for each type |
| 6. `reads` | Other directions | `fee` | The promise is an ordinary law. Termination: not modelled |

```
1 ──> 2 ──> 3 ──> 4
      ├───> 5
      └───> 6
```

Steps 1 and 2 are the foundation, and add no syntax. The kernel is now finished: each step is mostly syntax and one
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

## Step 2. Types (done)

| Rust | Role |
| --- | --- |
| `Ty::shape`, `Ty::is_included` | What the kernel sees; inclusion |
| `Program::condition` | The condition of a type on a value: a comparison, a generated relation, or nothing |
| `Program::add_types` | Generates the relation of each type that has a condition |
| `Program::without_checked_types` | What Prolog can leave out (`Typing.conditions_left_out`) |
| `src/types/naturals.rs` | The type of each variable: the closest common type of its uses |
| `Search::complete` | Adds to a step the evidence that the types need |

It differs from the plan in three ways, all simpler:

- There is no second representation of types. `Ty` keeps `Nat`, and the kernel compares shapes only.
- No inclusion has to be proved, because only numbers and their lists are included in another type.
- No `given` is generated for an `input`: the type of the data is checked when it is loaded, and a
  law has the types of its variables as hypotheses.

`tests/cases/mixed_types.herbrand` holds the cases that had to pass, and `fuzz_types` writes random
laws about both kinds of lists. Only one existing case changed: the error for a `[Nat]` given as an
`[Int]`, **decided**.

## Step 3. Proof members (done)

| Rust | Role |
| --- | --- |
| `Record::conditions`, `Pred::conditions` | What a type says of its fields, and a header of its result |
| `Lowerer::open`, `Lowerer::member` | A record that is read gives its conditions; one that is built needs them |
| `Clause::kept` | The conditions of a case that come from its result, apart from the others |
| `verify::lost_results` | For each case, the other conditions imply these ones |
| `verify::keep_conditions` | The theorem `discount.valid`, read in each case |
| `verify::empty_types` | A type without any value is an error, when the search proves it |
| `Program::broken` | The condition that a plain value breaks: data that is loaded, or a record written in a rule |

A variable used as the result of a case is no longer a `Nat` for this reason: `c = a - b -> minus(a, b)
= c` would lose its negative results without a word. The kernel did not change. `tests/cases/record_proofs.herbrand`
holds the examples, and `fuzz_records` writes random laws. The existing cases that changed all lost a
result: this is **decided**.

**Done when** `Percent`, `Sale`, `sale` and `paid` work, with `discount` limited to a
`Percent`; `{ price: 1, rebate: 5 }` is refused as a `Sale`; and `paid` is not proved
when the member `valid` of `Sale` is removed.

## Step 4. Choices (done)

- `TypeDef::Enum` gives each constructor the type of its value, if it takes one. `TypeDef::Record`
  stays apart, since its fields have names and conditions. The kernel sees both through
  `constructors`, and did not change.
- `Rate(r)` is a pattern, a value, and the name of a branch in a proof.
- `reject_infinite_records` covers choices: one constructor that can be built is enough.
- **Proposed**: in loaded data, `Rate(r)` is an object with one field, `{"Rate": {"n": 10}}`. In the bytes of a
  row, it has a tag of its own, so the rows that are already stored do not change.
- **Proposed**: a constructor cannot have the name of a record type, as in `Percent(Percent)`.

`tests/cases/choices.herbrand` holds the target program, and `fuzz_choices` writes random laws.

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
- `tests/fuzz.rs` also writes laws about types with conditions.
- Update `kernel.md`, `semantics.md` and `language.md` in the same pull request as
  the behaviour.

## Risks

| Risk | Watch |
| --- | --- |
| Conditions add hypotheses, and slow the search down | Time of `./check.sh` before and after each step |
| The search does not find proofs through `valid_T` | The cases with trees of `mixed_types.herbrand`. A translation by hand of the target, without trees, is proved by `auto`: `tests/cases/translated_types.herbrand` |
| Rust and Rocq drift apart | The same forged proofs on both sides |

## Answers needed

| Question | Blocks |
| --- | --- |
| `induction even(n)` | Done, in `proof` blocks |
| The syntax of `reads` | Step 6 |
