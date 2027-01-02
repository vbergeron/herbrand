# Proof engine

Status: implemented in `src/kernel` (trusted) and `src/search.rs` (not trusted).
The owner has decided that proofs are done in Rust; the rest is a proposal that
works.

## Two separate parts

- **Tactics and search** give a proof. Tactics are written by hand or by an agent
  ([proofs.md](proofs.md)). The search may use any heuristic. Both may be wrong.
- **Kernel** checks the proof found, using a short list of rules.

A bug in the search can lose a proof. It must not be able to validate a false
one.

A proof is a tree of steps. `Sequent::step` is the only definition of what a step
does: it checks the step, and returns what is left to prove. The search calls it
to explore; `Kernel::prove` calls it again on the finished proof.

| Step | Meaning |
| --- | --- |
| `Exact` | The goal holds: witnesses, and evidence for each condition |
| `Use` | An instance of a case, a theorem or the induction hypothesis |
| `Unfold` | Which case produced this hypothesis? |
| `Cases` | Which constructor built this value? |
| `Split` | A condition, or its negation |
| `Induction` | On a list, a recursive record, an integer or a derivation; always the first step |
| `Note` | A consequence of the hypotheses, with its evidence |
| `Let`, `Replace`, `Equate`, `Unequal` | Equalities and names |
| `Absurd`, `Contradiction`, `Irreflexive` | The hypotheses cannot hold |

`Theorem` has a private constructor in the kernel module and records the admitted
laws it depends on. The search first tries without any admitted law.

## Logic

First-order logic with inductive definitions, not the full calculus of
constructions. A rule case acts as a constructor, and case analysis asks which
case could have produced a fact. LPTP and Abella are the main references.

`Split` is sound because an accepted program has exactly one model, where each
condition is either true or false. The static checks guarantee it, and
termination makes the emitted Prolog agree with that model.

Induction needs something that gets strictly smaller. The hypothesis is the whole
law, and the kernel checks each use of it:

| `Measure` | The hypothesis applies to |
| --- | --- |
| `Data` | A strict part of the value |
| `Int` | An integer, with evidence that it is smaller and at least 0 |
| `Derivation` | A premise obtained by `Unfold` from the premise of the law |

For the last one, the kernel marks what `Unfold` finds inside the derivation. It is
written `induction even(n)`, and gives a short proof of `even(n) -> not even(n + 1)`.
`auto` tries it last: it finds another proof first, by induction on `n`, with more than
100 steps.

The kernel does not know `Nat`, nor any condition on a type. It only compares shapes: an integer,
a list of integers, a record. The conditions are written in the clauses and the statements, apart
from the others so that messages can hide them:

| Where | Conditions |
| --- | --- |
| `Clause::types` | `Unfold` adds them to the hypotheses; a `Use` of the clause must show them |
| `Statement::types` | Hypotheses of a law, one for each variable whose type has a condition. A `Use` must show them |
| `Statement::ex_types` | Goals: the values given to the unknowns have their types |

For a `Nat`, the condition is `n >= 0`. For a list, a record or a tree, it is a relation that
`Program::add_types` generates, with one case for each constructor. For `[Nat]`, shown as `l: [Nat]`:

```
[]: [Nat]
x >= 0, r: [Nat] -> [x, ..r]: [Nat]
```

For the kernel, it is a relation like any other. A condition that is forgotten in a proof is refused
like any missing premise.

The rules of the present kernel, and those to come, are proved correct on a model in
`formal/`: see [types.md](types.md#specification).

## Arithmetic certificates

For `t >= 50` and `t < 50`, the search supplies coefficients and the kernel
checks that the combination is absurd. The solver itself is not trusted.

A product of unknowns such as `n * p` counts as one more unknown. To say something
about it, a certificate can multiply constraints together: from `n >= 0` and
`p >= 0`, `n * p >= 0`. An equality can also be multiplied by any polynomial: from
`m = n - 1`, `m * m = n * m - m`. An inequality can only be multiplied by a number
that is not negative, or by another inequality.

A certificate has several lines. Each line is a sum of multiplied constraints, and can use
the lines before it. The last one must be absurd. After each sum, the kernel **rounds**: the
unknowns are integers, so it divides by what all the coefficients have in common and rounds the
number that remains.

```
2 * x >= 1      becomes  x >= 1
2 * x = 1       is absurd
```

This is correct for products too, which are integers.

A certificate can also:

- use a **square** as a fact: `p * p >= 0`, for any `p`;
- continue with **two cases**, each with its own certificate: `p <= 0` or `p >= 1` for any `p`,
  or `a < b` or `a > b` from a fact `a != b`.

All of this is proved correct in `formal/Arith.v`.

The certificates come from `src/linear.rs`, which is not trusted. It tries, in this order:

1. all the constraints in fractions (`simplex.rs`), which is complete for fractions;
2. when the solution found is not made of integers, the equations alone (`equations.rs`, the
   method of Hermite), which is complete for them;
3. then up to 10 rounds of cuts that exclude this solution (the cuts of Gomory);
4. the same again with products of constraints, when there are products of unknowns.

`auto` and the promises stop there, because they ask many questions. The tactics `arith` and
`have` ask only one, and go on:

5. cases, on an unknown that is not an integer in the solution, or on a fact `a != b`;
6. squares, all the products of two facts, and then products of facts with these squares.

The effort is limited by counting operations, not seconds: the same law always gets the same
answer. Each step also gives up when a number does not fit in 128 bits.

**Compared with Rocq**, in January 2027, on random laws without a small counterexample. This is a
measure, not a guarantee. The limits of `nia` and ours are different, and products of integers are
undecidable: no tactic can find everything. On
other draws, `nia` sometimes proved a law that `arith` missed, less than one in several hundred.

| Laws | Proved by Rocq | Proved by `arith` | Only by Rocq | Only by `arith` |
| --- | --- | --- | --- | --- |
| 3,000 linear, against `lia` | 2,836 | 2,836 | 0 | 0 |
| 2,100 with products, against `nia` | 1,950 | 2,011 | 0 | 61 |

## Pitfalls to test

These are easy to get wrong. `tests/kernel.rs` writes a wrong proof for each, and
the kernel must refuse it:

- **Universal variables must not be bound** while looking for a lemma instance.
  Matching goes one way only.
- **An existence lemma gives an unknown witness**, not a value of our choice.
- **Refuting `p(c)` for an arbitrary `c`** needs care. A case about one specific
  constant is not excluded just because `c` is unknown.
- **The induction hypothesis applies only to strictly smaller values.** For an
  integer, being smaller is not enough: it must also be at least 0.
- **A derivation built during the proof is not a smaller one**, nor is the derivation
  of the premise itself.

## What must be trusted

- The kernel, the static checks and the parser.
- The Prolog emitter, SWI-Prolog and its constraint library. The kernel reasons
  about Herbrand programs, not about the Prolog produced from them.

`tests/fuzz.rs` reduces the second item: it compares SWI's answers with a small
reference evaluator on random data. It also writes random laws and looks for a
counterexample to each one that gets proved. This is evidence, not a proof.

## Known limits of the search

- It does not invent lemmas. `len(l) != -1` needs `len(l) >= 0` as a law before.
- Induction is on one variable, for the whole law, without strengthening it.
- Its arithmetic stops at step 4 above. `arith` and `have` go further.
- Products are only tried when they involve products that already appear, and up to
  a limit. `n * n >= 0` needs `arith` when `n` is an `Int`.
- A theorem is not applied to values that come from a long chain of theorems.
  Otherwise a law about `q + 1` would lead to `q + 2`, and so on.
- Induction on a derivation is not tried for a premise with a result, such as
  `f(x) = y`.
