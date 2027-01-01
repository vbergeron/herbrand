# Roadmap

Milestone 1 is done. The order of the later ones is proposed.

## M1. End to end on a small example (done)

`shipping`, `discount` and `total` written in Herbrand, proved by the Rust kernel
and executed by SWI-Prolog.

1. Parser, types and diagnostics
2. Modes, stratification and termination checks
3. Prolog emitter
4. Kernel: cases, induction, linear arithmetic
5. Automatic search, with `induction` and `split` as hints

Done when:

- the laws of the example are proved, including `total_concat`;
- a set of false laws stays unproved;
- `total` answers in both directions through SWI.

All three are tests: `tests/cases` and `tests/fuzz.rs`.

## Now: the book, then promises and types

M3 below was moved forward by the owner, and is done. Next come the second edition of the book, the proofs of promises, the last step of
[proofs.md](proofs.md), and the type system, specified in [types.md](types.md), planned in [implementation.md](implementation.md).
Laws can be proved this way already; the promises of the rules cannot yet. Real rules can
be tried now, and will order the rest.

## M2. Real rules

Port 5 to 10 representative predicates from an existing cut-free Prolog rule
base, and prove one theorem that matters there. Record everything the language
rejects without good reason. This is the real test of the design.

First notes, from `examples/air`, which does not replace these rules:

- A percentage that is rounded is rejected: in `100 * q + m = x * r, m < 100`, nothing gives a
  single value to `q`. The example counts in cents to avoid it. Real prices will need it.
- A law has one conclusion, so a range takes two laws.
- A query with several `type`s failed on a folder. Corrected.

## M3. Loading data (done)

Done: [actions.md](actions.md) describes how data is written and changed, and
[connectors.md](connectors.md) how it is checked, kept and read. Other sources, such as a
database, are left for later.

## M4. Hierarchies and graphs

Nested values, such as a tree of categories, already work by structural recursion.
This step is about links stored as data, `input parent(a: Node, b: Node)`:
recursion over facts, with tabling in SWI and a matching proof rule.

## M5. Explanations and counterexamples

`why`, `why-not`, and a search for small worlds that violate a law. A first
version of that search exists: it explains the laws that fail.

## Later

- The proof that an `action` keeps each `given`: see [actions.md](actions.md)
- Dates, decimals, text and aggregates over relations
- Modules
- Comparing the meaning of two versions of a program
- User-defined parametric types, such as `Pair(a, b)`
