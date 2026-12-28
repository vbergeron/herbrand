# Roadmap

Milestone 1 is the agreed next step. The order of the later ones is proposed.

## M1. End to end on a small example

`shipping`, `discount` and `total` written in Herbrand, proved by the Rust kernel
and executed by SWI-Prolog.

1. Parser, types and diagnostics (done)
2. Modes, stratification and termination checks
3. Prolog emitter
4. Kernel: cases, induction, linear arithmetic
5. Automatic search, with `induction` and `split` as hints

Done when:

- the laws of the example are proved, including `total_concat`;
- a set of false laws stays unproved;
- `total` answers in both directions through SWI.

## M2. Real rules

Port 5 to 10 representative predicates from an existing cut-free Prolog rule
base, and prove one theorem that matters there. Record everything the language
rejects without good reason. This is the real test of the design.

## M3. Loading data

Check input types and `given` hypotheses on load, and report the offending
tuples.

## M4. Hierarchies and graphs

Recursion over facts, with tabling in SWI and a matching proof rule.

## M5. Explanations and counterexamples

`why`, `why-not`, and a search for small worlds that violate a law.

## Later

- `action`: state changes limited to a declared `scope`
- Dates, decimals, text and aggregates over relations
- Modules
- Comparing the meaning of two versions of a program
- User-defined parametric types
