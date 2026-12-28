# Proof engine

Status: proposed design. The owner has decided that proofs are done in Rust.

## Two separate parts

- **Search** looks for a proof. It may use any heuristic and may be wrong.
- **Kernel** checks the proof found, using a short list of rules.

A bug in the search can lose a proof. It must not be able to validate a false
one.

```rust
enum Proof {
    Hyp(HypId),                          // already assumed
    Apply(RuleId, Vec<Proof>),           // use a case of a rule
    Cases(HypId, Vec<Proof>),            // which case produced this fact?
    Induction(HypId, Vec<Proof>),
    Split(Lit, Box<Proof>, Box<Proof>),  // a decidable literal, or its negation
    Linear(Vec<Coeff>),                  // arithmetic certificate
    Lemma(LawId, Vec<Proof>),
}
```

This type is a sketch. `Theorem` has a private constructor in the kernel module
and records the admitted laws it depends on.

## Logic

First-order logic with inductive definitions, not the full calculus of
constructions. A rule case acts as a constructor, and case analysis asks which
case could have produced a fact. LPTP and Abella are the main references.

`Split` is sound only because accepted programs terminate, so every ground
literal is decidable.

## Arithmetic certificates

For `t >= 50` and `t < 50`, the search supplies coefficients and the kernel
checks that the combination is absurd. The solver itself is not trusted.

## Pitfalls to test

These are easy to get wrong:

- **Universal variables must not be bound** while looking for a lemma instance.
  Matching goes one way only.
- **An existence lemma gives an unknown witness**, not a value of our choice.
- **Refuting `p(c)` for an arbitrary `c`** needs care. A case about one specific
  constant is not excluded just because `c` is unknown.
- **The induction hypothesis applies only to strict sub-derivations.**

## What must be trusted

- The kernel, the static checks and the parser.
- The Prolog emitter, SWI-Prolog and its constraint library. The kernel reasons
  about Herbrand programs, not about the Prolog produced from them.

To reduce the second item, keep the emitter simple and compare SWI's answers with
a small reference evaluator.
