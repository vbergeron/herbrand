# Handoff

*Updated on 30 December 2026, for the session that takes over.*

The author runs a real rule engine in Prolog, and proving things about it with LPTP
costs too much effort. That is where Herbrand comes from. When in doubt, go back to
that need.

**Listen to the short objections.** "Isn't a type already a relation?", "why can't
the invertible relation be the basic brick?": the best ideas in this project often
came from a sentence like that, not from a long answer.

## Where things are

- Milestone 1 works end to end: parser, checks, search, kernel, Prolog.
- The type system to come is specified in [types.md](types.md), and its core is
  checked in Rocq, in `formal/`. Only induction on a
  derivation is implemented.
- The next work is described step by step in [implementation.md](implementation.md).
  Step 1 is done.
- Proofs are written with tactics, by an agent: [proofs.md](proofs.md). The proofs of
  promises are next, then step 2 of the types.
- `query` can print an answer whose conditions contradict each other, because SWI-Prolog
  does not always see it. To fix; chapter 4 of the book explains it.
- *The Herbrand Book* is in `book/`: the best introduction to the language. Its examples
  are tested.
- The CI runs `check.sh` in three parts, and skips what already passed with the same
  content.
- Milestone 2 needs 5 to 10 real rules from the owner. It remains the real judge of
  the design, and will order the last steps of the plan.

## What was learned along the way

- Restricting the language makes proofs simpler. Between accepting more programs and
  keeping a clear meaning, keep the clear meaning.
- An unproved law costs a search for a counterexample, up to a second: this is what makes
  tests slow, not the proofs.
- The first prover contained unsound reasoning that looked right. It was found by
  rereading, before any test did.
- A false statement that stays unproved is worth as much as a true one that passes.
- A forged proof can be refused for the wrong reason. Remove the guard that it aims
  at, and check that it then passes. Two of the forged proofs in `formal/` failed this test
  at first.
- Slow searches come from theorems applied to their own results. See
  `MAX_GENERATION` in `src/search.rs` before you touch it.

## What is not settled

- Whether the Rust kernel follows the model in `formal/`: they are compared by hand.
- That termination makes Prolog agree with the model: an argument, supported by
  random tests.
- The open questions of [types.md](types.md) and [decisions.md](decisions.md).

Never turn a `law` into an `admit law` to make a test pass.
