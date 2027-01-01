# Handoff

*Updated on 1 January 2027, for the session that takes over.*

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
  promises come before step 2 of the types.
- Data is written and changed in the language, [actions.md](actions.md), and kept in a folder
  with its history, [connectors.md](connectors.md). The command is in `base/`.
- *The Herbrand Book* is in `book/`: the best introduction to the language. Its examples
  are tested.
- The CI runs `check.sh` in three parts, and skips what already passed with the same
  content.
- `examples/air` is the largest program: the rights of air passengers, with data. It does not
  replace the rules of the owner.
- Milestone 2 needs 5 to 10 real rules from the owner. It remains the real judge of
  the design, and will order the last steps of the plan.

## What was learned along the way

- Restricting the language makes proofs simpler. Between accepting more programs and
  keeping a clear meaning, keep the clear meaning.
- A search for counterexamples in random worlds made the checks slow, not the proofs. It now
  exists only in the tests, in `tests/worlds`, to check that nothing false is proved.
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
