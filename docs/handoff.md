# Handoff

*Updated on 1 January 2027, for the session that takes over.*

The author runs a real rule engine in Prolog, and proving things about it with LPTP
costs too much effort. That is where Herbrand comes from. When in doubt, go back to
that need.

**Listen to the short objections.** "Isn't a type already a relation?", "why can't
the invertible relation be the basic brick?": the best ideas in this project often
came from a sentence like that, not from a long answer.

Where things are is in [AGENTS.md](../AGENTS.md). This page keeps what the code does not show.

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

- `auto` does not look for a value that is only known through an equality. In
  `nats(l) = n -> ints(l) = n`, `n` is an `Int` and the result of `nats` a `Nat`: the law says
  `nats(l) = v, v = n`, and the induction hypothesis is not found. Write `use` in the proof.

- The parameters of a law have no type: it comes from their uses. `law l(s): s.price >= 0` is refused,
  since the record is not known. The specification writes `law l(s: Sale)`, which is not decided.
- The error about a lost result comes before the laws, so a law cannot help to prove it. The way out is
  to write the condition in the case, then to prove `law f is defined` if the search does not.

- A program of an earlier version may have a constructor with the name of a record type. It is now
  refused: no message could tell the two apart.

## What is not settled

- Whether the Rust kernel follows the model in `formal/`: they are compared by hand.
- That termination makes Prolog agree with the model: an argument, supported by
  random tests.
- The open questions of [types.md](types.md) and [decisions.md](decisions.md).

Never turn a `law` into an `admit law` to make a test pass.
