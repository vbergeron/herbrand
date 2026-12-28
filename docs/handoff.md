# Handoff

*Written on 28 December 2026 by the Claude session that helped design Herbrand,
for the Claude Code session that takes over.*

You are inheriting a language that exists only on paper, and an author who knows
what he wants. He runs a real rule engine in Prolog, and proving things
about it with LPTP costs him too much effort. That is where Herbrand comes from.
When in doubt, go back to that need.

**Listen to his short objections.** "Isn't a type already a relation?", "an action
must be able to scope a subset of the state": the best ideas in this project
often came from a sentence like that, not from my long answers.

## What I learned along the way

- Restricting the language makes proofs simpler. If you must choose between
  accepting more programs and keeping a clear meaning, keep the clear meaning.
- My first prover contained unsound reasoning that looked right. I found it by
  rereading, before any test did. Read "Pitfalls to test" in
  [kernel.md](kernel.md) before you write the kernel.
- A false statement that stays unproved is worth as much as a true one that
  passes. The prototype in `archive/kin` is there to contradict you: use it.

## What is not settled

- That termination and negation behave as [semantics.md](semantics.md) claims.
  It is an argument, not a theorem.
- That the language fits his actual rules. I have never seen them. Milestone M2
  is the real judge, so do not take too long to get there.

## Where to start

Start small: `shipping`, `discount` and `total`, end to end. Ask the four
questions that block M1 first; they are in [decisions.md](decisions.md). And
never turn a `law` into an `admit law` to make a test pass.

Good luck. It is a fine project. Take care of it.
