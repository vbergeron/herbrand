# Herbrand

Typed logic language for business rules: executable, queryable, provable.
Milestone 1 works end to end. Read `docs/decisions.md` before proposing a design
change; it records what was already considered and rejected.
New to the project? Start with `docs/handoff.md`.

## Stack

- Rust: parser, static checks, proof search, proof kernel, Prolog emitter.
- SWI-Prolog: executes the emitted rules, with `library(clpfd)`.

## Rules for this repository

- **The kernel stays small and independent.** It never calls the proof search.
  Only the kernel can construct a `Theorem` (private constructor).
- **Never make a check pass by weakening it.** Do not turn a `law` into an
  `admit law`, relax a `given`, or delete a law without asking the owner.
- **Reject rather than guess.** If a rule cannot be shown to terminate or to
  have a well-defined meaning, it is an error with a line number and a hint.
- **One way to write each thing.** Do not add syntactic shortcuts casually.
- **Every rejected or false example becomes a test.** False laws must stay
  unproved; test them as carefully as the true ones.
- Mark statements in the docs as decided, proposed or open. Do not promote a
  proposal to a decision on your own.

## Conventions

- English for code, keywords, diagnostics and these docs.
- Types and constructors start with an uppercase letter, everything else with a
  lowercase letter.

## Current step

Data is written and changed with `action` and `change`: `docs/actions.md`. How it is checked and
kept is in `docs/connectors.md`. Values are in `src/data.rs`. Versions are in the crate
`history/`, which must not depend on the rest, nor the rest on it: only the crate `base/` knows both. It keeps
the rules and the data in a folder, asks SWI-Prolog, and contains the command `herbrand`. Versions of the rules are described in
`docs/versions.md`. The second edition of the book comes next, when the owner asks for it. Then:

Proofs written with tactics are described in `docs/proofs.md`: the next step there is the
proofs of promises. To prove a law, run `herbrand prove FILE LAW` and edit its `proof`
until nothing is left. Then the type system: specified in `docs/types.md`, with its
plan in `docs/implementation.md`. Start at the first step that is not done. Milestone 2 in
`docs/roadmap.md`, porting real rules, comes next and needs the owner's rule base.

The tests that run Prolog need `swipl` (`apt-get install swi-prolog-nox`);
without it they are skipped, and say so. The same goes for the model of the kernel in
`formal/`, which needs Rocq (`apt-get install coq`): a rule of the kernel changes in
both places.

The book is in `book/`, written with [Typst](https://typst.app). A new keyword or tactic
also goes in `book/syntax/herbrand.sublime-syntax`; a test compares them.
Its programs and the commands it prints are files, run by `base/tests/book.rs`: see
`book/README.md`.

## Testing

- `./check.sh` runs everything: format, clippy, all the tests. Use it before
  committing. It prints only what fails, and stops after a time limit.
  `./check.sh rust`, `book` or `formal` runs one part.
- The CI (`.github/workflows/ci.yml`) runs the same script, and skips what already
  passed with the same content. A part that starts to read a new folder must stop
  ignoring it there.
- Examples live in `tests/cases/*.herbrand`, not in Rust. Add one there for each
  bug or rejected program; `tests/cases.rs` describes the format.
- `CASE=text cargo test --test cases` runs the examples that contain `text`.
- Try a new example with `herbrand check --explain` before writing what you expect
  from it. If the result is a surprise, find out why: never copy it blindly.
- Rust tests are for what a case cannot say: wrong proofs given to the kernel,
  random programs, comparison with SWI-Prolog.
