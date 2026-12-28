# Herbrand

Typed logic language for business rules: executable, queryable, provable.
The parser and type checker exist; nothing is proved or executed yet. Read `docs/decisions.md` before proposing a
design change; it records what was already considered and rejected.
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

Milestone 1 in `docs/roadmap.md`: step 1 is done, step 2 (modes, stratification,
termination) is next. Before committing: `cargo fmt`, `cargo test` and
`cargo clippy --all-targets`.
