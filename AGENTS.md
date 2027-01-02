# Herbrand

Typed logic language for business rules: executable, queryable, provable. Written in Rust;
SWI-Prolog runs the rules. This file is the entry point for any agent. It says where to look,
and the rules to follow.

## Start

```
$ ./setup.sh                     what is missing on this machine; --install adds it
$ ./check.sh rust                about a minute; must pass before you change anything
$ cargo run -- check book/examples/shop.herbrand
$ cargo run -- query book/examples/shop.herbrand 'shipping(t?) = 3'
```

You do not know this language: it is not Prolog, nor Datalog. Read
`book/examples/shop.herbrand`, one page which uses almost every construct, then
`docs/language.md`. Then read only what your task needs.

## What to read, for which task

| Your task | Read | Change |
| --- | --- | --- |
| Find the file that does something | `docs/architecture.md`: every source file, in one line | |
| Syntax, or a new keyword | `docs/language.md` | `src/lexer.rs`, `src/ast.rs`, `src/parser.rs`, `src/source.rs`, `book/syntax/herbrand.sublime-syntax` |
| Types | `docs/types.md`, `docs/implementation.md` | `src/types.rs`, `src/lower.rs` |
| What a program means, what is refused | `docs/semantics.md` | `src/statics.rs` |
| Prove a law | `docs/proofs.md` | The `proof` in the program, and nothing else |
| A tactic | `docs/proofs.md` | `src/parser.rs`, `src/script.rs`, `formal/Script.v`, the syntax file of the book |
| Arithmetic | `docs/kernel.md` | `src/linear.rs`, and `src/kernel/arith.rs` **and** `formal/Arith.v` for a new rule |
| A rule of the kernel | `docs/kernel.md`, `formal/README.md` | `src/kernel/mod.rs` **and** `formal/Kernel.v`, `formal/Soundness.v`; a forged proof in `tests/kernel.rs` |
| `action` and `change` | `docs/actions.md` | `src/action.rs` |
| Checking and storing data | `docs/connectors.md`, `docs/versions.md` | `src/rules.rs`, `history/src/lib.rs`, `base/src/lib.rs` |
| The command `herbrand` | `docs/actions.md` | `base/src/main.rs`, `base/src/folder.rs`, `base/tests/command.rs` |
| The book | `book/README.md` | `book/chapters/`, `book/examples/`, `book/sessions/` |
| Propose a design | `docs/decisions.md`: what was already rejected, and why | |
| Know what comes next | `docs/roadmap.md`, `docs/handoff.md` | |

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
- **`history/` knows nothing about the language**, and `src/` nothing about `history/`. Only the
  crate `base/` uses both.
- Mark statements in the docs as decided, proposed or open. Do not promote a
  proposal to a decision on your own.
- English for code, keywords, diagnostics and these docs. Types and constructors start with an
  uppercase letter, everything else with a lowercase letter.

## Testing

- `./check.sh` runs everything: format, clippy, all the tests. Use it before
  committing. It prints only what fails, and stops after a time limit.
  `./check.sh rust`, `book`, `formal` or `docs` runs one part.
- Without `swipl`, the tests that run Prolog are skipped, and say so. The same goes for Rocq
  and `formal/`, and for Typst and the book.
- Examples live in `tests/cases/*.herbrand`, not in Rust. Add one there for each
  bug or rejected program; `tests/cases.rs` describes the format.
- `CASE=text cargo test --test cases` runs the examples that contain `text`.
- Try a new example with `herbrand check` before writing what you expect
  from it. If the result is a surprise, find out why: never copy it blindly.
- Rust tests are for what a case cannot say: wrong proofs given to the kernel,
  random programs, comparison with SWI-Prolog.
- A message that changed may be printed in the book: `book/README.md` says how to update it.
- The CI (`.github/workflows/ci.yml`) runs the same script, and skips what already
  passed with the same content. A part that starts to read a new folder must stop
  ignoring it there.

## Current step

The next one is the proofs of promises, in `docs/proofs.md`. Then the type system: start at the
first step of `docs/implementation.md` that is not done. Milestone 2 in `docs/roadmap.md`, porting
real rules, needs the owner's rule base.

## When you finish

- A new source file goes in the table of `docs/architecture.md`, and a new document in the one
  above: `./check.sh docs` refuses a file that is missing, and a link or a path that leads nowhere.
- Update the "Current step" above, and `docs/handoff.md` if you learned something that the code
  does not show.
