# Architecture

```
source
  |  parse, types, modes, stratification, termination
  +--> tactics, search --> kernel --> report
  +--> evaluator --> checks of the data
  +--> Prolog emitter --> SWI-Prolog
```

Checking needs no Prolog installation. Running does.

Every source file is below, in the order of the work. The first lines of each one say more.
*Trusted* means that a mistake there can make a false statement look proved, or give a wrong
answer.

**The language**, `src/`:

| File | Role | Trusted |
| --- | --- | --- |
| `src/lib.rs` | The steps below, one after the other: `check` and `analyse` | yes |
| `src/lexer.rs`, `src/parser.rs`, `src/ast.rs` | Source to a syntax tree. The list of keywords, and that of tactics | yes |
| `src/diag.rs` | Errors, with a position and a hint | no |
| `src/types.rs` | Names and types | yes |
| `src/types/naturals.rs` | The type of each variable among those with the same shape: `Nat` or `Int`, `[Nat]` or `[Int]` | yes |
| `src/core.rs`, `src/lower.rs` | The core language, with relations and clauses only, and the translation to it | yes |
| `src/statics.rs` | Modes, negation, termination | yes |
| `src/source.rs` | A program as a set of declarations, to compare and merge | no |

**The proofs**, `src/`:

| File | Role | Trusted |
| --- | --- | --- |
| `src/kernel/mod.rs`, `src/kernel/arith.rs` | Checks proofs and arithmetic certificates, builds theorems | yes |
| `src/verify.rs` | States the promises, and runs the proofs | yes |
| `src/script.rs`, `src/script/terms.rs` | Turns tactics into steps of the kernel | no |
| `src/script/view.rs` | Shows what is left to prove | no |
| `src/search.rs` | Finds proofs | no |
| `src/linear.rs` | Finds arithmetic certificates: products, squares, cases | no |
| `src/linear/simplex.rs`, `src/linear/fraction.rs` | The simplex method with exact fractions, and its cuts | no |
| `src/linear/equations.rs` | Equations between integers | no |
| `src/linear/tree.rs` | A certificate being written, without the lines that it does not need | no |

**The data and the questions**, `src/`:

| File | Role | Trusted |
| --- | --- | --- |
| `src/data.rs`, `src/relation.rs` | Values from outside, checked against the types; rows, and how to look them up | yes |
| `src/action.rs` | Actions and changes: what they do to the rows | yes |
| `src/rules.rs` | A program with its data, and the questions about them | yes |
| `src/eval.rs` | Reference evaluator | to check data only |
| `src/prolog.rs` | Emitter, and the printer of answers | to execute only |

**The versions**, `history/`, which knows nothing about the language: see
[connectors.md](connectors.md#history).

| File | Role |
| --- | --- |
| `history/src/lib.rs` | Versions, branches, merges, time, pruning |
| `history/src/tree.rs` | A table cut into blocks, shared by the versions that have them |
| `history/src/object.rs`, `history/src/bytes.rs`, `history/src/digest.rs` | How each thing is written, and named by its digest |
| `history/src/store.rs` | Where this is kept: in memory, or in a folder |

**The command**, `base/`, the only crate that uses both:

| File | Role |
| --- | --- |
| `base/src/lib.rs` | Rules and data in one folder, each with its versions |
| `base/src/contents.rs` | How rules and rows are written in a history, and checked when a version is made |
| `base/src/prolog.rs` | Runs SWI-Prolog, and keeps what it compiled |
| `base/src/main.rs`, `base/src/folder.rs`, `base/src/clock.rs` | The command `herbrand`: on a program, on a folder, and its dates |

Three outcomes are possible for a law, and for the result promised by a rule:

| | Normal mode | `--strict`, for releases |
| --- | --- | --- |
| Proved | accepted | accepted |
| Not proved, or without a proof | warning | error |
| Proved, with a part of the proof that is not needed | warning | error |

`--strict` also refuses every `admit law`. An unproved statement is never used in
another proof. `emit` runs a program that has only
warnings, and so does `query`: a law does not change what the rules compute.
Hypotheses that contradict each other are always refused, when the kernel can show it: see
[semantics.md](semantics.md#known-limits).

`check` shows where a missing proof stops: what is known, and what is still to prove.
`herbrand prove FILE LAW` shows it for one law, with the declarations that can help: see
[proofs.md](proofs.md).

## Emitted Prolog

The translation should stay close to one clause per case.

```
rule shipping(t: Int): Int
| free: t >= 50 -> shipping(t) = 0
| paid: t < 50  -> shipping(t) = 5
```

becomes

```prolog
shipping(T, 0) :- T #>= 50.
shipping(T, 5) :- T #< 50.
```

Laws produce no code. Constraints come first in a clause, because they can wait
for their values. A negation that could meet an unknown value waits for it too:
the answer then shows the condition, such as `not client(c, Vip)`.

The names of the source are kept, except the few that Prolog reserves: `call`,
`once`, `is` and type tests such as `integer`. These become `'h:call'` and so on.

## Diagnostics

Messages are part of the language. They name the rule and the case, and show where a
proof stops:

```
warning: `shipping` promises a result (: Int), but this could not be proved
 --> pricing.herbrand:1:6
  |
1 | rule shipping(t: Int): Int
  |      ^^^^^^^^
  help: add a case, declare the result as Int?, or write `law shipping is defined`

stuck, knowing
    t <= 50
    t >= 50
when looking for
    shipping(t) = result
```

Herbrand never says that a law is *false*, only that it is *not proved*. To find a
counterexample, read the facts where the proof stops, or ask for the opposite of the law with
`herbrand query`.

## Not in scope for now

Storage, reactivity, incremental evaluation and hosting. The long-term aim is an
executable business core over a reactive database, starting with an embedded
engine, but the language comes first.
