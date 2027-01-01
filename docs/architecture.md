# Architecture

```
source
  |  parse, types, modes, stratification, termination
  +--> tactics, search --> kernel --> report
  +--> evaluator --> counterexamples
  +--> Prolog emitter --> SWI-Prolog
```

Checking needs no Prolog installation. Running does.

| File in `src/` | Role | Trusted |
| --- | --- | --- |
| `lexer`, `parser`, `types` | Source to a typed syntax tree | yes |
| `lower`, `core` | Core language: relations and clauses only | yes |
| `statics` | Modes, negation, termination | yes |
| `source` | A program as a set of declarations, to compare and merge | no |
| `kernel` | Checks proofs, builds theorems | yes |
| `script` | Turns tactics into steps of the kernel | no |
| `search`, `linear` | Finds proofs and arithmetic certificates | no |
| `verify` | States the promises and runs the proofs | yes |
| `data` | Values from outside, checked against the types | yes |
| `action` | Actions and changes: what they do to the rows | yes |
| `rules` | A program with its data, and the questions about them | yes |
| `eval` | Reference evaluator and counterexamples | to check data only |
| `prolog` | Emitter, and the printer of answers | to execute only |

Three outcomes are possible for a law, and for the result promised by a rule:

| | Normal mode | `--strict`, for releases |
| --- | --- | --- |
| Proved | accepted | accepted |
| Neither proved nor refuted, or without a proof | warning | error |
| Proved, with a part of the proof that is not needed | warning | error |
| Refuted by a counterexample | error | error |

`--strict` also refuses every `admit law`. An unproved statement is never used in
another proof. `emit` runs a program that has only
warnings. `query` also runs it when a law is false, with a warning: a law does not
change what the rules compute. A rule that breaks its promise is always refused.

`--explain` shows where a missing proof stops: what is known, and what is still
to prove. `herbrand prove FILE LAW` shows it for one law: see [proofs.md](proofs.md).

The crate `history/` keeps versions of data. It knows nothing about the language: see
[connectors.md](connectors.md#history). The crate `base/` is the only one that uses both: it keeps the
rules and the data in a folder, and asks SWI-Prolog. The command `herbrand` is there too.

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

Messages are part of the language. They name the rule, the case and, when
possible, a concrete value:

```
error: `shipping` promises a result (: Int), but no case covers t = 50
 --> pricing.herbrand:1:6
  |
1 | rule shipping(t: Int): Int
  |      ^^^^^^^^
  help: add a case, or declare the result as Int?
```

An unproved law is called *false* only when a counterexample was found, and *not
proved* otherwise.

## Not in scope for now

Storage, reactivity, incremental evaluation and hosting. The long-term aim is an
executable business core over a reactive database, starting with an embedded
engine, but the language comes first.
