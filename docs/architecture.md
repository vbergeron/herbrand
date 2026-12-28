# Architecture

```
source
  |  parse, types, modes, stratification, termination
  +--> proof search --> kernel --> report
  +--> Prolog emitter --> SWI-Prolog
```

Checking needs no Prolog installation. Running does.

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

Laws produce no code.

## Diagnostics

Messages are part of the language. They name the rule, the case and, when
possible, a concrete value. Target:

```
shipping promises a result (: Int),
but no case covers t = 50.
  free: t > 50
  paid: t < 50
Add a case, or declare the result as Int?
```

## Not in scope for now

Storage, reactivity, incremental evaluation and hosting. The long-term aim is an
executable business core over a reactive database, starting with an embedded
engine, but the language comes first.
