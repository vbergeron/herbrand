# Writing proofs

Status: **decided** by the owner, and implemented. The
core is checked in Rocq, in [`formal/Script.v`](../formal/Script.v).

- An agent writes proofs with tactics, instead of a search that keeps growing.
- **A law without a proof is a warning, or an error with `--strict`.** The search never
  runs on a law by itself: one writes `proof auto`.
- **Nothing closes without being written.** Each branch ends with the tactic that closes it.
- Every command checks the proofs: `check`, `prove`, `emit` and `query`.

## Why

An agent is good at what the search does badly: choosing an idea, and stating the law
that is missing. It may be wrong as often as it likes, since the kernel checks every
step. In exchange, a proof must be written, readable, and quick to check again.

The search proves `even(n) -> not even(n + 1)` with more than 100 steps, by
trying small numbers one after the other. The idea takes 15 lines:

```
law alternate(n): even(n) -> not even(n + 1)
proof
  induction even(n)
  | zero:
    split even(1)
    | yes:
      cases even(1)
      arith
    | no: exact
  | next:
    use alternate(n - 2)
    split even(n + 1)
    | yes:
      cases even(n + 1)
      | zero: arith
      | next: absurd
    | no: exact
```

## Tactics

| Tactic | Effect |
| --- | --- |
| `induction a`, `induction even(n)` | First line only. On a variable or on a premise; one branch for each constructor or case. On an integer there is no branch: the law can be used for any smaller value from 0 |
| `cases a`, `cases even(n)` | How was this value built? Which case gave this fact? |
| `split t >= 50` | Two branches, `yes` and `no` |
| `use s.valid` | A condition of the type of the record `s` |
| `use name(x, y)` | An instance of a law, a `given`, a case (`shipping.free(t)`), or the law itself under induction |
| `have x <= y` | A consequence of the facts, by arithmetic. Anything harder is a separate law |
| `compute` | Opens the calls that only one case can answer |
| `exact` | Closes the branch: the goal is among the facts |
| `absurd` | Closes the branch: two facts contradict each other, such as `even(n)` and `not even(n)` |
| `arith` | Closes the branch: the goal, or a contradiction, follows from the comparisons among the facts |
| `auto` | The search, on what is left. As the only tactic, it also tries the possible inductions |
| `?` | Not finished: shows what is left |

Four rules replace the rest:

1. **Facts are named by what they say**, never by a number: `cases even(n)`, not
   `cases H3`. The result of a call is written as the call. Two integers are the same
   when the equalities among the facts give them the same value.
2. **Every branch is written, and ends with `exact`, `absurd`, `arith` or `auto`.** The other
   tactics never close anything. When one of the three first tactics would do, the message
   about the unfinished branch says which.
3. **The branches are named**, after the cases of the rule or the constructor, such as `| Rate(r):`. Adding a case
   to a rule thus points to the proofs that must consider it. Only the cases whose values do
   not match are left out: `cases even(1)` has no branch `zero`, and since one branch is left,
   the script continues on the next line.
4. **Equalities are applied at once**, and a value such as `n - 2` needs no name.

A branch where nothing is left, or lines after the end of a proof, are reported: remove
them.

New variables take the names of the rule, or of the pattern: `| [x, ..r]:`. If a name
is taken, the branch must rename it: `| next with b = s:`. It need not when the value can
be written another way, such as `n - 2`.

The conditions of a `use` must be among the facts. Write `have t >= 50` before
`use shipping.free(t)`, when the fact is `t >= 60`. Two comparisons are the same fact when they
have the same form once the names are replaced by their values: `n + 2 >= 2` is `n >= 0`. A
comparison of known numbers needs no fact.

`use` a case with the arguments of the rule, not its variables: `use even.next(n + 2)`
gives `even(n + 2)`.

One tactic per line. The `|` of the branches of one tactic are in the same column, and
what belongs to a branch is on its right.

The search does not find this one:

```
law difference(a, b): even(a), even(a + b), b >= 0 -> even(b)
proof
  induction even(a)
  | zero: exact
  | next:
    cases even(a + b)
    | zero: arith
    | next:
      use difference(a - 2, b)
      exact
```

Two more examples:

```
law shipping_bounded(t): shipping(t) <= 5
proof
  split t >= 50
  | yes:
    compute
    exact
  | no:
    compute
    exact

law total_concat(a, b): total(a ++ b) = total(a) + total(b)
proof
  induction a
  | []:
    compute
    exact
  | [x, ..r]:
    use total_concat(r, b)
    compute
    arith
```

## What stays automatic

- **The conditions of the types and of the induction**: that `n - 1` is a `Nat`, or smaller
  than `n`. These are not goals of the law. Arithmetic is tried, and a refusal is an error.
- **The cases that `compute` leaves out**, because their conditions contradict the facts.
- **The promises of the rules**, tried by the search, unless their proof is written.

`auto` receives no new heuristics, and can shrink later.

Arithmetic used to close the branches too. This was removed by the owner: the solver was called
everywhere, and most of the time for nothing. In the French income tax, these failures took 26
seconds out of 30.

**There is one tactic for numbers**, decided by the owner: `arith` chooses the sums, the rounding,
the cases, the squares and the products by itself. It does what `lia` and `nia` do in Rocq. How it
works, and where it stops, is in [kernel.md](kernel.md#arithmetic-certificates).

**Counterexamples are not automatic.** A law that is not proved may be false. The agent decides,
with the facts where the proof stops. It can also ask for the opposite of the law: for
`a <= b -> to_pay(a) <= to_pay(b)`, the query `a? <= b?, to_pay(a?) > to_pay(b?)` gives every
counterexample. A law about an `input` needs data for that.

Open: an e-graph, which groups the expressions known to be equal, could help `auto` to combine
equalities. It would stay outside the kernel, and only suggest steps. First, find real laws where
`auto` fails for this reason.

## The loop of an agent

There is no session to keep open. The agent edits the file and runs:

```
$ herbrand prove rules.herbrand alternate
warning: the law alternate: `even(n)` is not smaller than the premise of the induction
  --> rules.herbrand:12:9
   |
12 |     use alternate(n)
   |         ^^^^^^^^^
   help: smaller: `even(n - 2)`

facts
  n >= 0
  even(n)
  n - 2 >= 0
  n >= 2
  even(n - 2)      (smaller)
goal
  not even(n + 1)

environment

rule even(n: Nat)
| zero: even(0)
| next: n >= 2, even(n - 2) -> even(n)

UNPROVED  alternate
```

- The environment contains the rules, facts and inputs that appear in the facts and the goals,
  then each `given` and each earlier law about them. Only laws that can be used are shown.
- All the branches are reported at once, each with its first error or its `?`.
- A message says what is missing: the premise that is not among the facts, or the
  branch that is not covered.
- A law that is not proved is never used by another.
- The command succeeds only when the law is proved. `--json` gives the same content.
- `check` shows the facts and the goal of all the laws, without the environment.

## Promises

`rule total(ls: [Line]): Int` states two laws: there is a result, and only one. The search
tries them. When it fails, or takes too long, write the law and its proof:

```
rule gift(n: Nat): Nat
| pair:  even(n) -> gift(n) = 0
| other: odd(n)  -> gift(n) = 1

law gift is defined
proof
  split even(n)
  | yes:
    use gift.pair(n)
    exact
  | no:
    use one_of(n)
    use gift.other(n)
    exact

law gift is unique
proof
  cases first
  | pair:
    use not_both(n)
    cases second
    | pair: exact
    | other: absurd
  | other:
    cases second
    | pair:
      use not_both(n)
      absurd
    | other: exact
```

`one_of(n): not even(n) -> odd(n)` and `not_both(n): even(n) -> not odd(n)` are laws written before.

- The parameters have the names of the header.
- In `law gift is unique`, the two results are called `first` and `second`. `cases first` asks which
  case gave the first one. A parameter of the same name hides them: rename it.
- After `induction`, `use gift(n - 1)` is the promise itself for a smaller value: the result
  exists, or the two results among the facts are equal.
- A rule `: B?` only has `is unique`.
- **It is a law like the others.** Its proof can use the laws written before it, and those written after
  can use the promise. Without a proof, it is a warning. `admit law gift is unique` is possible.
- `auto` can use the laws written before, while the search of the promises runs before all the laws.
  Here it is enough for both proofs.
- A rule that calls `gift` waits for these laws, then the search tries its own promises.

`herbrand prove rules.herbrand 'gift is unique'` shows one of them.

**Decided by the owner**: a promise is written as a `law`, such as `law step is unique`, and not as
`proof step: unique`. The word `defined`, the names `first` and `second`, and the meaning of
`use gift(n - 1)` in `is unique` are decided too.

## What Rocq says

A tactic is translated to a step of the kernel, so it can add no trust. `Script.v`
proves four things about this translation:

| Property | Theorem | Consequence |
| --- | --- | --- |
| A finished script proves a true law, even if the solver is wrong | `script_ok` | Neither the tactics nor the solver are trusted |
| Closing every `?` closes the proof | `enough` | What the agent sees is all that is left |
| A finished script stays finished when facts are added | `robust` | One more premise in a law does not break its proof |
| Whatever the kernel accepts has a script | `complete` | Naming facts by what they say loses nothing |

The last two assume a solver that finds a certificate whenever there is one. The real
one has limits: then `have` helps it. They also impose one rule on the implementation:
**when the same fact is known twice, take the smaller derivation**, or an induction
that is allowed would be refused.

`Examples.v` runs `alternate` as such a script. Its steps are smaller than the ones
above: rule 2, rule 4, `compute`, names and syntax are not modelled. A mistake there
can refuse a good proof, not accept a bad one.

## Steps

1. `proof` blocks, the tactics, and `herbrand prove`. **Done**: `src/script.rs`, with
   the examples in `tests/cases/scripts.herbrand` and random scripts in `tests/fuzz.rs`.
2. Proofs of promises, as above. **Done**: `tests/cases/promise_proofs.herbrand`.
3. **Next**: an agent proves laws about real rules. What it struggles with decides what comes
   next: a tactic, a message, or a type.

The kernel did not change.
