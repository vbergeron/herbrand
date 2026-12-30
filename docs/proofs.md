# Writing proofs

Status: the direction is **decided** by the owner: an agent writes proofs with
tactics, instead of a search that keeps growing. Everything else here is
**proposed**, and nothing is implemented. The core is checked in Rocq, in
[`formal/Script.v`](../formal/Script.v).

## Why

An agent is good at what the search does badly: choosing an idea, and stating the law
that is missing. It may be wrong as often as it likes, since the kernel checks every
step. In exchange, a proof must be written, readable, and quick to check again.

The present search proves `even(n) -> not even(n + 1)` with more than 100 steps, by
trying small numbers one after the other. The idea takes 8 lines:

```
law alternate(n): even(n) -> not even(n + 1)
proof
  induction even(n)
  | zero:
    split even(1)
    cases even(1)
  | next:
    use alternate(n - 2)
    split even(n + 1)
    cases even(n + 1)
```

## Tactics

| Tactic | Effect |
| --- | --- |
| `induction a`, `induction even(n)` | First line only. On a variable or on a premise; one branch for each constructor or case |
| `cases a`, `cases even(n)` | How was this value built? Which case gave this fact? |
| `split t >= 50` | Two branches, `yes` and `no` |
| `use name(x, y)` | An instance of a law, a `given`, a case (`shipping.free(t)`), or the law itself under induction |
| `have x <= y` | A consequence of the facts, by arithmetic. Anything harder is a separate law |
| `compute` | Opens the calls that only one case can answer |
| `auto` | The present search, for a small goal |
| `?` | Not finished: shows what is left |

Four rules replace the rest:

1. **Facts are named by what they say**, never by a number: `cases even(n)`, not
   `cases H3`. The result of a call is written as the call. Two integers are the same
   when arithmetic shows it.
2. **A branch that closes by itself is not written.** It closes when the goal is among
   the facts, when facts contradict each other, or by arithmetic. In `alternate`,
   `split even(1)` leaves one branch, so the script continues on the next line.
3. **The other branches are named**, after the cases of the rule or the constructor.
   A branch that is missing or unknown is an error. Adding a case to a rule thus points
   to the proofs that must consider it.
4. **Equalities are applied at once**, and a value such as `n - 2` needs no name.

New variables take the names of the rule, or of the pattern: `| [x, ..r]:`. If a name
is taken, the branch must rename it: `| next with n = m:`.

Two more examples:

```
law shipping_bounded(t): shipping(t) <= 5
proof
  split t >= 50
  | yes: compute
  | no: compute

law total_concat(a, b): total(a ++ b) = total(a) + total(b)
proof
  induction a
  | []: compute
  | [x, ..r]:
    use total_concat(r, b)
    compute
```

## What stays automatic

- **Arithmetic.** Nobody wants to write that `t >= 50` and `t < 50` contradict each
  other. The solver gives a certificate, and the kernel checks it.
- **Counterexamples.** They come first: no agent should work on a false law.
- **`auto`**, as it is today. It receives no new heuristics, and can shrink later.

## The loop of an agent

There is no session to keep open. The agent edits the file and runs:

```
$ herbrand prove rules.herbrand alternate
law alternate, branch next, line 9: `use alternate(n)` does not apply
  `even(n)` is not smaller than the premise of the induction
  smaller: even(n - 2)

facts
  n >= 0
  n - 2 >= 0
  even(n)
  even(n - 2)      smaller
goal
  not even(n + 1)
```

- All the branches are reported at once, each with its first error or its `?`.
- A message says what is missing: the premise that is not among the facts, or the
  branch that is not covered.
- `check` runs every proof. A `?` is never accepted, and a law with one is never used
  by another.
- `--json` gives the same content.

## Promises

`rule total(ls: [Line]): Int` states two laws: there is a result, and only one. Most of
them are easy, so `auto` still tries them. When it fails, the proof is written after the
rule: `proof total: exists` or `proof total: unique`, then tactics.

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

1. `proof` blocks, the tactics, and `herbrand prove`. **Done when** the three proofs
   above are accepted, and each kind of error has a case in `tests/cases`.
2. Proofs of promises. `by induction(a)` and `by split(c)` disappear: there is one way
   to write a proof. The present cases move to `proof` blocks, without changing a law.
3. An agent proves laws about real rules. What it struggles with decides what comes
   next: a tactic, a message, or a type.

The kernel does not change.

## Questions for the owner

1. **A law without `proof`**: is it reported as unproved, or does `auto` try it?
   Proposed: unproved, after looking for a counterexample. One writes `proof auto` to ask
   for the search. Checking is then fast, and nothing depends on a hidden heuristic.
2. **The syntax** above.
