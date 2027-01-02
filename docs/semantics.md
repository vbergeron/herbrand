# Semantics

## Meaning of a program

A *world* is a finite set of `input` tuples that have the declared types and
satisfy every `given`. For a given world, the derived relations are the least
ones closed under the rules, computed stratum by stratum. What cannot be derived
is false: the world is closed.

Functional notation is expanded into relations. `total(x) = n` is the atom
`total(x, n)`, and a nested call introduces an intermediate variable.

An equality between two calls, such as `f(a) = g(b)`, holds only when
both results exist and are equal. It reads as "there is an `x` such that
`f(a, x)` and `g(b, x)`". Two consequences:

- `f(a) = f(a)` is not always true: it says that `f(a)` has a result.
- `f(a) != g(b)` also requires both results, so it is not the negation of
  `f(a) = g(b)`. When a result is missing, both are false.

## Static conditions

A program is rejected unless all of these hold.

1. **Subset.** No cut, no if-then-else, no assert, no meta-call.
2. **Types.** Every variable has one type; every constructor is declared.
3. **Modes.** Arguments are inputs and the result is an output. Inputs of a call
   are known before the call, and the declared direction yields plain values.
   The order of the conditions does not matter. An `input` or a `fact` can also be
   called without its arguments, to list its tuples; so can a rule that is not
   recursive and whose cases all start from such relations.
4. **Negation.** `not p(...)` has no unbound variable, and no relation depends on
   its own negation, directly or not (stratification).
5. **Termination.** Each recursive relation has one argument that gets strictly
   smaller at each call, including between rules that call each other:
   - data: a strict part of what the caller received, as written in the
     conclusion of the case (lists, and trees made of records and lists);
   - a `Nat`: a smaller number, according to the conditions of the case that call
     nothing.

   Neither can go on for ever. An `Int` can, so `f(n - 1)` is rejected on an
   `Int`, even under a condition such as `n > 0`.
6. **Cases.** The promise made by the result type is proved. Without a proof,
   it is a warning, or an error with `--strict`.
7. **Hypotheses.** The premises of a `given` list the values of its variables, so
   that it can be checked on the data.

Under condition 4, a program has exactly one model: this is proved in Rocq, in
`formal/Model.v`. Under conditions 3 to 5, a failed search and falsity coincide, so
proofs need a single logical reading of each relation. This second point is an
argument, not yet a mechanised theorem.

## Negation compared

| | Prolog | Herbrand | ASP |
| --- | --- | --- | --- |
| "not p" means | The search for `p` failed | `p` is false in the only model | `p` is absent from this model |
| Models | Not a runtime notion | Exactly one | Zero, one or several |
| Cycle through negation | Loops | Rejected | Allowed |

## Arithmetic

Integers are handled through constraints only. In the emitted Prolog these are
`#=`, `#<`, `#>=` and so on. A constraint can appear before the calls that fix its
variables. In the declared direction, each constraint must end up fully
determined.

## Conditions of the types

The type of a value is part of the meaning: a relation holds only for values that satisfy the
conditions of their types, and a law speaks only about them. In each case of a rule, the other conditions
must imply those of the result (`verify::lost_results`). So a result that is computed is always an
answer, and a program without this proof is refused.

## Known limits

- **Contradictory hypotheses** would make every law provable. `given`s that
  hold without any data do not contradict each other. Otherwise the program is rejected when
  the kernel checks a proof of the contradiction. The search looks for one. The author can also
  write it with tactics, as a law without conditions whose conclusion is never true:
  `law absurd(n): n = n + 1`. Without a proof it is a warning, even in strict mode, because
  nothing in a program can show that some data exists. Hypotheses that hold only when an
  `input` is empty give a warning, when the search can prove it.
- **Recursion over facts is rejected**, for example reachability in a graph: the
  data may contain a cycle. Tabling is the likely answer.
- **Recursion with a term of the same size** is rejected, even when the next call
  makes it smaller.
- **Products of unknowns** are supported, but some true laws about them stay
  unproved: see the limits in `docs/kernel.md`.
- **No dates, decimals or text** yet.
