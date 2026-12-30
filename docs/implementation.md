# Implementing the types

Status: **proposed**. This is the working plan for the
[specification](types.md#specification). It assumes that you have read it.

## Principles

- **Evolve the present kernel, do not rewrite it.** It already has the right shape:
  the changes are listed below, and the rest must not move.
- **The Rocq model is the reference for the rules.** If the Rust code must differ,
  change the model first, and prove it again: `formal/check.sh`, 15 seconds.
- **One pull request for each step.** Each one leaves `./check.sh` green and the
  examples unchanged, except where this page says otherwise.
- A proof that is lost is a problem of the search. Never answer it by accepting more
  in the kernel, or by weakening the example.

## Rust and Rocq

| Rust, `src/kernel/mod.rs` | Rocq, `formal/Kernel.v` | Difference |
| --- | --- | --- |
| `Ty` | `shape` | Rust still has `Nat` (step K1) |
| `Sequent::hyps: Vec<Lit>` | `list (mark * lit)` | No marks (step K3) |
| `Sequent::step` | `with_laws` | |
| `holds` | `holds` | Same four sorts of evidence |
| `has_type` | `tshape` | Rust also looks for `n >= 0` (K1) |
| `is_smaller` | `smaller` | Rust: data and `Nat` only (K1, K3) |
| `Equate` | `Inject`, `Clash`, `Subst` | One unification in Rust, small steps in Rocq |
| `Unfold`, `Cases` | Same names | Rust also applies the equalities at once |
| `Step::Induction` | `start` | A step in Rust, the initial state in Rocq |
| `kernel/arith.rs` | `Arith.v` | |
| `Theorem::admitted` | None | Admitted laws are plain hypotheses in Rocq |

Two checks are explicit in Rocq, and true by construction in Rust: a case only uses
its own variables, and a sequent only uses variables of its context.

## Steps

### K1. Take `Nat` out of the kernel

No visible change.

- `Statement` and `Clause` contain the literals `n >= 0` when they are built, in
  `lower` and `verify`. Today `core::naturals` adds them on the fly. For an unknown
  of the goal, the literal is one more goal.
- `has_type` accepts any integer as an `Int`, and no longer looks for a hypothesis.
- `Induction` on an integer: `Source::Induction` carries the evidence for `0 <= t`
  and `t < bound`. The static check of termination still asks for a `Nat`.
- An `input` with a `Nat` gives a generated `given`. Its name must not collide with
  one of the user.
- `search`: `natural_parts` disappears; the literals are ordinary premises.

Done when: all the cases of `tests/cases` give the same answers, `Ty::Nat` does not
appear in `src/kernel`, and `an_integer_is_not_always_a_natural_number` still
refuses its forged proofs.

Risk: more hypotheses, thus a slower search. Measure `./check.sh` before and after.

### K2. Generated relations, and `[Nat]` as an `[Int]`

- `types/naturals.rs`: a list or a record with `Nat` inside is compared by
  inclusion, and variables take the closest common type.
- `lower` generates `valid_T` where a type contains a condition, for lists, records
  and trees, and the literals of the table "Where the literals go".
- `verify` states and proves the inclusions `valid_[A](l) -> valid_[B](l)` that the
  program uses.
- `prolog`: `valid_T` is only emitted where a value can be produced by a call that
  does not know the condition. See "Reading backwards" in `types.md`.
- `eval`: only generates values that satisfy the conditions, as today for `Nat`.
- Diagnostics never show the name `valid_...`: say "an element of `l` may be
  negative".

Changes on purpose: the case `error 1: a list of Nat is not a list of Int` of
`naturals.herbrand` becomes accepted. The owner has decided it. New cases:

| Program | Expected |
| --- | --- |
| `total(l: [Int])` called with a `[Nat]` | Accepted |
| `nats(l) -> total(l) >= 0`, with `l: [Nat]` | Proved |
| `total(l) >= 0`, with `l: [Int]` | False: `l = [-1]` |
| `f(l: [Nat]): Int` called with an `[Int]`, with a promise | The missing case is reported |
| A `[Nat]` found by `total(l) = 3` | No negative element |
| The same with a record and a tree that contain a `Nat` | Same answers |

### K3. Induction on a derivation

Independent of K1 and K2: only the kernel and the search change.

- `Mark { Plain, Upto, Below }` on each hypothesis, and `Unfold` propagates it.
- `Measure { Data(var), Int(var), Derivation(premise) }` in `Step::Induction`.
- `search`: tries it when a premise is a recursive relation, after the other forms
  of induction.
- The syntax `by induction(even(n))` is **proposed**: ask the owner before adding it.
  The search can do without it.

Done when `even(n) -> not even(n + 1)` is proved, `even(n) -> even(n + 1)` is
refuted, and the forged proofs of `types.md` are refused in `tests/kernel.rs`.

### Then

`where` without calls (step 2 of `types.md`) comes after K2: it only adds literals to
`cond`. It waits for an answer to open question 2 of `types.md`: is a result that
disappears an error? The other steps wait for the real rules of milestone 2.

**Order: K1, K2, K3**, then stop and ask. K3 can go first if a real rule needs it.

## Finished when

- every forged proof of `types.md` has its test in `tests/kernel.rs`, and each guard,
  when removed, makes at least one test fail;
- `tests/fuzz.rs` also writes laws with `[Nat]`, and finds no counterexample to a
  proved one;
- `docs/kernel.md`, `docs/semantics.md` and `docs/language.md` describe the new
  behaviour, and `types.md` says what is implemented.
