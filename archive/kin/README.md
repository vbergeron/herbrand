# kin, the archived prototype

A checker for annotated Prolog, written in SWI-Prolog before Herbrand had its own
syntax. **It is frozen**: kept as a reference and as a second opinion for the Rust
prover, not as a base to extend. Its names and comments are in French.

It does three things:

1. rejects rules outside the subset (types, modes, negation, termination);
2. proves the `claim` directives by case analysis, induction and linear arithmetic;
3. leaves the file runnable, since SWI ignores the annotations.

## Usage

Run from this directory. Tested with SWI-Prolog 9.0.4.

```
swipl -g "check('remise.pl'),halt" kin.pl
swipl -g "check('tests/faux.pl'),halt" kin.pl
swipl -g halt tests/requetes.pl
swipl tests/fuzz.pl -- 1500 2026
```

| File | Content | Expected |
| --- | --- | --- |
| `kin.pl` | The checker | |
| `remise.pl` | Pricing example | All 13 claims proved |
| `tests/faux.pl` | Claims `f*` are false, `ok*` are true | Only `ok*` proved |
| `tests/refus_*.pl` | Invalid programs | All rejected |
| `tests/requetes.pl` | Queries in several directions | Answers printed |
| `tests/fuzz.pl` | Random claims, checked on all small worlds | No `unsound` line |

The two arguments of `fuzz.pl` are the number of claims and the random seed.

## Correspondence with Herbrand

| kin | Herbrand |
| --- | --- |
| `:- data` | `type` |
| `:- open` | `input` |
| `:- pred` | `rule` |
| `:- claim` | `law` |
| none | `fact`, `given`, `admit law` |

## Limits

- No separate kernel: a bug in the proof search is not caught by anything else.
- The random test does not cover induction.
- Input data is not checked when loaded.
- Recursion over facts and mutual recursion are rejected.
