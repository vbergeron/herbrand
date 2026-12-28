# Decisions

## Origin

The project starts from a deterministic, cut-free Prolog rule engine and an
attempt to prove properties of it with LPTP, whose ergonomics were
unsatisfactory. The goal is one code base that is also the execution, can be
queried by design, and supports arbitrary theorems. *Out of the Tar Pit* is a
guiding reference, especially on removing control from the logic.

## Decided

| Decision | Reason |
| --- | --- |
| Start from a subset of Prolog | Matches the existing rule base; executable from day one |
| Execute with SWI-Prolog | Mature, and CLP(FD) is available |
| Prove in Rust | Checking works without Prolog, with a kernel separate from the search |
| Integer constraints as the only arithmetic | Reversible queries, order-independent, usable in proofs |
| First order, no parametric types for now | Keeps the core small |
| `->` for implication, `:` for the result type | `=>` is easily confused with `>=`; `-->` means a grammar rule in Prolog |
| `fact`, `input`, `given`, `rule`, `law`, `admit law` | One word per role; `law` is always a proved statement |
| Language before platform | Storage and reactivity are postponed |

## Considered and rejected

| Option | Why not |
| --- | --- |
| Facts modelled as `:= True` in Rocq | Makes every instance provable, so proofs say nothing about the data |
| Full calculus of constructions | Not needed for first-order rules |
| Scryer Prolog for execution | Attractive for embedding, but less mature than SWI. May be revisited |
| Unrestricted negation, as in ASP | Several models or none; the rules here are deterministic |
| A single keyword for `given` and `law` | An unprovable law could silently become an assumption |

## Evidence so far

An earlier Prolog prototype of the checker (called `kin`, not in this repository)
accepted a pricing example, proved its 13 laws and ran it in SWI. On 11,500
randomly generated statements it proved 2,464, and exhaustive tests on small
worlds found no counterexample to those. The random test did not cover induction.
The prototype used annotated Prolog, not the syntax described here.

## Open questions

Blocks M1:

1. **Opaque types.** Is `type Person`, with no definition, the right way to
   declare identifiers that come from outside?
2. **Partial results.** Should `f(a) = g(b)` require both results to exist?
3. **Constructors with arguments**, such as `Money(10, Eur)`: in M1, or records
   only?
4. **File extension.**

Later:

5. **Licence.** None chosen yet.
6. **Name.** A small "Herbrand Programming Language" already exists
   (github.com/herbrand-lang). Fine for private use, to reconsider before a wide
   release.
7. **Scopes and actions.** An action should declare the slice of state it reads
   and writes, and absence should only be readable inside that slice.
   A simplified case was proved in Rocq; the general theorem is open.
