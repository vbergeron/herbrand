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
| `symbol Person` for opaque identifiers | A `type` without a definition could be a mere omission |
| Constructors without arguments in M1, records only | The M1 example does not need more |
| Source files end in `.herbrand` | Unambiguous |
| `f(a) = g(b)` requires both results to exist | The relational reading, without a hidden negation |
| A call without a result makes the condition false, even under `not` | Same reading as `f(a) = g(b)` |
| The promises `: B` and `: B?` are proved like laws | Types check the shape of a result, not that exactly one exists |
| Unproved is a warning, or an error in strict mode | A correct rule must not be blocked by an incomplete search |
| In a query, `s?` is a variable and `c42` a symbol; a symbol that is not a simple name has double quotes | Without a mark, `client(c42, s)` would list every customer. In a rule, every name is a variable, so no mark is needed |
| `query` answers with a warning when a law is not proved | A law does not change the answers, and asking helps to understand the failure |
| Structural recursion is accepted: each call gets a strictly smaller term | It always stops, and the proof by induction follows the same shape |
| `Nat` and `Int` are two types, both handled by constraints | A `Nat` has a lowest value, which lets a recursion count down |
| A variable used both as an `Int` and as a `Nat` is an `Int` | A law must not silently forget the negative values |
| The order of conditions has no meaning | Rules are logic; the compiler orders them |
| Certificates can multiply constraints | Rules are full of `quantity * price`; checking a product stays simple |
| An `Int` used as a `Nat` adds the condition `>= 0` | A relation on `Nat` has no tuple with -1; missing cases are still reported |
| Induction on a variable, or on a premise | `induction a` follows a value, `induction even(n)` follows the rule that gave a fact |
| Non-recursive rules can be listed | "Any number of answers" would be useless otherwise |
| `split` refuses a call that may have no result | "No" would mix "another result" and "no result" |
| Herbrand does not look for counterexamples. It shows where the proof stops, and the declarations that can help. This replaces a search in small random worlds | It was slow, and the agent that writes the proofs finds counterexamples better. An admitted law is no longer tested either |
| Contradictory `given`s are refused when the kernel shows the contradiction, by a search or with tactics. This replaces a random test | Everything would be provable. When only empty data satisfies them, it is a warning |
| The relation is the base of the type system, on the model of LF: see `docs/types.md` | Rules are relations; a function is one with a promise |
| Types can carry a condition, and be sigma types; the evidence is erased | `Nat` and the promises are already special cases |
| A rule can promise several directions, each one checked | Any relation can be read backwards, but few are guaranteed to stop |
| A `[Nat]` is accepted as an `[Int]`; an `[Int]` used as a `[Nat]` adds the condition `l: [Nat]` | Nothing is lost: a value has one shape, and a condition is a relation on it. See `docs/types.md` |
| No branch of a proof closes by itself: it ends with `exact`, `absurd`, `arith` or `auto` | Tactics must be explicit. Calling the solver everywhere cost more than the proofs |
| An agent writes proofs with tactics, instead of a more and more complex search; see `docs/proofs.md` | It chooses ideas and lemmas better than heuristics, and the kernel checks everything |
| A law without a proof is a warning, or an error in strict mode; the search runs on it only with `proof auto` | What is proved, and how, can be read in the file; nothing depends on a hidden heuristic |
| Facts are named in a proof by what they say, not by a number | A proof stays readable, and valid when a premise is added |
| `proof` replaces `by` | One way to write a proof |
| A comment is `# text`, or `### text ###` on several lines | Chosen by the owner, to replace `--`. Four `#` in a row are refused: they could open a comment, or only be a line of decoration |
| Every condition on a type is a named member of a record, `{ price: Nat, rebate: Nat, valid: rebate <= price }`; there is no `where` | Chosen by the owner. One way to write a condition, and the fact has a name that a proof can use. The price: a `Percent` is a record, so its value is `rate.n`. See [types.md](types.md) |
| A case whose result may not have its type is refused | The result would disappear without a word |
| `Nat` is a primitive type, written without a record | Chosen by the owner, as an exception to the rule above |
| A result whose condition depends on the parameters is a record in the header: `rule discount(price: Nat): { amount: Nat, valid: amount <= price }` | Chosen by the owner, for now. The parameters are only in scope there |
| Language before platform | Storage and reactivity are postponed |

## Decided during milestone 1

The owner has reviewed all the choices made on their behalf. They are in the table
above.

## Considered and rejected

| Option | Why not |
| --- | --- |
| Facts modelled as `:= True` in Rocq | Makes every instance provable, so proofs say nothing about the data |
| Full calculus of constructions, or a core based on functions as in Lean | Not needed for first-order rules; types would have to compute with total functions |
| Scryer Prolog for execution | Attractive for embedding, but less mature than SWI. May be revisited |
| Unrestricted negation, as in ASP | Several models or none; the rules here are deterministic |
| Data in JSON files, one for each `input` | A second way to write a row. The owner preferred effects in the language: [actions.md](actions.md) |
| `arith with (a >= 2) * (b >= 3)`, where the author gives the products | One tactic that chooses is better. The products are tried only when the rest fails |
| A crate for the arithmetic solver | `farkas-core` gives certificates, but for fractions only, and replaces the memory allocator of the program. `nocompiler-logic` rounds, but adds facts two by two, which grows quickly. SMT solvers such as `oxiz` are very large. All were young in January 2027. The first two gave the ideas: the simplex method, and rounding in the certificate. Ours has no dependency. A faster simplex would not change much: on the income tax, it takes about 0.5 seconds out of 3, and memory allocation was the real cost |
| A single keyword for `given` and `law` | An unprovable law could silently become an assumption |

## Evidence so far

An earlier Prolog prototype of the checker, kept in `archive/kin`, accepted a pricing example, proved its 13 laws and ran it in SWI. On 11,500
randomly generated statements it proved 2,464, and exhaustive tests on small
worlds found no counterexample to those. The random test did not cover induction.
The prototype used annotated Prolog, not the syntax described here.

The Rust version proves the same laws, and leaves the same false ones unproved.
On 1,000 random laws, some of them by induction, it proved about 200. A search in
small random worlds found no counterexample to those.

## Open questions

1. **`_` under `not` or in the conclusion of a law.** Rejected for now, because
   it could mean "every value" or "some value". Laws therefore cannot yet state
   that a tuple exists. Proposed: keep rejecting until real rules need it.
2. **Licence.** None chosen yet.
3. **Name.** A small "Herbrand Programming Language" already exists
   (github.com/herbrand-lang). Fine for private use, to reconsider before a wide
   release.
4. **Proofs about actions.** Actions exist: see [actions.md](actions.md). To prove what they
   keep, an action may have to declare the slice of state it reads and writes, and absence
   should only be readable inside that slice. A simplified case was proved in Rocq; the general
   theorem is open.
