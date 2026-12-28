# Herbrand

A small typed logic language for business rules that you can **run, query and prove**.

> Status: early. Only the parser and the type checker exist: nothing is proved or
> executed yet. The syntax may still change.
>
> `cargo run -- check examples/pricing.herbrand`

```
symbol Person
type Segment = Vip | Standard

input client(id: Person, segment: Segment)

given one_segment(c, s1, s2):
  client(c, s1), client(c, s2) -> s1 = s2

rule discount(c: Person): Int?
| vip: client(c, Vip) -> discount(c) = 10
| std: client(c, Standard), not client(c, Vip)
       -> discount(c) = 0

law vip_gets_ten(c):
  client(c, Vip) -> discount(c) = 10
```

## Why

Rules written in Prolog are executable and can answer several questions from one
definition. Proving things about them is another matter: the proof tool sees
Prolog's search behaviour, so success, failure and termination must be handled
separately.

Herbrand restricts the language first. Programs terminate and negation is
well-behaved, so a rule has one plain logical meaning, and proofs can use it.

- **Run**: rules compile to ordinary Prolog, executed by SWI-Prolog.
- **Query**: a rule is a relation, so it can be asked in several directions.
- **Prove**: a `law` is checked for every possible input, not a few test cases.

## Documentation

| Document | Content |
| --- | --- |
| [docs/language.md](docs/language.md) | Syntax and meaning of each construct |
| [docs/semantics.md](docs/semantics.md) | What a program means, and what is rejected |
| [docs/kernel.md](docs/kernel.md) | Proof engine design and what must be trusted |
| [docs/architecture.md](docs/architecture.md) | Compiler pipeline |
| [docs/roadmap.md](docs/roadmap.md) | Milestones and exit criteria |
| [docs/decisions.md](docs/decisions.md) | Choices made, reasons, open questions |

## Name

After Jacques Herbrand, the French logician whose work underlies the semantics
of logic programming.
