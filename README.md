<img src="book/logo/herbrand.svg" width="96" alt="">

# Herbrand

A small typed logic language for business rules that you can **run, query and prove**.

> Status: early. Milestone 1 works: the example below is proved and executed. It
> has not met real rules yet, and the syntax may still change.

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
proof
  use discount.vip(c)
  exact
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
  Its proof is written with a few tactics, and a small kernel checks it.

## Try it

```
$ cargo run -- check examples/pricing.herbrand
proved    shipping_bounded
proved    vip_gets_ten
proved    total_concat
ok
$ cargo run -- query examples/pricing.herbrand 'total([{ qty: q?, price: 10 }]) = 50'
q? = 5
$ cargo run -- query examples/pricing.herbrand 'shipping(t?) = 0'
t? >= 50
```

`check` needs only Rust. `query` also needs SWI-Prolog. `emit` prints the Prolog
program, to load in your own.

[examples/air](examples/air/README.md) is larger: the rights of air passengers in Europe, with its
laws, its data, and what the Court of Justice decided.

Agents start with [AGENTS.md](AGENTS.md). `./setup.sh` says which tools are missing.

## Documentation

| Document | Content |
| --- | --- |
| [docs/language.md](docs/language.md) | Syntax and meaning of each construct |
| [docs/semantics.md](docs/semantics.md) | What a program means, and what is rejected |
| [docs/types.md](docs/types.md) | Where the type system is going: conditions, sigma types, directions |
| [docs/implementation.md](docs/implementation.md) | How to build it, step by step |
| [docs/kernel.md](docs/kernel.md) | Proof engine design and what must be trusted |
| [docs/architecture.md](docs/architecture.md) | Compiler pipeline |
| [formal/](formal/README.md) | The rules of the kernel, proved correct in Rocq |
| [docs/proofs.md](docs/proofs.md) | Proofs written with tactics, by a person or an agent |
| [book/](book/README.md) | *The Herbrand Book*: start here if you do not know logic |
| [docs/actions.md](docs/actions.md) | How data is written and changed: actions and changes |
| [docs/connectors.md](docs/connectors.md) | How data is checked, kept with its history, and read |
| [docs/versions.md](docs/versions.md) | Versions of the rules, next to those of the data |
| [docs/roadmap.md](docs/roadmap.md) | Milestones and exit criteria |
| [docs/decisions.md](docs/decisions.md) | Choices made, reasons, open questions |

## Name

After Jacques Herbrand, the French logician whose work underlies the semantics
of logic programming.
