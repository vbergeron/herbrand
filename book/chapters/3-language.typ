#import "../theme.typ": *

= The language <language>

A program is a list of declarations. Each kind of declaration has one keyword, and each
keyword has one role.

#grid-table(
  columns: (auto, 1fr, auto),
  table.header([Keyword], [Role], [What Herbrand does with it]),
  [`symbol`], [Names that come from outside], [Checks their use],
  [`type`], [The possible values], [Checks their use],
  [`fact`], [Fixed data, written in the program], [Checks it],
  [`input`], [Data that comes from outside], [Checks its use],
  [`given`], [What is assumed about this data], [Uses it in proofs],
  [`rule`], [What is derived], [Checks cases, ends, promises],
  [`action`], [What can change the data], [Checks its effects],
  [`law`], [What must be true], [Checks its proof],
  [`admit law`], [A law without a proof], [Reports it everywhere],
)

Types and constructors start with an uppercase letter, everything else with a lowercase
letter. A comment starts with `#` and ends with the line. A longer one is written between
two `###`.

== Types

#code("shop", "Person")

- A *symbol* is an identifier that means nothing to the program, like a customer number. Two
  of them can only be compared.
- A *choice* lists its values: a `Segment` is `Vip` or `Standard`, and nothing else. Each one can
  carry a value, as in `type Promo = Rate(Percent) | Amount(Nat) | None`.
- A *record* groups values under names. The fields of a line `l` are `l.qty` and `l.price`.

`Int` is the type of the integers and `Nat` of those from 0. `[Line]` is a list of lines.
`[]` is the empty list, `[x, ..r]` a list that starts with `x` and goes on with `r`, and
`a ++ b` is `a` followed by `b`.

There are no decimal numbers, no dates and no text yet. Money is counted in cents, as it
should be anyway.

== Facts

A table that does not change is written as a `fact`:

#code("vat", "Kind", "vat", "Item", "tax")

A fact makes the same promises as a rule. Here, `: Nat` says that every kind of product has
one rate. Add a kind and forget its rate, and `check` refuses the program.

== Types that carry a reason <conditions>

A record can contain a condition, with a name. Every value of the type satisfies it.

#code("sale", "Percent", "Sale", "paid")

`paid` promises a `Nat`, so it promises never to be negative. This holds for one reason only:
in each `Sale`, the rebate does not exceed the price. The type carries this reason with the
value. No law has to repeat it, and nobody can build a sale that breaks it.

A condition is not a value: a sale is written `{ price: 200, rebate: 20 }`, and the program
never reads `valid`. The type of a result can also be written in the header. Its conditions
may then use the parameters:

#code("sale", "discount", "sale")

Each case must show that its result has its type. Here, a rate of at most 100 is enough. With a plain
`Nat` as the rate, or if `valid` is removed from `Sale`, `check` refuses the program and names the
condition that is missing.

#session("sale")

== Inputs and hypotheses

The program does not know the customers. It says what their data looks like:

#code("shop", "client", "one_segment")

The `given` is a hypothesis: "a customer has only one segment". No rule can guarantee it,
since the data comes from elsewhere. The program states it in the open, and proofs may use
it. When the data arrives, Herbrand checks it: see @data.

This is the difference between `given` and `law`. A `given` is required _from the world_. A
`law` is deduced _from the program_. One keyword for both would let a law that nobody can
prove quietly become an assumption.

Two hypotheses can contradict each other. Then no data would satisfy them, and every law
would hold for no good reason. Herbrand looks for this situation and reports it, but it
cannot find every such case.

== Rules

#code("shop", "discount", "total")

- `|` starts a case, followed by its name.
- A comma means "and". Several cases mean "or".
- The order of the conditions, and of the cases, does not matter.
- A case without a condition has no arrow.

The last rule calls itself: the total of a list is the amount of its first line, plus the
total of the rest.

The part after the parameters is the promise.

#grid-table(
  columns: (auto, 1fr),
  table.header([Header], [Promise]),
  [`rule total(ls: [Line]): Nat`], [Exactly one result, for every list],
  [`rule discount(c: Person): Nat?`], [At most one result: a stranger has no discount],
  [`rule amount(o: OrderId, a: Nat)`], [None. It is a relation: any number of answers],
)

Herbrand tries to prove these promises. `discount` keeps its promise only thanks to
`not client(c, Vip)`, or to the hypothesis `one_segment`. Without either, a customer who is
both `Vip` and `Standard` would get two discounts, and Herbrand would show that customer.
When Herbrand finds no proof, write one: `law discount is unique`, then a `proof` as in @proofs.

A rule is always a relation, even with a result. `discount(c) = 10` is true or false for
each `c`, and can be asked in both directions.

=== When there is no result

`discount(c) <= 10` is false for a stranger, because there is nothing to compare. So is
`discount(c) > 10`. A condition about a result says two things: that the result exists, and
that it satisfies the condition.

== Actions

A rule derives, and changes nothing. What changes the data is an `action`:

#code("shop", "cancel")

Its cases are those of a rule, but the conclusion is a list of effects: `+` adds a row to an
`input`, `-` removes one. To cancel an order is to remove its row. Actions are used in @data.

== What is refused

A language is also defined by what it refuses. When Herbrand cannot show that a rule has a
clear meaning, it does not guess: the program is an error, with a line and an advice.

=== A rule that may never end

#code("endless", "sum")
#session("endless")

This rule works for 5 and for 100. For `-1`, it calls `-2`, then `-3`, for ever. With `Nat`
in place of `Int`, the same rule is accepted, because a `Nat` cannot go below 0.

A rule that calls itself must do it on something smaller: a part of a list, a part of a
record, or a smaller `Nat`. So every accepted program ends, whatever the data. There is no
timeout to choose, and no order that blocks the queue.

=== A rule that depends on its own absence

#code("paradox", "allowed", "blocked")
#session("paradox")

An administrator is allowed if they are not blocked, and blocked if they are not allowed.
Who is right? Both answers are consistent, and logic cannot choose. This happens in
practice when two teams each write "unless the other one says so".

`not` remains available as long as there is no such loop. `not client(c, Vip)` means that
the data does not contain this line. What is not known is false.

=== A name used only once

#code("typo", "gold")
#session("typo")

A variable links two places. If it appears only once, it links nothing, and it is almost
always a typing error. When the value does not matter, write `_`.

== Laws

#code("shop", "vip_gets_ten")

A law has the same form as a case of a rule: conditions, an arrow, a conclusion. Its
variables stand for every possible value. What follows `proof` is the subject of @proofs.

A law without a proof is not an error during development. It is a warning, and the law is
never used to prove another one:

#session("unproved")

With `--strict`, meant for releases, every warning becomes an error.

== Admitted laws

Sometimes a law is needed before anyone can prove it. `admit law` says so openly:

#code("admitted")
#session("admitted")

An admitted law can be used in other proofs, but it is contagious: the report tells which
laws depend on it. Nothing checks that it is true. This one is accepted, and a question shows
that it is false for 1:

#code("admitted-false", "growing")
#session("admitted-false")

A strict check accepts no admitted law. The debt can exist, but it cannot be forgotten.
