# Language

Source files use the extension `.herbrand`.

Constructs marked *proposed* have not been confirmed by the project owner.

## Vocabulary

| Keyword | Meaning | Guarantee |
| --- | --- | --- |
| `symbol` | Opaque identifiers from outside | Checked at compile time |
| `type` | Possible values | Checked at compile time |
| `fact` | Fixed data written in the program | Checked at compile time |
| `input` | Data supplied from outside | Types checked on load |
| `given` | Hypothesis about the inputs | Checked on load |
| `rule` | What is derived | Termination, modes and cases checked |
| `law` | Theorem about the program | Proved |
| `admit law` | Theorem without a proof | **None** |

## Types

```
symbol Person                           # opaque identifier
type Kind = Food | Book | Other         # closed enumeration
type Promo = Rate(Percent) | Amount(Nat) | None     # choice, where some carry a value
type Line = { qty: Int, price: Int }    # record
type Percent = { n: Nat, valid: n <= 100 }    # record with a condition
```

A `symbol` has no listed values: two of them can only be compared, with `=` and
`!=`. A `type` always has a definition, so forgetting one is an error.

A constructor takes one value or none. Use a record to group several ones. It cannot have the
name of a record type. A value and a pattern are written in the same way:

```
rule cut(price: Nat, p: Promo): Nat?
| rate:   100 * d = price * r.n -> cut(price, Rate(r)) = d
| amount: a <= price -> cut(price, Amount(a)) = a
| none:   cut(_, None) = 0
```

Without the case `none`, a rule that promises a result is refused: `no case covers p = None`. A type can
contain itself, as in `type Chain = More(Chain) | End`, if some value can be built.

`Int`, `Nat` and lists `[T]` are built in. There is no user-defined parametric
type.

### Conditions of a record

```
type Sale = { price: Nat, rebate: Nat, valid: rebate <= price }
```

`valid` is a *proof member*: a condition follows its name, and not a type. Every `Sale`
satisfies it.

- A condition is one comparison of the fields on its left. It can use numbers, `+`, `-`, `*`,
  constructors and `[]`. It starts with a word in lowercase, a number or `(`.
- It is not a value: a record is built with its fields only, and a rule cannot read `s.valid`.
- `{ price: 1, rebate: 5 }` is an error. When the values are not known, as in
  `paid([{ price: a, rebate: b }])`, the condition is added to those of the case.
- It is checked when data is loaded.
- A law can rely on it. In a proof, `use s.valid` adds it to the facts.
- A record type that no value satisfies is an error, when the search proves it.

The type of a result can be written in the header. Its conditions can also use the parameters,
so its fields must have other names:

```
rule discount(price: Nat, rate: Percent): { amount: Nat, valid: amount <= price }?
| only: 100 * a = price * rate.n -> discount(price, rate) = { amount: a }
```

In a proof, `use discount.valid(p, r)` gives this condition for one call.

### A result keeps its type

In each case, the conditions must imply that the result has its type. Otherwise this result
would not exist, and nothing would say so: it is an error, and the message names what is
missing.

```
rule minus(a: Nat, b: Nat): Nat?
| only: a >= b -> minus(a, b) = a - b         # refused without `a >= b`
```

### `Int` and `Nat`

`Int` contains all the integers, `Nat` those from 0. Both are handled by
constraints, unlike the other types, but they are two different types.

- A `Nat` can be used where an `Int` is expected.
- An `Int` can be used where a `Nat` is expected, which adds a condition: the
  value is at least 0. Otherwise the relation does not hold, or there is no
  result. A written number is checked at once: `f(-1)` is an error.
- In the same way, a `[Nat]` can be used where an `[Int]` is expected, and an `[Int]` where a
  `[Nat]` is expected adds a condition: each element is at least 0. In an answer or in a proof,
  this condition is written `l: [Nat]`.
- `a - b` is an `Int`. A rule that returns it as a `Nat` must show that it is not negative:
  see [A result keeps its type](#a-result-keeps-its-type).

A variable is a `Nat` when every relation, list or record that uses it expects a
`Nat` there. If one of them expects an `Int`, it is an `Int`. A variable used only
in arithmetic is an `Int`.

A `Nat` lets a rule count down, because it cannot go below 0:

```
rule sum(n: Nat): Nat
| zero: sum(0) = 0
| next: sum(n) = n + sum(n - 1)
```

For `n = 0`, the case `next` does not apply: `0 - 1` is not a `Nat`.

## Comments

```
# Until the end of the line.
symbol Person   # also after some code

###
On several lines. A `#` alone has no effect here.
###
```

- The next `###` closes the comment: a comment cannot contain another one.
- After a `#`, the rest of the line is ignored, even a `###`. Between double quotes, `#` is an
  ordinary character.
- A comment without its closing `###`, and four `#` or more in a row, are errors.

## Facts and inputs

```
fact vat(k: Kind): Int
| vat(Food)  = 5
| vat(Book)  = 5
| vat(Other) = 20

input order(id: OrderId, by: Person, lines: [Line])
```

`fact` cases have no name: each one identifies itself.

## Rules

```
rule shipping(t: Int): Int
| free: t >= 50 -> shipping(t) = 0
| paid: t < 50  -> shipping(t) = 5

rule total(ls: [Line]): Int
| empty: total([]) = 0
| next:  total([l, ..rest]) = l.qty * l.price + total(rest)

rule buys_from(c: Person, o: OrderId)
| direct: order(o, c, _) -> buys_from(c, o)
```

- `premises -> conclusion`. A comma means "and"; each `|` adds a case.
- A case with no premise has no arrow.
- Each case is named. The name appears in explanations and proofs.
- A variable used only once is an error, unless it is written `_`.
- `_` is refused under `not` and in the conclusion of a law, where it would be
  ambiguous (*proposed*).

The result type states a promise, and the compiler derives the obligations:

| Header | Promise |
| --- | --- |
| `rule f(x: A): B` | Exactly one result for every `x` |
| `rule f(x: A): B?` | At most one result |
| `rule r(x: A, y: B)` | Plain relation, any number of answers |

The search proves the promise. When it does not find a proof, write one with tactics, as
`law f is defined` or `law f is unique`: see [proofs.md](proofs.md#promises).

The functional notation is still a relation: `f(x) = y` can be queried for `x`.

## Actions

```
action promote(c: Person)
| enough: client(c, Standard), points(c, n), n >= 100
       -> - client(c, Standard), + client(c, Vip)
```

A rule with effects: `+ row` adds a row to an `input`, `- row` removes one. An action runs in a
`change`, which is written in another file and applied with `herbrand apply`. Both are described
in [actions.md](actions.md).

## Hypotheses and laws

```
given one_segment(c, s1, s2):
  client(c, s1), client(c, s2) -> s1 = s2

law total_concat(a, b):
  total(a ++ b) = total(a) + total(b)
proof
  induction a
  | []:
    compute
    exact
  | [x, ..r]:
    use total_concat(r, b)
    compute
    arith

admit law discount_bounded(c, d):
  discount(c) = d -> d <= 10
```

All variables of a law are universally quantified. The proof is
written with tactics, described in [proofs.md](proofs.md); `proof auto` asks for a
search.

In a law, a call means that its result exists: `discount(c) <= 10` fails for a client
without a discount.

`given` and `law` are not interchangeable. A `given` cannot be proved, because
nothing in the program controls the outside world; it is required of the data. A
`law` must follow from the rules and the hypotheses. A law that is not
proved, or that has no proof, is a warning, or an error with `--strict`; it is never a
silent assumption.

### Admitted laws (proposed)

1. Usable as a lemma, like `Admitted` in Rocq.
2. Contagious: every law that depends on it is reported as such.
3. Refused with `--strict`, intended for releases.

## Queries

```
total([{ qty: q?, price: 10 }]) = 50      # q? = 5
```

The command is `herbrand query FILE QUERY`. A query
is a list of conditions separated by commas.

Queries run in any direction. Only the declared direction is guaranteed to
terminate and to give plain values; a reversed query may return a constraint
such as "t is at most 49". It may also run
forever after its last answer, when it looks for a list or a tree of unknown size.

A variable ends with `?`, in a query and in its answers. Another name in lowercase is the value
of a `symbol`: `client(c42, s?)`. Double quotes are for the symbols that do not read as a
name, such as `"Jean Dupont"`, `"2024-001"`, `"Vip"` or a keyword. An answer can be used in the
next query.

In a program, every name in lowercase is a variable, so there is no mark. A program cannot name
a symbol, because these values come from the data.

A query that depends on an `input` needs data. Without it, this is an error, because `no`
would be misleading. Each answer is printed once.

An answer with constraints is printed only if some numbers satisfy it. When neither an
example nor a contradiction is found, it ends with `(no example found)`. A query stops after
10 answers, or after 1000 sets of constraints that nothing satisfies.

## Grammar sketch (proposed)

```
program  = { decl } ;
decl     = "symbol" Upper
         | "type" Upper "=" ( variants | record )
         | "fact"  header { "|" conclusion }
         | "input" lower "(" params ")"
         | "rule"  header { "|" lower ":" clause }
         | "action" lower "(" params ")" { "|" lower ":" [ literals "->" ] effects }
         | "given" lower "(" vars ")" ":" clause
         | "law" lower "(" vars ")" ":" clause [ "proof" script ]
         | [ "admit" ] "law" lower "is" ( "defined" | "unique" ) [ "proof" script ]
         | "admit" "law" lower "(" vars ")" ":" clause ;
effects  = effect { "," effect } ;   effect = ( "+" | "-" ) atom ;
header   = lower "(" params ")" [ ":" ( type | record ) [ "?" ] ] ;
params   = param { "," param } ;     param = lower ":" type ;
type     = Upper | "[" type "]" ;
variants = variant { "|" variant } ;  variant = Upper [ "(" type ")" ] ;
record   = "{" member { "," member } "}" ;
member   = param | lower ":" expr cmp expr ;
clause   = [ literals "->" ] conclusion ;
literals = literal { "," literal } ;
literal  = [ "not" ] atom | expr cmp expr ;
cmp      = "=" | "!=" | "<" | "<=" | ">" | ">=" ;
script   = tactic { tactic } { "|" branch ":" script } ;
branch   = lower [ "with" lower "=" lower { "," lower "=" lower } ] | expr ;
tactic   = "induction" expr | "cases" expr | "split" literal | "have" literal
         | "use" lower [ "." lower ] "(" exprs ")" | "use" lower "." lower | "compute" | "auto" | "?" ;
```

A file of changes is `{ "change" text { effect | atom } }`, with one effect or action on each
line. Its values are written as in a query.

A query is `literals`, where a variable is `lower "?"` and a symbol is `lower` or a text between
double quotes.

`admit law` takes no `proof`. In a script, columns matter: see [proofs.md](proofs.md).
Expressions cover variables, integers such as `5` or
`-5`, constructors such as `None` and `Rate(r)`, records, field access, lists, `+`, `-`, `*`, `++` and calls to functional rules.
