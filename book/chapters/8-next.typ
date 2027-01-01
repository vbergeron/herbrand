#import "../theme.typ": *

= Limits and next steps <next>

== What is missing today

- *Real rules.* The examples are small. Porting five to ten rules from an existing rule base,
  and proving one theorem that matters there, is the real test of the language.
- *Proofs about actions.* Each `given` is checked after a change. Nothing proves yet that an
  action can never break one.
- *Other sources.* Data is written as changes. A program must translate what comes from a
  database or another format.
- *Speed.* Each command starts from the files. A service with many questions needs a Herbrand
  that stays open.
- *Links stored as data.* A rule cannot follow links such as "reports to" or "belongs to"
  through the data, because they may form a loop. A tree written as a value works.
- *Values.* No decimal numbers, dates or text.
- *Promises.* `: Nat` and `: Nat?` are proved by the search. When it fails, there is no way to
  write the proof by hand. This is the next step.

== Types that carry a reason

The next large step is the type system. Today, a type says what a value looks like. Tomorrow,
it will also say what is known about it.

#planned[
```herbrand
type Percent = n: Nat where n <= 100
type Sale    = { price: Nat, rebate: Nat } where rebate <= price

rule paid(ss: [Sale]): Nat
| none: paid([]) = 0
| some: paid([s, ..r]) = s.price - s.rebate + paid(r)
```
]

`paid` promises a `Nat`, so it promises never to be negative. This holds for one reason only:
in each `Sale`, the rebate does not exceed the price. The type carries this reason with the
value. No law has to repeat it, and nobody can build a sale that breaks it.

The design is written, and its core is already checked in Rocq. `Nat`, which means "an `Int`
that is at least 0", is its first example, built by hand.

Three other changes follow from it:

- choices that carry a value, such as `Rate(Percent) | Amount(Nat) | None`;
- one `len` for all the lists, instead of one for each type;
- rules that promise several directions, each one checked, for the questions of @queries.

== In the longer term

- *Explanations.* Why does this customer get this price? A derivation already contains the
  answer: the cases that were used, by name.
- *Two versions of a policy.* On a branch, a new policy can be tried on the customers of today.
  But for which orders, among all those that are possible, does it give another price than the old
  one? This is a question about two rules, and Herbrand is made for such questions.

These are directions, not promises.

== Neighbours

Herbrand borrows from several traditions, and none of its parts is new. What is specific is
their combination, for business rules.

#grid-table(
  columns: (auto, 1fr, 1fr),
  table.header([Tool], [What Herbrand shares], [What differs]),
  [Prolog], [Rules as logic, questions in several directions], [Fewer programs accepted, no order between conditions, proofs],
  [Datalog], [Programs that end, a single meaning], [Lists, records and integers in recursions; proofs],
  [Answer set programming], [Logical rules with `not`], [One meaning, never several],
  [Rocq, Lean], [Written proofs, a small kernel], [Far less general, and rules that run and answer questions as they are],
  [Datomic, Git], [Every version stays, branches, questions about the past], [Rules have versions too, and hypotheses are checked],
  [LPTP, Twelf, Abella], [Proofs about logic programs, by following how a fact was derived], [Meant for people who write rules],
  [Rule engines], [The subject], [No order of priority between rules, no hidden state],
)

If you prove mathematics, use Rocq or Lean. If you explore combinations, use answer set
programming. Herbrand is for the person who must be able to say what a set of rules does, and
to be sure of it.

== Try it

```
$ git clone https://github.com/vbergeron/herbrand
$ cd herbrand
$ cargo run -- check book/examples/shop.herbrand
$ cargo run -- query book/examples/shop.herbrand 'shipping(t?) = 3'
```

`check` needs only Rust, and `query` also needs SWI-Prolog. Then take one rule of your own
work, one that has caused trouble. Write it. Write one sentence that everybody believes about
it. And see.
