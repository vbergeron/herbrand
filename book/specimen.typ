// Shows the logo, the colours and the page. The text of the book comes next.
#import "theme.typ": *

#show: book.with(
  title: "Herbrand",
  subtitle: [Business rules you can run, query and prove],
  version: "Specimen",
)

= Colours

== A program

```herbrand
-- Prices, from the first example.
symbol Person
type Segment = Vip | Standard
type Line = { qty: Int, price: Int }

input client(id: Person, segment: Segment)

given one_segment(c, s1, s2):
  client(c, s1), client(c, s2) -> s1 = s2

rule discount(c: Person): Int?
| vip: client(c, Vip) -> discount(c) = 10
| std: client(c, Standard), not client(c, Vip)
       -> discount(c) = 0

rule total(ls: [Line]): Int
| empty: total([]) = 0
| next:  total([l, ..rest]) = l.qty * l.price + total(rest)
```

== A proof

Tactics have their own colour, and only inside a proof. A `?` stands out: it is what is
left to prove. Code such as ```herbrand even(n - 2)``` is coloured inside a sentence too.

```herbrand
rule even(n: Nat)
| zero: even(0)
| next: n >= 2, even(n - 2) -> even(n)

law alternate(n): even(n) -> not even(n + 1)
proof
  induction even(n)
  | zero:
    split even(1)
    | yes:
      cases even(1)
      arith
    | no: exact
  | next with n = m: ?

admit law small(t): shipping(t) <= 5
law sure(t): shipping(t) <= 5 proof auto
```

== What the computer answers

```
$ herbrand query examples/pricing.herbrand 'total([{ qty: q?, price: 10 }]) = 50'
q = 5
```

= Logo

The bar #box(baseline: 15%, text(fill: bottle, raw("|"))) starts each case of a rule. The sign
#box(baseline: 15%, text(fill: bottle, sym.tack.r)) means "can be proved". The bar, then
the sign turned around, form an H: the rules, and what is proved about them.

#v(6mm)
#grid(
  columns: (1fr, 1fr, 1fr, 1fr),
  rows: 3.6cm,
  align: center + horizon,
  gutter: 4mm,
  grid.cell(fill: mist, logo(width: 2.3cm)),
  grid.cell(fill: bottle, logo(width: 2.3cm, dark: true)),
  grid.cell(fill: mist, image("logo/herbrand-icon.svg", width: 2.1cm)),
  grid.cell(fill: mist, image("logo/herbrand-mono.svg", width: 2.3cm)),
)
#v(4mm)
#grid(
  columns: (1fr, 1fr),
  rows: 2.6cm,
  align: center + horizon,
  gutter: 4mm,
  grid.cell(fill: mist, wordmark()),
  grid.cell(fill: bottle, wordmark(dark: true)),
)
#v(4mm)
Small sizes: #h(3mm) #box(baseline: 30%, logo(width: 24pt)) #h(3mm) #box(baseline: 20%, logo(width: 16pt)) #h(3mm) #box(logo(width: 10pt))
