#import "../theme.typ": *

= A guided tour <tour>

== The policy, as a program

Here is the policy of the first chapter.

#code("first", "shipping", "to_pay")

Read the first rule aloud: "the shipping of `t` is a `Nat`. There are two cases. The case
`free`: if `t >= 50`, then `shipping(t) = 0`. The case `paid`: if `t < 50`, then
`shipping(t) = 5`."

Three things are worth a remark.

- `Nat` is the type of the integers from 0. An order cannot have a negative amount.
- The arrow `->` reads "then". Conditions are on its left, and the conclusion on its right.
- Each case has a name. It appears in messages and in proofs.

The type after the colon is a promise. `shipping(t: Nat): Nat` says that every order has a
shipping cost, and only one. If the shop writes `t > 50` by mistake, an order of exactly 50
is forgotten:

#session("gap")

The last lines show where the proof stops: when `t <= 50` and `t >= 50`, so for 50.

If it writes `t <= 50`, an order of 50 has two shipping costs:

#session("overlap")

Nobody wrote a test, and nobody asked. The promise was in the type.

== The sentence, as a law

Now the sentence "a larger order never costs less". In Herbrand, it is a `law`:

#code("first", "fair")

"For all `a` and `b`, if `a <= b`, then `to_pay(a) <= to_pay(b)`." A law speaks about every
value of its variables. After the law comes its proof. The question mark means "not written
yet".

#session("first-check")

Herbrand shows what is known, and what is left to prove. It does not say whether the law is
true. Before working on a proof, ask for the opposite: a smaller order that costs more.

#session("counterexample")

The law is false. An order between 46 and 49 costs more than an order between 50 and 53. The
customer with the pencil is among them.

== A decision

The computer cannot say what the shop wants. There are at least three answers:

+ the surprise is intended, and the law should be deleted;
+ shipping should never be free;
+ the rule should change near the threshold.

Take the third. Just under 50, the customer pays what is missing to reach 50, and nothing
more:

#code("shop", "shipping")

An order of 47 now pays 3 for shipping, so 50 in total. @curves shows the difference.

#let panel(title, points, note) = {
  let (w, h) = (6.3cm, 4.4cm)
  let x(t) = (t - 40) / 16 * w
  let y(p) = h - (p - 44) / 14 * h
  align(left, {
    text(9pt, weight: "semibold", title)
    v(1mm)
    box(width: w + 0.8cm, height: h + 0.9cm, inset: (left: 0.7cm), {
      for p in (45, 50, 55) {
        place(line(start: (0cm, y(p)), end: (w, y(p)), stroke: 0.4pt + luma(215)))
        place(dx: -0.65cm, dy: y(p) - 4pt, box(width: 0.5cm, align(right, text(8pt, fill: luma(90), str(p)))))
      }
      for t in (40, 45, 50, 55) {
        place(dx: x(t) - 0.4cm, dy: h + 1.5mm, box(width: 0.8cm, align(center, text(8pt, fill: luma(90), str(t)))))
      }
      place(line(start: (0cm, h), end: (w, h), stroke: 0.6pt + luma(140)))
      for t in range(40, 57) {
        place(dx: x(t) - 2pt, dy: y(points(t)) - 2pt, circle(radius: 2pt, fill: bottle))
      }
      note(x, y)
    })
  })
}
#let label(x, y, dx, dy, body) = place(dx: x + dx, dy: y + dy, text(8pt, fill: ink, body))

#figure(
  grid(
    columns: 2,
    column-gutter: 0.6cm,
    panel(
      [Before: free from 50],
      t => if t >= 50 { t } else { t + 5 },
      (x, y) => {
        label(x(49), y(54), -36pt, -11pt)[49 pays 54]
        label(x(50), y(50), 6pt, 3pt)[50 pays 50]
      },
    ),
    panel(
      [After: never more than what is missing],
      t => if t >= 50 { t } else if t >= 45 { 50 } else { t + 5 },
      (x, y) => label(x(45), y(50), -8pt, -13pt)[45 to 50 pay 50],
    ),
  ),
  caption: [What the customer pays (vertical), for each order from 40 to 56 (horizontal).],
) <curves>

== The proof

The law is now true, but Herbrand does not take our word for it. It wants a reason:

#code("shop", "fair")

The proof says how to look at the question. `compute` replaces `to_pay` by its definition:
the amount, plus the shipping. Then `cases shipping(a)` looks at the three ways in which `a`
can get its shipping cost.

- If `a` has free shipping, it is at least 50, and `b` is even larger. Only numbers remain:
  `arith` is enough.
- In the two other cases, one must also look at the shipping of `b`.

Each branch ends with a word that says why it is finished: `exact` when the goal is already
among the facts, `arith` when it follows from the numbers.

#session("shop-check")

"Proved" is a strong word. It does not mean that many orders were tried. It means that the
law holds for all of them, including those nobody has thought of. If somebody changes the
policy next year and breaks this property, `check` will say so.

The other laws of this file come back in the next chapters.

== Asking questions

The same rules answer questions, from the order to the price, or from the shipping cost to
the order:

#session("first-query")

Nobody wrote a function that goes from a shipping cost to an order.

== What happened

#grid-table(
  columns: (auto, 1fr),
  table.header([Step], [Who does it]),
  [Write the rules and the laws], [A person who knows the business, or an agent they supervise],
  [Find a counterexample], [A person or an agent, with a question to Herbrand],
  [Decide what the rule should be], [A person],
  [Write the proof], [A person or an agent],
  [Check the proof], [Herbrand, in a small kernel],
)

The third line is the most important one. Herbrand does not make decisions. It shows that
there is one to make.
