#import "../theme.typ": *

= Data and time <data>

== Opening the shop

So far, the shop has rules and no customers. Data lives in a folder, next to the rules:

#changes("january")
#session("data-1-new")

A *change* is a named group of effects. `+` adds a row to an `input`, and `-` removes one.
Its name says why the data changed, for the person who will read it in a year.

The option `--time` is only there to give this book fixed dates. Without it, a change happens
now.

The questions of @queries now find customers and orders:

#session("data-2-ask")

Ada pays 120. Alan bought for 47, and pays the 3 that are missing to reach 50.

== What a change refuses

A change says exactly what it does, so an effect that would do nothing is an error:

#session("data-3-wrong")

Adding a row that is already there is refused as well. A wrong type is too, and so is a name
that the program does not declare. In all these cases, nothing in the file is applied: there
is no data half changed.

== Actions

Ada has a large order, and the shop wants to thank her. Somebody could remove a row and add
another, by hand. But the policy has a condition, and a policy belongs in the program:

#code("shop", "promote")

An *action* is a rule whose conclusion is a list of effects. Read it aloud: "to promote `c`, if
`c` is `Standard` and has an order of at least 100, remove this row and add that one." Its
conditions can use everything that the program knows, such as the rule `amount`.

#changes("february")
#session("data-4-promote")

Alan asks for the same:

#session("data-5-early")

When several cases of an action apply, or when one applies to several rows, all the effects
count.

#key[Everything in a change reads the data as it was before.]

So the order of the lines in a change does not matter, like the order of conditions in a
rule. To use the result of a change, write another one below it.

== When the data breaks a hypothesis <conflict>

The program says, with `one_segment`, that a customer has only one segment. Somebody forgets to
remove the old row:

#changes("mistake")
#session("data-6-conflict")

Each `given` is checked at the end of each change. Here one is broken, and Herbrand gives the
values that break it. The change is recorded all the same, and the data is _in conflict_.

Why keep wrong data? Because it is often a fact about the world: two offices sent two
different segments, and a person has to find out which one is right. Losing the change would not
help them. But Herbrand does not reason on it. The laws were proved _for data that respects the
hypotheses_, so a question gets no answer until the conflict is solved. An action does not run
either.

#changes("correction")
#session("data-7-solved")

Nobody has to remember that there was a conflict: the next change is checked, and the data
is valid again.

== Asking the past

Nothing is overwritten. Each change makes a new version, and the previous ones remain:

#session("data-8-past")

"Why did Ada pay this price in January?" is a question that support teams hear often. It is
answered with the data of January, and not with what somebody remembers.

== Trying another policy

The rules have versions too. Should a `Vip` get 15 instead of 10? To find out without touching
anything, open a *branch*, as with Git. Here, `trial.herbrand` is the shop with this new
discount:

#session("data-9a-trial")

The branch has its own rules, and starts with the same data. The two policies can be compared on
the real customers:

#session("data-9b-compare")

The program of the shop contains the law `vip_gets_ten`. It would be false in the trial, so
`trial.herbrand` has another law instead. If it had been forgotten, the new rules would be
recorded in conflict, and the message would name the law.

The shop is convinced, and brings the trial back:

#session("data-9c-merge")

Rules and data have separate times. This makes it possible to ask what the old policy says
about the data of today:

#session("data-9d-after")

The opposite, `--data-at`, tells what the new policy would have given in the past.

== The history

#session("data-9e-log")

The history of the data is written as a file of changes, with the rest in comments. The action
was replaced by its effects. Given to `herbrand apply` in a new folder, this text gives the same
data again. A history is not a secret format: it can be read, kept and compared.

== What happens inside

#let box-of(body, fill: mist, ink: ink) = box(
  width: 100%,
  fill: fill,
  inset: (x: 6pt, y: 7pt),
  radius: 3pt,
  align(center, text(8.5pt, fill: ink, body)),
)
#let to = align(center + horizon, text(fill: luma(120))[→])
#figure(
  grid(
    columns: (1fr, 0.6cm, 1.25fr, 0.6cm, 1.1fr, 0.6cm, 1fr),
    align: center + horizon,
    row-gutter: 4mm,
    box-of[A program], to, box-of(fill: bottle, ink: white)[Types, ends, promises,\ proofs of laws], to, box-of[Versions\ of the rules], grid.cell(rowspan: 2, to), grid.cell(rowspan: 2, box-of[SWI-Prolog\ answers\ a question]),
    box-of[A change], to, box-of(fill: bottle, ink: white)[Types, effects,\ each `given`], to, box-of[Versions\ of the data],
  ),
  kind: image,
  caption: [The way of a program, and that of a change. The checks are in green. A question chooses a
    version of each.],
) <flow>

Two versions that share most of their rows share them on the disk too, so an old version costs
little. A change is checked only where it can break something: for one more customer, Herbrand
looks at the rows about this customer. And a question prepares for Prolog only the tables that it
needs, once for all the versions that contain them.

With 200,000 customers and as many rows of points, on an ordinary machine, promoting one
customer takes about two seconds, most of it to read and check the data. This is enough for
many uses, but not for a service that must answer in a few milliseconds.

== What is not proved yet

`promote` removes one segment and adds another, so it can never break `one_segment`. Today,
Herbrand checks this after each change. It should be _proved_, once, for all possible data. No
change made with this action would then need the check, and a wrong action would be refused
before it meets a customer. This is one of the next steps.
