#import "../theme.typ": *

= Why believe it <trust>

"Proved" is a claim made by a program. Programs have bugs. This chapter says what this claim
rests on, and what it does not cover.

== A small kernel

The part of Herbrand that finds proofs is large, and nobody should have to trust it. It
translates tactics, searches, and tries arithmetic tricks. The part that _checks_ is the
kernel: about 800 lines of Rust, on its own.

#let step(body, fill: mist, ink: ink) = box(
  fill: fill,
  inset: (x: 7pt, y: 7pt),
  radius: 3pt,
  align(center, text(8.5pt, fill: ink, body)),
)
#let arrow = align(center + horizon, text(fill: luma(120))[→])
#figure(
  grid(
    columns: (auto, 0.7cm, auto, 0.7cm, auto, 0.7cm, auto),
    align: center + horizon,
    row-gutter: 5mm,
    step[Tactics\ and search], arrow, step[A list of\ small steps], arrow, step(fill: bottle, ink: white)[Kernel\ checks each step], arrow, step[Theorem],
    step[Rules], arrow, step(fill: bottle, ink: white)[Static checks:\ types, ends, `not`], arrow, step(fill: bottle, ink: white)[Prolog\ emitter], arrow, step(fill: bottle, ink: white)[SWI-Prolog],
  ),
  kind: image,
  caption: [What must be trusted is in green. Above, how a law is proved. Below, how a rule is run.],
) <pipeline>

A proof is a list of small steps, such as "this fact came from one of these cases" or "these
two facts contradict each other". The kernel knows a dozen kinds of steps. It receives the
list, checks every step again, and never calls the search. In the source code, only the
kernel is able to build a value of type `Theorem`.

So a bug in the search can make it miss a proof. It cannot make a false law pass. The same
goes for a mistake by an agent.

Arithmetic works in the same way. To show that `t >= 50` and `t < 50` cannot both hold, the
solver does not say "trust me". It gives a _certificate_: numbers by which to multiply the
two lines, so that adding them gives `0 >= 1`. Checking takes one addition.

== The kernel, checked too

Is the list of steps itself correct? Could a clever combination of valid steps prove
something false?

This question has a mathematical answer. The rules of the kernel were written a second time
in Rocq, a proof assistant used for decades to check mathematics and critical software. There,
the following is proved:

- a program accepted by the check on `not` has exactly one meaning;
- each kind of step is correct with respect to this meaning;
- so every accepted law is true;
- and in particular `0 = 1` is never accepted, whatever the proof, provided that some data
  satisfies the hypotheses;
- a finished script of tactics proves a true law, even if the arithmetic solver is wrong.

One classical principle is assumed: a statement is either true or false.

This says that the _rules_ are right. It does not say that the Rust code follows them. The two
versions are compared by hand, and a change must be made in both.

== Attacking it

A checker that accepts everything would pass all the tests about true laws. So Herbrand is
tested mostly from the other side.

- *False laws.* Every false or refused example met during development is kept, and must stay
  refused.
- *Forged proofs.* Wrong proofs are written by hand and given directly to the kernel, which
  must refuse them. A forged proof can be refused for the wrong reason, and then it tests
  nothing. So, for the most delicate rules, the guard was removed once, to see the proof pass.
- *Random laws.* Thousands of laws are generated, with random proofs. When one is accepted, a
  search tries to find a counterexample. None has been found.
- *Random changes.* Herbrand checks only what a change touches. The result is compared with a
  check of all the data.
- *Random programs.* The answers of SWI-Prolog are compared with those of a small, slow and
  simple evaluator.

These tests are evidence, not proof.

== The data

A law with a hypothesis only speaks about data that satisfies it. So the link between a proof and
the real world is the check of each `given`, described in @conflict. This check is done in Rust by
code that must be trusted, and which is not in the kernel. When it finds a problem, no question
is answered.

Each version is named by a digest of its content, as in Git. A file that was damaged, or changed
by hand, is noticed when it is read.

== What "proved" does not say

#grid-table(
  columns: (1fr, 1.5fr),
  table.header([It does not say that...], [Because...]),
  [the law is the one you wanted], [Only a person can compare a sentence with an intention. Read the laws.],
  [the data is right], [Each `given` is checked on the data. A wrong price that respects them all is still wrong.],
  [the hypotheses make sense], [If no data satisfies them, everything is proved. Herbrand looks for this, without a guarantee.],
  [the Prolog program is right], [The proof is about the Herbrand rules. The emitter, SWI-Prolog and its constraint library are trusted.],
  [the program is fast], [It ends. Nothing is said about when.],
)

The checks made before any proof are trusted too: the parser, the types, the end of
recursions and the use of `not`. If they let a bad program through, a proof about it would
mean little.

And if a law is _not_ proved, it is not false either. Herbrand says `FALSE` only when it holds
a counterexample. Otherwise it says `UNPROVED`, which means "I do not know".

#key[A proof moves the question from "are all these rules right?" to "are these few sentences
the ones we want?". The second one can be answered in a meeting.]
