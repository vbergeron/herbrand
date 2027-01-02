#import "../theme.typ": *

= Writing proofs <proofs>

== A proof is an argument

A proof is a sequence of steps that leaves no case aside. In Herbrand, each step is a
_tactic_: a word that says how to look at the question.

At any moment, there is a list of _facts_, which are known, and a _goal_, which is wanted. A
tactic changes them, or splits the work into several branches. Each branch
ends with a tactic that closes it, and says why nothing is left to prove. The proof is finished
when all the branches are closed.

#grid-table(
  columns: (auto, 1fr),
  table.header([Tactic], [What it says]),
  [`compute`], ["Replace the calls that only one case can answer."],
  [`split t >= 50`], ["Either this is true, or it is not."],
  [`cases shipping(t)`], ["Which case gave this result?" or "What does this value look like?"],
  [`use fair(a, b)`], ["Apply this law, this hypothesis or this case of a rule, to these values."],
  [`induction ls`], ["Assume that the law holds for what is smaller."],
  [`have x <= y`], ["This follows from the facts, by arithmetic."],
  [`exact`], ["This is the goal: it is among the facts."],
  [`absurd`], ["Two facts contradict each other, so this cannot happen."],
  [`arith`], ["The numbers are enough."],
  [`auto`], ["Search alone."],
  [`?`], ["I am not finished: show me what is left."],
)

== Looking at the cases

The simplest proof looks at each case of a rule.

#code("shop", "shipping_bounded")

`shipping(t)` was given by `free`, `close` or `full`. The result is 0, `50 - t` or 5.
0 and 5 are at most 5. In the second case, one of the facts is `t >= 45`, which is another way to
write `50 - t <= 5`. So the three branches end with `exact`.

Every branch is written, under the name of its case, even when it is easy. This is deliberate.
Suppose that a fourth case is added to the rule: the message names the branch to write, and shows
what is known there.

== Using a rule or a law

#code("shop", "vip_gets_ten")

This law is exactly what the case `vip` of `discount` says. After one step, the goal is among the
facts.

Laws are built on other laws. Here, the search does not find why a length is never -1:

#code("missing", "len", "never_minus_one")
#session("missing")

It lacks an idea: a length is never negative. Stated as a law of its own, this idea makes the
rest easy.

#code("lemma", "positive", "never_minus_one")
#session("lemma")

Finding the right intermediate law is most of the work, and most of the pleasure.

== Induction

Consider this sentence: the total of two baskets put together is the sum of their totals.

#code("shop", "total_concat")

Baskets can have any length, so looking at each length is not possible. _Induction_ solves
this with a simple idea. Prove the law for the empty list. Then prove it for a list that
starts with `x` and goes on with `r`, _assuming that it already holds for_ `r`. Since every
list is built from the empty one, by adding elements, the law then holds for all.

- `| []:` the first basket is empty. `compute` opens the totals, and the goal is there.
- `| [x, ..r]:` the line `use total_concat(r, b)` applies the law to the shorter list `r`. Then
  `compute` opens the totals, and `arith` does the rest.

A law used in its own proof looks like cheating. It is not, because `r` is strictly shorter.
The kernel checks this at each use, and it is one of its most important tasks.

On integers, the hypothesis is about all the smaller ones, from 0:

#code("even", "gauss")

The sum of the numbers from 1 to `n` is `n * (n + 1) / 2`. Here, the law avoids the division,
since Herbrand has none.

== Induction on a fact

What about the next law? If `n` is even, then `n + 1` is not.

#code("even", "even", "alternate")

It would be painful to go from `n - 1` to `n`, since `even` moves two by two. But the fact
`even(n)` has a history: it was given by `zero`, or by `next` from `even(n - 2)`. One can
follow this history instead of the number. This is `induction even(n)`, and its branches are
the cases of the rule.

This is natural for business rules, where a fact often exists because of a chain of other
facts: an authorisation, a refund, a contract.

== Working with Herbrand

Nobody writes such a proof in one go. The command `prove` shows where it stands. Start with
question marks:

#code("attempt1", "alternate")
#session("attempt1")

For each `?`, one sees what is known and what is wanted. In the second branch, `even(n - 2)`
is marked as _smaller_: the law may be used on it. A natural mistake is to use it on `n`
itself:

#session("attempt2")

The message says what is wrong, and what would be accepted. A few more lines finish the branch:
either `n + 1` is not even, which is the goal, or it is, and then `n - 1` was even too, which
contradicts what the law says of `n - 2`.

== Why an agent

Many provers try to find proofs alone, with ever more complex strategies. When they succeed,
it is magic. When they fail, there is nothing to hold on to, and a small change in a rule may
turn one into the other.

Herbrand makes another choice: the proof is written, by a person or by an agent, an AI that
edits files and runs commands. The work suits an agent well.

- *It needs ideas, not certainty.* Choosing an induction or stating a missing law takes
  intuition. A wrong idea costs a few seconds.
- *The answer is always precise.* After each attempt, the agent reads what is known, what is
  wanted, and what is missing. With `--json`, it reads it as data.
- *It cannot cheat.* The kernel checks each step. An agent that is confident and wrong gets
  an error, like anybody else.

There is one thing to watch: an agent could make its work easier by changing the law, or by
adding a hypothesis. No tool can see that, because a weaker law can be a perfectly good one.
So the split of roles is clear. *People read the laws and the hypotheses. The kernel reads the
proofs.*

The proofs of this book were written by an agent, with the commands shown here. They are small.
How far this goes on hundreds of real rules is not known yet, and is the next experiment.

== The search

`proof auto` asks for a search. It is useful for easy laws, and it can end a branch. It never
runs unless it is written: whoever reads the file knows how each law is proved.

It also has clear limits. It invents no intermediate law, as seen above. And it does not find
the next proof, which takes a few lines:

#code("even", "difference")

"If `a` and `a + b` are even, then `b` is even." Follow the history of `even(a)`. At each step,
remove 2 from `a` and from `a + b`, and `b` does not move.

#session("even-check")
