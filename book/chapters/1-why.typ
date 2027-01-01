#import "../theme.typ": *

= Why Herbrand <why>

== A small surprise

A shop charges 5 for shipping. From 50, shipping is free. This is the whole policy, and
every online shop has one like it.

A customer has 49 in the basket, and pays 54. They add a pencil that costs 1. The basket is
now worth 50, shipping is free, and they pay 50.

They bought more, and paid less.

Maybe the shop is happy with this: it pushes people to add a pencil. Maybe it is an
accident, and one day a customer will ask why their neighbour paid less for more. What
matters is that somebody should _decide_. Here, nobody did. The two rules are correct, each
one was reviewed, and the surprise comes from putting them together.

This one is easy to spot. Real companies have hundreds of rules on prices, rights,
deadlines and refunds. They are written over many years, by people who never met.

== What a test does not say

A developer would write tests: an order of 20 pays 25, an order of 49 pays 54, an order of
50 pays 50. All of them pass. They compare each amount with the policy, and the policy is
respected.

The surprise is not about one order. It is about every pair of orders:

#key[A larger order never costs less.]

No list of examples can establish this sentence, because there are infinitely many
orders. One example can refute it, but only an argument can prove it.

Herbrand is a language in which this sentence is written next to the rules. The computer
then answers in one of three ways: _it is false, and here are two orders that show it_;
_it is proved_; or _this part of the proof is missing_.

== Three uses of one definition

A business rule is usually written several times. It exists as code that computes, as a
query for the support team ("which customers get this discount?"), as a paragraph in a
document, and as tests. The four drift apart.

A Herbrand program is written once, and used in three ways.

- *Run.* Rules compile to ordinary Prolog, executed by SWI-Prolog.
- *Query.* A rule links values without saying which one is the question. The rule that
  gives the shipping cost of an order also tells which orders have a given shipping cost.
- *Prove.* A `law` is a sentence about the rules that must hold for every possible input. A
  small program, the kernel, checks its proof.

== Where the idea comes from

Rules as logic is an old idea. Prolog has done it since 1972, and does it well: a program
is a set of logical sentences, and running it is a search for a proof. This is why one
definition can answer several questions.

Herbrand started from a real rule engine written in Prolog, and from an attempt to prove
things about it. The attempt was costly, for a precise reason. In Prolog, the order of
the lines matters, a search can fail or never end, and "not" means "I looked, and found
nothing". A proof must follow all of this, and most of the effort goes into Prolog itself
instead of the business.

Herbrand takes the problem from the other side. It restricts the language first: programs
always end, each rule has one meaning, and the order of the conditions does not count. What
is lost is freedom that business rules rarely need. What is gained is that a rule means
exactly what it says, and that proofs become short.

#key[Between accepting more programs and keeping a clear meaning, Herbrand keeps the clear
meaning.]

== How to read this book

You do not need to know logic, nor Prolog. You should have written some business rules, in
any language.

@tour follows one small shop from the surprise above to its proof. @language describes the
language, and what it refuses. @queries and @proofs are about the two unusual uses, asking
and proving. Between them, @data brings in real customers, and the passing of time. @trust says what a proof is worth, and what is _not_ guaranteed. @next presents
the limits of today and the plan.

The examples are real. Each program is a file, and each command printed with its result is
run again by the tests of the project: if Herbrand starts to answer something else, a test
fails. The one program that does not work yet is labelled as such.

Herbrand is young. The examples of this book work from end to end, but the language has not
met a large set of real rules yet, and its syntax may still change.

== The name

Jacques Herbrand was a French logician. In his thesis, in 1930, he showed how a question
about infinitely many objects can be brought down to finitely many concrete cases built
from the words of the question itself. Logic programming rests on this idea: the set of all
the values that a program can write is called its _Herbrand universe_. He died the next year,
in the mountains, at the age of 23.
