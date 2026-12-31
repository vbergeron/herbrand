#import "../theme.typ": *

= Asking questions <queries>

== A rule has no direction

A function goes one way: values in, result out. A rule states a link between values. Which
ones are known is decided by the person who asks.

#code("shop", "total")

The usual question gives the lines and asks for the total:

#session("query-forward")

But one can also give the total, and leave a hole somewhere else. "Two articles at 10 are in
the basket. How many at 5 are needed to reach 50?" Or: "how many books at 12 for a payment of
exactly 50, shipping included?"

#session("query-hole")

The second answer goes through three rules in reverse. Four books cost 48, and shipping adds
the 2 that are missing.

A query is a list of conditions, separated by commas. A name that ends with `?` is an
unknown. Without it, a name in lowercase is a symbol from the data: `client(c42, s?)` asks for
the segment of the customer `c42`. When nothing is unknown, the answer is `yes` or `no`:

#code("even", "even", "sum")
#session("query-yes")

== Several answers

A query lists all its answers, one per line:

#session("vat-queries")

This works on lists too. The operator `++` puts two lists together. Asked the other way, it
takes a list apart:

#session("query-lists")

== Answers that are not values

"Which orders have free shipping?" has infinitely many answers. Herbrand does not start to
list them. It answers with a condition:

#session("query-range")

The second query asks for nothing in particular, and gets the policy back: three cases, with
their limits. An answer can thus be a description. This is useful for a support team, and it
is also a good way to read a rule written by somebody else.

This comes from _constraints_. A comparison such as `t >= 50` is not a test that waits for
`t`. It is a piece of information that Herbrand stores and combines with others.

== What to expect

Four limits are worth knowing.

*Only the declared direction is guaranteed to end.* `sum(100) = s?` always gets an answer.
`sum(n?) = 5050` is a legitimate question, but nothing guarantees that the
search for it ends.

*Conditions are not always simplified.* Multiplications are the hardest. For two unknown
numbers whose product is 6, the answer leaves some work to the reader:

#session("query-product")

*Sometimes, Herbrand cannot tell.* An answer with conditions is only printed after a check:
Herbrand looks for numbers that satisfy it, or for a reason why there are none. For most
questions, one of the two succeeds. Here is the surprise of the first chapter, put to the
corrected shop: is there an order that is larger, and costs less?

#session("query-empty")

Multiplications can defeat this check. Can the square of `x`, above 0, be twice another square? The
Greeks knew that it cannot. Herbrand looks, finds nothing, and says so:

#session("query-unknown")

The names that start with `_` are unknowns that the question did not name.

*A query leaves no trace.* The `no` above agrees with the law `fair`, but it comes from a
search by Prolog, today, for one question. The law has a proof that the kernel checked, and
that is checked again each time the rules change.

#key[A query explores. A law concludes.]

== Using real data

Herbrand produces a Prolog program:

```
$ herbrand emit shop.herbrand > shop.pl
```

The result stays close to the source, with one clause for each case, so a Prolog developer
can read it. It can be loaded into an existing application, which adds its customers and its
orders.

For now, this step is manual, and it is the weak point of this chapter. The command `query`
runs without data: it answers questions about the rules, not about your customers. The
hypotheses written with `given` are not checked on the data either. If the data breaks them,
the laws that rely on them say nothing. Loading data, with these checks, is one of the next
milestones.
