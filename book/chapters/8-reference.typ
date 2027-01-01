#import "../theme.typ": *

= Quick reference <reference>

== Commands

#grid-table(
  columns: (auto, 1fr),
  table.header([Command], [Effect]),
  [`herbrand check FILE`], [Checks the program, its promises and its proofs],
  [`herbrand prove FILE LAW`], [Shows what is left to prove in one law],
  [`herbrand query FILE QUERY`], [Answers a question, with SWI-Prolog],
  [`herbrand emit FILE`], [Prints the Prolog program],
)

#grid-table(
  columns: (auto, 1fr),
  table.header([Option], [Effect]),
  [`--strict`], [Refuses what is not proved, and every `admit law`],
  [`--json`], [With `prove`, prints the same content as data],
)

== Declarations

#grid-table(
  columns: (1fr, auto),
  table.header([Form], [Meaning]),
  [`symbol Person`], [An identifier from outside],
  [`type Segment = Vip | Standard`], [A choice],
  [`type Line = { qty: Nat, price: Nat }`], [A record],
  [`fact vat(k: Kind): Nat`], [A table, then its lines],
  [`input client(id: Person, segment: Segment)`], [Data from outside],
  [`given name(x, y): conditions -> conclusion`], [A hypothesis on this data],
  [`rule name(x: A): B`], [Exactly one result, then the cases],
  [`rule name(x: A): B?`], [At most one result],
  [`rule name(x: A, y: B)`], [A relation],
  [`| case: conditions -> conclusion`], [One case of a rule],
  [`law name(x, y): conditions -> conclusion`], [A theorem, then `proof`],
  [`admit law name(x): ...`], [A law without a proof],
)

== Expressions and conditions

#grid-table(
  columns: (auto, 1fr),
  table.header([Form], [Meaning]),
  [`+` `-` `*`], [Arithmetic on integers],
  [`=` `!=` `<` `<=` `>` `>=`], [Comparisons; the last four are for integers],
  [`[]` `[x, y]` `[x, ..r]`], [Lists: empty, two elements, a first element and the rest],
  [`a ++ b`], [One list, then the other],
  [`{ qty: 2, price: 10 }` `l.qty`], [A record, and one of its fields],
  [`f(x)`], [The result of a rule],
  [`p(x)` `not p(x)`], [The relation holds, or does not],
  [`_`], [A value that does not matter],
  [`-- text`], [A comment],
)

== Proofs

Tactics are written one per line. The branches of a tactic start with `|`, in the same column.

#grid-table(
  columns: (auto, 1fr),
  table.header([Form], [Branches]),
  [`induction x`], [`[]` and `[x, ..r]` for a list; none for an integer. First line only],
  [`induction p(x)`], [The cases of the rule `p`. First line only],
  [`cases x` #h(1em) `cases p(x)`], [The shapes of a value, or the cases of the rule],
  [`split condition`], [`yes` and `no`],
  [`use name(x, y)`], [None. A law, a `given`, or the law itself on something smaller],
  [`use rule.case(x)`], [None. One case of a rule],
  [`have condition`], [None],
  [`compute`], [None],
  [`exact` #h(1em) `absurd` #h(1em) `arith` #h(1em) `auto`], [None: they close the branch],
  [`?`], [None],
)

Every branch is written, and ends with a tactic that closes it. A branch can rename a variable whose name is
taken: `| next with b = s:`.

== Words

/ Case: One line of a rule, with a name. A rule holds when one of its cases does.
/ Certificate: Numbers that let anyone check an arithmetic argument without solving it again.
/ Constraint: A condition on unknown numbers, kept and combined with others.
/ Counterexample: Values for which a law is false.
/ Goal: What a branch of a proof must still establish.
/ Induction: Proving a law for a value by assuming it for smaller ones.
/ Kernel: The small program that checks proofs.
/ Law: A sentence about the rules, true for all the values of its variables.
/ Promise: What the header of a rule says about the number of its results.
/ Relation: A link between values, true or false for each choice of them.
/ Tactic: One step of a written proof.
