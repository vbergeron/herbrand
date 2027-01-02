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

These work on a folder, with its rules, its data and their history:

#grid-table(
  columns: (auto, 1fr),
  table.header([Command], [Effect]),
  [`herbrand new FOLDER FILE`], [Makes a folder with the rules of a program, and no data],
  [`herbrand rules FOLDER FILE`], [Replaces the rules, and checks the data with them],
  [`herbrand apply FOLDER FILE`], [Applies a file of changes],
  [`herbrand query FOLDER QUERY`], [Answers a question, on the data],
  [`herbrand log FOLDER`], [Shows the history, as a file of changes],
  [`herbrand branch FOLDER NAME`], [Starts a branch],
  [`herbrand merge FOLDER NAME`], [Brings back what a branch has changed],
)

#grid-table(
  columns: (auto, 1fr),
  table.header([Option], [Effect]),
  [`--strict`], [Refuses what is not proved, and every `admit law`],
  [`--json`], [With `prove`, prints the same content as data],
  [`--branch NAME`], [Works on this branch of a folder, instead of `main`],
  [`--note TEXT`], [With `new` and `rules`, says why],
  [`--time TIME`], [The time of a new version, instead of now],
  [`--data-at TIME`], [With `query` on a folder, uses the data of this time],
  [`--rules-at TIME`], [With `query` on a folder, uses the rules of this time],
)

A time is `2026-03-01T09:30`, in UTC. A date alone, `2026-03-01`, is the end of this day.

== Declarations

#grid-table(
  columns: (1fr, auto),
  table.header([Form], [Meaning]),
  [`symbol Person`], [An identifier from outside],
  [`type Segment = Vip | Standard`], [A choice],
  [`type Promo = Rate(Percent) | None`], [A choice where a constructor carries a value],
  [`type Line = { qty: Nat, price: Nat }`], [A record],
  [`type Percent = { n: Nat, valid: n <= 100 }`], [A record with a condition],
  [`fact vat(k: Kind): Nat`], [A table, then its lines],
  [`input client(id: Person, segment: Segment)`], [Data from outside],
  [`given name(x, y): conditions -> conclusion`], [A hypothesis on this data],
  [`rule name(x: A): B`], [Exactly one result, then the cases],
  [`rule name(x: A): B?`], [At most one result],
  [`rule name(x: A, y: B)`], [A relation],
  [`| case: conditions -> conclusion`], [One case of a rule],
  [`action name(x: A)`], [A way to change the data, then its cases],
  [`| case: conditions -> + row, - row`], [One case of an action],
  [`law name(x, y): conditions -> conclusion`], [A theorem, then `proof`],
  [`admit law name(x): ...`], [A law without a proof],
)

== Changes

Changes are in their own file, with one effect or one action on each line.

#grid-table(
  columns: (1fr, auto),
  table.header([Form], [Meaning]),
  [`change "name"`], [One version of the data, then its lines],
  [`+ client(ada, Vip)`], [Adds a row that is not there],
  [`- client(ada, Vip)`], [Removes a row that is there],
  [`promote(ada)`], [Runs an action],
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
  [`# text`], [A comment, until the end of the line],
  [`### text ###`], [A comment, on one or several lines],
)

== Proofs

Tactics are written one per line. The branches of a tactic start with `|`, in the same column.

#grid-table(
  columns: (auto, 1fr),
  table.header([Form], [Branches]),
  [`induction x`], [`[]` and `[x, ..r]` for a list, `Rate(r)` and `None` for a choice; none for an integer. First line only],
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

/ Action: A rule whose conclusion is a list of effects.
/ Case: One line of a rule, with a name. A rule holds when one of its cases does.
/ Certificate: Numbers that let anyone check an arithmetic argument without solving it again.
/ Change: A named group of effects. It makes one version of the data.
/ Conflict: The state of data that breaks a `given`, or of rules with a false or unproved law.
/ Constraint: A condition on unknown numbers, kept and combined with others.
/ Counterexample: Values for which a law is false.
/ Effect: One row to add to an `input`, or to remove.
/ Goal: What a branch of a proof must still establish.
/ Induction: Proving a law for a value by assuming it for smaller ones.
/ Kernel: The small program that checks proofs.
/ Law: A sentence about the rules, true for all the values of its variables.
/ Promise: What the header of a rule says about the number of its results.
/ Relation: A link between values, true or false for each choice of them.
/ Tactic: One step of a written proof.
/ Version: The rules or the data as they were after one change. It never changes.
