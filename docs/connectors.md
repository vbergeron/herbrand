# Connectors

Status: **proposed**, except this, **decided** by the owner:

- loading data comes before the proofs of promises;
- the data has a history with branches, as in Git, with the time of each version, and one can
  ask for the data "as of" a time;
- this history is a brick of its own, separate from the rest of the code: `history/`;
- a version with a conflict is recorded, as in Jujutsu (`jj`), instead of refused. A question
  about it is an error that shows the conflict, and one can ask explicitly for the last valid
  version;
- the inputs of one program can come from different sources;
- the Rust API that creates values comes first, and does not depend on any source. A first
  version is in `src/data.rs`.

A connector gives the rows of the `input` relations: customers, orders, prices. From Rust,
`query` runs on them. The command keeps them in a folder, and changes them
as described in [actions.md](actions.md).

## What the language requires

The API follows from the meaning of a program ([semantics.md](semantics.md)), not from what
databases offer.

1. **A missing row is information.** `not client(c, Vip)` is true when the row is absent. So
   an incomplete answer is worse than none: a cut connection must never look like a short
   table.
2. **All the rows describe one moment.** Laws speak about one world. A customer read before a
   change, and their orders after it, may form a world that never existed. Several sources
   have no common moment: the commit defines it, see below.
3. **The data satisfies the types and each `given`.** Laws rely on it. Once this is checked,
   every law proved without `admit law` holds for this data, provided that the connector told
   the truth.
4. **A relation is a set.** The order of the rows has no meaning, and a row given twice counts
   once.

A connector is therefore not trusted for the shape of its rows, which is checked. It is
trusted to be truthful and complete, and nothing can check that from here.

## Creating values

```
source ──> Raw ──> Table::row ──> Row ──> commit
        any source    types       typed    given
```

`Raw` is what a source gives: a number, a text, a list or a record. `Row` is what the program
accepts. Only `Table::row` makes one, so no code can forget the check.

```rust
let client = Schema::new(&program).table("client").unwrap();
let row = client.row([("id", "c42".into()), ("segment", "Vip".into())])?;
```

- **The type decides, not the source.** The text `Vip` is a `Segment` in one column and the
  name of a person in another. A source never has to know.
- **All the problems are reported**, each with its place: `lines[2].price: expected an
  integer, found "10"`. The source adds the file or the table.
- **Nothing is converted silently.** The text `"10"` is not a number. `Raw` has no `null`, no
  decimal and no boolean: whoever writes the connector decides what they mean.
- **One value, one form.** Fields follow the order of the declaration, and values are ordered.
  Sets, comparisons and hashes rely on this.
- A symbol keeps its quotes inside the program: a customer called `Vip` is not the choice
  `Vip`.

## Asking a question about data

**Implemented** in `src/rules.rs`:

```rust
let rules = Rules::new(source)?;
let world = rules.world([("client", &rows)])?;   // every type, every `given`
let prolog = world.query("client(c42, s?)", 10)?;
```

Only `Rules::world` makes a `World`, so no question is ever asked about data that breaks a
`given`. A version of the history becomes a world in one line, so "as of" needs nothing more:
`base/tests/base.rs` asks the same question at several times and on two branches.

Rows remember neither the program nor its version, so `world` checks their types again. This
is what makes an old commit safe after the program changed.

### Checking only what a change touches

**Implemented.** The content is the truth, and the changes say what to check again.
`World::change` takes the rows added and removed, and works in two steps:

1. **What can be touched.** From the rows that changed, go up through the rules to every tuple
   that may have appeared or disappeared. A `given` that no such tuple can reach is not checked.
2. **Check the `given` for these tuples only**, whether they appear in its conditions, under a
   `not`, or in its conclusion. So removing a customer checks their orders.

The first step ignores the other conditions of a rule, so it can go too wide, and never too
narrow. A rule that calls itself and depends on an input counts as touched everywhere.

This needs a valid starting point: after a conflict, the check is complete again. Random
changes, on a program with six kinds of `given`, get the same verdict as a complete check.

`history/` gives these changes to its caller at each version, and accepts them with
`History::change`. The crate `base/` puts the two together, and keeps the last valid `World`s in
memory, so work that goes on only checks what changes.

### Looking up rows

**Implemented** in `src/relation.rs`. A `Relation` holds the rows of an input, and its only
question is `agreeing`: which rows have these values, where they are known? How it finds them
is private, so it can change without touching the evaluator.

For each column, it keeps the numbers of the rows, sorted by the value in this column. The rows
that share a value are next to each other, and a binary search finds them. When several columns
are known, it takes the one that leaves the fewest rows, and compares the rest.

- The order of a column is made when it is first needed, and is never stored on disk.
- It costs 4 bytes for each row, and copies no value.
- Two `World` that share a table share it too, but a table that changes starts again.

Rejected: a hash table for each set of known columns. It needs copies of the values, and one
more structure for each combination.

**Measured** on the shop of the book, with as many orders as customers. The time follows the
size of the data:

| Customers | Complete check | One row more | 1,000 rows more |
| --- | --- | --- | --- |
| 32,000 | 0.17 s | 0.03 s | 0.05 s |
| 100,000 | 0.5 s | 0.12 s | 0.14 s |
| 200,000 | 1.1 s | 0.24 s | 0.27 s |

Before, the complete check of 32,000 customers took 7 s.

## History

**Implemented** in the crate `history/`, in memory or in a folder. It does not depend on
Herbrand, nor Herbrand on it: the compiler guarantees it. Its caller says how rows and notes are
written as bytes, what a valid version satisfies, and what time it is. The crate `base/` is the
only one that knows both: it says that the types and each `given` must be satisfied. The table
below is that use of it.

| Git | Herbrand |
| --- | --- |
| Blob | A row |
| Tree | A world: for each `input`, a set of rows |
| Commit | A state, its conflict if it has one, its parents, and where each input came from |
| Branch | A name for a commit, which only moves forward |
| `git merge --no-ff` | The only way to merge |

- **A commit that breaks a `given` is recorded, with the reason.** It is a conflict, and a
  later commit solves it. Work goes on meanwhile.
- **Every answer comes from valid data.** Only a `World` can be queried, and `Rules::world`
  makes one only if the types are right and each `given` holds. So the proved laws hold for
  every answer, even if some commits are in conflict.
- **A commit is complete.** Each `input` is either loaded again or taken from the parent. An
  input that was never loaded is not an empty one, and `remove` takes away a table that was
  given by mistake.
- **Sources stay separate.** A commit can take `client` from a database and `order` from a
  file. It records the source and the version of each. Nobody can prove that they agree, but
  a `given` between them is checked.
- **A difference is made of rows**, added and removed. The same question at two commits shows
  what changed for the business.

### Time

`as_of("main", t)` is what `main` contained at the time `t`: its last commit that is not later.

- **A merge counts from the day of the merge.** Data written on a draft at 10 and merged at 30
  was not in `main` at 20. This is why there is no fast-forward: it would rewrite the past of
  the branch.
- **Time never goes back** along a branch. Otherwise "as of" would have two answers. A clock
  that jumps back is an error, not a silent reordering.
- **The caller gives the time**, so a test or a replay always gives the same history.

`valid_as_of("main", t)` is the last version before `t` that is not in conflict. It can be
older than the answer of `as_of`, so whoever uses it must say so. It is never used silently.

This is the time when a version was *recorded*. The date from which a price *applies* is
another notion, and belongs to the data, as a column that rules can read. Mixing them is a
classic mistake: a price corrected today may apply from last month.

### What is kept

A version is made of its parents, its time, its note, its conflict and the digest of each table.
Its own name is the digest of all this. Two versions share the blocks of rows that are equal, so
one row more costs a few kB, whatever the size of the table.

`prune(main, limit)` forgets what was recorded before a time, and cannot be undone.
`prune_dry_run` takes the same arguments, changes nothing, and tells which versions and
branches would be lost.

- From the limit on, `as_of` and `valid_as_of` answer as before. Before it, it is an error, never a wrong
  answer.
- A branch whose last version is lost is deleted, **even if it was never merged**. The main
  branch, which the caller names, is never deleted.
- The other branches merge as before. Random histories check this.

So some versions older than the limit stay: those that were current at the limit, those where
two branches part, the last valid one behind a conflict, and the rules that the data left was
checked with. The dry run lists them. This matters for **personal data**: pruning
does not erase a row that is still in one of these versions, or in a recent one.

The disk has its space back with `sweep`, which deletes the objects that no history uses. It is
refused while another program uses the folder. `Base::prune` does both, for the rules and the
data.

### Merging

A merge starts from the common ancestor, and applies what each side added and removed. Rows
form sets, so a merge never fails. Then each `given` is checked, as for any commit:

```
ancestor   client(c42, Standard)
branch a   client(c42, Vip)
branch b   client(c42, Partner)
merge      client(c42, Vip), client(c42, Partner)     in conflict: one_segment
```

**The conflicts are those that the program declares.** There is no other notion of conflict,
and nothing to configure. If no `given` forbids two segments, both rows are kept, and this is
what the program said. The price is that a missing `given` is silent here: the difference must
be shown.

Two branches merged into each other in a crossed way have several last common ancestors. The
merge of these ancestors is then the base, as in Jujutsu.

Not taken from Jujutsu: rewriting later versions when an older one changes. It would change
the past, and so the answers of "as of".

### Open

- What a commit means after the types or a `given` changed: see [versions.md](versions.md).
- Where the history is stored: see [Storage](#storage).

### Storage

**Decided by the owner**: a folder of files named by their digest, written here, with the rules
and the data in the same folder. **Implemented** in `history/`, and used by `base/`.

```
objects/7c/21...   an object, in the file that has its digest as a name
roots/data         the digest of the last state of a history: its branches, and what was pruned
prolog/            files compiled by SWI-Prolog, which can be deleted
checked/           pairs of rules and data that fit together, which can be deleted
```

- **Tables** (`history/src/tree.rs`) are cut into blocks of about 4 kB, with nodes above. The
  content alone decides where a block ends, so equal parts are shared, and a difference only
  reads the blocks that differ.
- **Rows** are written by `Row::bytes` and read by `Row::read`. Each value has a tag for its
  kind, so an old row can be read without its program. `client(c42, Vip)` takes 10 bytes.
- **A crash** can leave objects that nothing uses, never a history that leads to something
  incomplete. A test stops the program before each change of the disk, and damages what the
  system had not promised to keep.
- **Two programs at once**: a history only moves from where the program saw it. Otherwise the
  operation is refused, and the program opens the history again.
- **A pair of rules and data** that was checked is remembered, by the digests of both and of the
  program that checked. Whoever can write in the folder can forge this, or a version without
  its conflict.

Measured on a table of 200,000 customers: 0.05 s to write it, 0.0001 s to find the one row that
changed, 0.06 s to read all the rows.

### Asking SWI-Prolog

**Decided by the owner, and implemented** in `base/src/prolog.rs`. Reading rows as a text is what
takes time. So the rules are compiled in one file (`.qlf`), and each table in another. The
digest of the table names its file: it is made once, for all the versions that have these rows.
A question then loads the rules, and only the tables that can change its answer.

Measured with 200,000 customers and as many orders:

| | Time |
| --- | --- |
| Write the folder, with the complete check | 2 s |
| First question about the customers | 3.5 s |
| The next ones, at any time in the past where these rows were there | 0.4 s |
| One customer more | 0.2 s |
| First question after that | 3 s |
| Open the folder | less than 1 ms |

A table that changes is compiled again as a whole. Not done: to keep the old file and add the
changes beside it. The answers would come in another order, depending on what was compiled
before, and `limit` would then show different ones.

Proposed for later: a SWI-Prolog that stays open, for a service with many questions.

Rejected:

| Option | Why |
| --- | --- |
| A real Git repository | Slow with millions of rows; Git would merge texts, so its merges cannot be used |
| Irmin | OCaml. Its merges work key by key, while a `given` looks at the whole world, so the check above would still be ours to write |
| JSON, Parquet | Several ways to write the same content, so several digests |
| A library for binary formats, such as `rkyv` | A row is already a slice of the file that was read, without a copy. The format must have one way to write each content and never change, and this is easier to promise for 100 lines of our own |

**Moving the project to OCaml** for Irmin is not proposed: the history is a small part, and
about 9,000 lines work and are tested. OCaml has a better argument, which does not need
Irmin: Rocq can extract the checker of `formal/Kernel.v` as an OCaml program. Used as a second
judge of each proof, it would replace the comparison by hand between the two kernels.
**Open.**

## Where a connection is described

**Not followed for now.** The owner preferred to write data in the language itself: see
[actions.md](actions.md). What follows, until "Names in a query", stays as an idea for sources that
cannot write changes, such as a large database.

**Proposed: outside the program.** The program says `input client(id: Person, segment:
Segment)`, and nothing about files or addresses. The same rules then run on test data and on
real data, and a proof cannot depend on where the rows come from. The connection is an option
of the command:

```
$ herbrand data  shop.herbrand --data ./rows          check the data, and nothing else
$ herbrand query shop.herbrand --data ./rows 'client(c?, Vip)'
```

Rejected: `input client(...) from "postgres://..."`. It mixes the meaning of the rules with
their installation, and addresses often contain passwords.

## Two levels

```
folder of files ─┐
                 ├─> rows ─> types ─> given ─> SWI-Prolog
other program ───┘
```

### 1. A folder

One file for each `input`, named after it, with one JSON object per line:

```
rows/client.jsonl
{"id": "c42", "segment": "Vip"}
{"id": "c43", "segment": "Standard"}
```

| Herbrand | JSON |
| --- | --- |
| `symbol` | A string, kept as it is |
| `Int`, `Nat` | An integer without a decimal point; never a string |
| `type` with choices | The name of the constructor, as a string; with a value, an object with one field: `{"Rate": {"n": 10}}` |
| Record | An object with exactly the declared fields, which satisfies the conditions of the type |
| `[T]` | An array |

JSON rather than CSV, because an order contains a list of lines. CSV can come later, for
inputs without lists or records.

A missing file is an error; an empty file means "no row". They must not be confused.

### 2. Another program

A folder is not enough for a database. Instead of one library for each database, **a
connector is a program**, in any language, that Herbrand starts. They exchange one JSON
object per line, on its standard input and output:

```
-> {"herbrand": 1, "inputs": {"client": {"id": "symbol", "segment": ["Vip", "Standard"]}}}
<- {"ready": true}
-> {"scan": "client"}
<- {"row": {"id": "c42", "segment": "Vip"}}
<- {"row": {"id": "c43", "segment": "Standard"}}
<- {"end": 2}
```

- `end` is mandatory, with the number of rows. Without it, or with another number, the load
  fails: this is requirement 1.
- `{"error": "..."}` can replace any answer, and stops everything.
- From `ready` to the last `end`, the connector reads one moment: a transaction, for a
  database. This is requirement 2, and it is a promise of the connector.
- Passwords stay in the connector, and Herbrand never sees them.

The Rust code sees both levels through one small interface: give the rows of this input, or
an error. It adds no dependency, and the kernel knows nothing about it.

### Later: asking for less

Reading a table of ten million orders to answer about one customer is too much. The checker
already knows which arguments are known before each call, so a connector could announce that
it answers this:

```
-> {"lookup": "order", "where": {"by": "c42"}}
```

The cost is requirement 3: a `given` cannot be checked on rows that were never read. Either
the connector guarantees it, as a unique key does in a database, or the answer must say that
it was not checked. **Open**, and not needed for the first version.

## When the data is wrong

From Rust, `Rules::world` refuses the data, and gives one example for each broken `given`.
With files, **proposed: refuse everything, and report every problem** (the first 20, and their number).

```
error: `one_segment` is broken by the data: c = c42, s1 = Vip, s2 = Standard
 --> rows/client.jsonl:1
 --> rows/client.jsonl:7
```

Skipping a bad row and going on is tempting, and wrong: without its `Vip` row, a customer
becomes "not Vip", and gets another price without a word.

A `given` is checked by a query: its conditions, and the negation of its conclusion. Its
conditions already have to list the values of its variables, so this query always ends.

## Names in a query

**Decided by the owner, and implemented**: in a query, a variable ends with `?`, and another
name in lowercase is a symbol: `client(c42, s?)`. Double quotes are for the symbols that do not
read as a name, such as `"Jean Dupont"`. Answers use the same form: `c? = c42`.

A program still cannot name a customer: a rule about one person belongs in the data.

A forgotten `?` is an error, unless a symbol is expected there: `client(c, Vip)` asks about a
customer called `c`, and the answer is `no`.

## Without data

A query that needs an `input`, directly or through a rule, is an error when there is no data:

```
error: this question needs the rows of `client`
```

`shipping(t) = 0` needs none, and works as today.

## Steps

| Step | Result | Done when |
| --- | --- | --- |
| 0 | Values, in `src/data.rs` | Done: `tests/data.rs` |
| 0b | Commits, branches, merges and time, in memory, in `history/` | Done: random histories in `history/tests` |
| 1 | The error above | Done: `tests/world.rs` |
| 2 | Symbols in queries and answers | Done: an answer can be pasted into the next question |
| 3 | Rows written in the language, with the types checked | Done: [actions.md](actions.md), `base/tests/command.rs` |
| 4 | Each `given` checked, in Rust | Done, with a lookup by column, and only what changes |
| 4b | "As of" in `query` | Done: `--data-at` and `--rules-at` |
| 5 | Another program | Tests with connectors that stop early, lie about `end`, or answer nonsense |
| 6 | An example connector for a real source, and a chapter of the book | It runs on the owner's data |

Steps 1 to 4 make real data usable. Measure the time on 100,000 rows after step 4, before
building anything for speed.

## Not planned

- Being told when the data changes. A load is a picture; load again, and commit.
- Dates, decimals and text. A connector must turn a price into cents, and a date into an
  integer, until these types exist.

## To decide

Which source comes after files of changes: PostgreSQL, or the facts of an existing Prolog
program? It decides step 6, and whether `lookup` is urgent.

Decided since: a wrong value in a file of changes refuses the whole file.
