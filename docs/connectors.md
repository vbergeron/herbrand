# Connectors

Status: **proposed**, nothing is implemented. The owner has decided that loading data comes
before the proofs of promises. Everything else here waits for a decision.

A connector gives the rows of the `input` relations: customers, orders, prices. Today
`query` runs without any, so `client(c, Vip)` answers `no`, which looks like "no customer is
Vip" and means "no data".

## What the language requires

The API follows from the meaning of a program ([semantics.md](semantics.md)), not from what
databases offer.

1. **A missing row is information.** `not client(c, Vip)` is true when the row is absent. So
   an incomplete answer is worse than none: a cut connection must never look like a short
   table.
2. **All the rows describe one moment.** Laws speak about one world. A customer read before a
   change, and their orders after it, may form a world that never existed.
3. **The data satisfies the types and each `given`.** Laws rely on it. Once this is checked,
   every law proved without `admit law` holds for this data, provided that the connector told
   the truth.
4. **A relation is a set.** The order of the rows has no meaning, and a row given twice counts
   once.

A connector is therefore not trusted for the shape of its rows, which is checked. It is
trusted to be truthful and complete, and nothing can check that from here.

## Where a connection is described

**Proposed: outside the program.** The program says `input client(id: Person, segment:
Segment)`, and nothing about files or addresses. The same rules then run on test data and on
real data, and a proof cannot depend on where the rows come from. The connection is an option
of the command:

```
$ herbrand data  shop.herbrand --data ./rows          check the data, and nothing else
$ herbrand query shop.herbrand --data ./rows 'client(c, Vip)'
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
| `type` with choices | The name of the constructor, as a string |
| Record | An object with exactly the declared fields |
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
an error. It keeps the project without dependencies, and the kernel knows nothing about it.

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

**Proposed: refuse everything, and report every problem** (the first 20, and their number).

```
error: `one_segment` is broken by the data: c = "c42", s1 = Vip, s2 = Standard
 --> rows/client.jsonl:1
 --> rows/client.jsonl:7
```

Skipping a bad row and going on is tempting, and wrong: without its `Vip` row, a customer
becomes "not Vip", and gets another price without a word.

A `given` is checked by a query: its conditions, and the negation of its conclusion. Its
conditions already have to list the values of its variables, so this query always ends.

## Names in a query

`client("c42", s)` needs a way to write a symbol. **Proposed: between double quotes, in
queries only.** A program still cannot name a customer: a rule about one person belongs in the
data. Answers use the same form: `c = "c42"`.

## Without data

A query that needs an `input`, without `--data`, becomes an error that names it:

```
error: this question needs the rows of `client`
  help: add `--data FOLDER`
```

`shipping(t) = 0` needs none, and works as today.

## Steps

| Step | Result | Done when |
| --- | --- | --- |
| 1 | The error above | No query answers `no` for lack of data |
| 2 | Symbols between quotes, in queries and answers | An answer can be pasted into the next question |
| 3 | A folder, with the types checked | Each wrong kind of value is a test, with its file and line |
| 4 | Each `given` checked | Random data: the same verdict as the reference evaluator |
| 5 | Another program | Tests with connectors that stop early, lie about `end`, or answer nonsense |
| 6 | An example connector for a real source, and a chapter of the book | It runs on the owner's data |

Steps 1 to 4 make real data usable. Measure the time on 100,000 rows after step 4, before
building anything for speed.

## Not planned

- Writing data. Rules derive, and do not modify: see `action` in [roadmap.md](roadmap.md).
- Being told when the data changes. A load is a picture; load again.
- Dates, decimals and text. A connector must turn a price into cents, and a date into an
  integer, until these types exist.

## To decide

1. Is the connection described outside the program?
2. Does one wrong row refuse the whole load?
3. Are symbols written between double quotes, in queries only?
4. Where is the first real data: PostgreSQL, files, or the facts of an existing Prolog
   program? It decides step 6, and whether `lookup` is urgent.
