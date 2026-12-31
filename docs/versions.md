# Versions of the rules and of the data

Status: the owner wants to **choose the time of the rules and the time of the data
separately**, and has decided that **a conflict is recorded**, not refused. What is decided is
listed [below](#decided-by-the-owner); the rest is **proposed**. A prototype works in
memory: `tests/versions.rs`.

## Two histories

```
rules history  ── as of r ──> program ──┐
                                        ├──> World ──> answer
data history   ── as of d ──> rows ─────┘
```

| | Rules | Data |
| --- | --- | --- |
| Contains | Types, inputs, facts, `given`, rules, laws | The rows of each `input` |
| A row is | A declaration | A row |
| A valid version satisfies | The checks, and the proof of every law | The types and each `given`, of the rules named in its note |
| A conflict is | Two declarations of the same name, or a law that is no longer proved | A broken `given` |

Both use the crate `history/`, which still knows nothing about either. The static data of the
domain, such as a table of rates, is made of `fact`s: it changes with the rules.

They are two histories, not one with everything in it. With a single one, no version would
have the rules of June and the data of May.

## A program is a set of declarations

`split` cuts a source into declarations, and `join` writes it again (`src/source.rs`). The
order of the declarations has no meaning, except that a law uses those proved before it.
`join` finds this order from the proofs.

So rules merge like rows. Two branches that change two different rules merge. If they change
the same one, the result declares it twice, and the compiler refuses it. If one raises a rate
and the other adds a law that limits it, the texts do not conflict but the proof fails: a
merge of texts, as in Git, would have accepted it. The merge is recorded with these messages,
and a later version solves the conflict.

The layout between declarations is lost: `join` always writes them in the same order. The
comments stay with the declaration below them.

## Any rules, any data

| Rules | Data | The question |
| --- | --- | --- |
| Then | Then | What did we answer that day, and why? |
| New | Then | What would the new rules have answered? |
| Draft | Now | What would this change do? |
| Then | Now | What would we answer without the change? |

**What is guaranteed.** Laws are proved about the rules, for all data that satisfies the types
and each `given`. So nothing has to be proved again for a pair: `Rules::world` checks the rows
against these rules, and then every law of this version of the rules holds.

**Not every pair makes sense**, and the answer then says why:

| Between the two | Result |
| --- | --- |
| A rule, a fact or a law changed | Works |
| The rules have an input that the data does not know | Refused: `there is no data for ...` |
| The data has an input that the rules do not know | Ignored |
| A field, or the type of a field, changed | Refused, with the row |
| A constructor was added | Old data works. New data with old rules works until a row uses it |
| A `given` was added | Refused if the data breaks it |

## Versions change together, sometimes

A version of the data is accepted by some rules, and its note says which. This is why an
invariant of `history/` also receives the note. Without it, the first rules would judge the
data forever.

New rules that refuse the current data are recorded too. The question "now, now" is then an
error until the data follows, and nothing waits for anything else.

## Decided by the owner

1. **Rules with a law that is not proved can answer questions**, with a warning, because a law
   does not change what the rules compute. In strict mode, it is an error. They are in conflict
   all the same, so the last valid version is one where everything is proved. Rules that do not
   compile answer nothing.
2. **What counts is the pair.** Rules and data that fit together give an answer, even if the
   data is in conflict with the rules of its own time. Otherwise the error says what does not
   fit, and the person chooses the two times: neither goes back by itself.
3. **Inputs that the rules do not know** are ignored when a question combines two times,
   because rules that do not mention them cannot depend on them. When data is written, an
   unknown input is a conflict: it is probably a mistake in a name.

A journal to undo operations is a detail of the storage, and is left to it.

Later, because they need something else first:

- Data that no longer has the right shape is refused. A rule could compute the old shape from
  the new one. A default value would be a guess.
- "As of" is the time when a rule was recorded. A rate decided in December and valid from
  January has two dates. The second one could be a column of a `fact`, once dates exist.

## Digests of the content

**Decided by the owner: SHA-256.** It is standard, so somebody can compute a digest again without
Herbrand. A digest is written `sha256:7c21...`, to leave room for another function. The code
comes from the crate `sha2`, used by `history/` only: neither the kernel nor the rest of
Herbrand depends on it.

**Implemented:**

- `Digest::of(parts)` writes the length of each part before it. A digest can be a part of another.
- `History::digests(id, bytes)` gives one digest for each table of a version. The note and the
  time are left out, so the same rows have the same digests on two branches.
- `Row::bytes` writes a row in a fixed way. The symbol `"Vip"` and the choice `Vip` differ.

About 0.2 s for 400,000 rows. The digests are not kept yet: each call computes them again.

## Checking less when the rules change

**Implemented.** `Rules::scope` gives all that the answer to a `given` depends on: its
statement, every relation it reaches, and their types. With the same scope and the same rows,
the answer is the same. Moving a rule in the file changes nothing.

`Rules::world_after(before, tables)` uses it. `before` can have other rules, other rows, or both:

| The scope | The rows it reads | What is checked |
| --- | --- | --- |
| Same | Same | Nothing |
| Same | Other | What the change touches |
| Other | Any | Everything, for this `given` |

It compares the scopes themselves, not their digests, so nothing has to be trusted. Random
edits of the rules and of the rows get the same verdict as a complete check. With 200,000
customers and as many orders, adding a rule that no `given` uses takes 0.6 s instead of 1 s:
what remains is to read the types of the rows, and to compare the tables.

Open, for the storage: to remember a verdict on disk, name it by the digest of the scope and of
the tables it reads (`tests/versions.rs` shows how). The name must also contain the version of
the checker, so that a bug that is fixed does not leave wrong verdicts behind. The proofs of the
laws could be remembered in the same way.

Proposed, with the storage: a table cut into blocks, each with its digest, in a tree whose shape
only depends on the content (a "prolly tree"). Two versions would share their equal blocks, and
a difference would be found without reading the rest.

## What it changes for storage and the index

- Storage has to write two kinds of rows, declarations and data. A declaration is a text, so
  the format of the rows must not assume `input` rows.
- The note of a version of the data must name a version of the rules, in a way that is still
  right after a restart. The numbers of today are only valid in memory. A digest of the
  content is right after a restart: see below.
- Pruning the rules must keep the versions that the data still names.
- An index belongs to a pair, or to the data alone. It should not be stored: it can be computed
  again.
