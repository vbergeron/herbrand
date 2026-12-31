# Versions of the rules and of the data

Status: the owner wants to **choose the time of the rules and the time of the data
separately**, and has decided that **a conflict is recorded**, not refused, and that a question
about a version in conflict is an error. The rest is **proposed** here. A prototype works in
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
| The data has an input that the rules do not know | Ignored, see below |
| A field, or the type of a field, changed | Refused, with the row |
| A constructor was added | Old data works. New data with old rules works until a row uses it |
| A `given` was added | Refused if the data breaks it |

## Versions change together, sometimes

A version of the data is accepted by some rules, and its note says which. This is why an
invariant of `history/` also receives the note. Without it, the first rules would judge the
data forever.

New rules that refuse the current data are recorded too. The question "now, now" is then an
error until the data follows, and nothing waits for anything else.

## To decide

1. **Rules with a law that is not proved.** Can they answer questions? Proposed: yes, with a
   warning, because a law does not change what the rules compute; this is what `herbrand query`
   does today. They are in conflict all the same, so the last valid version is one where
   everything is proved. Rules that do not compile answer nothing.
2. **Valid rules and valid data that do not fit together.** "The last valid version" does not
   say which of the two goes back. Proposed: neither. The error says what does not fit, and the
   person chooses the two times.
   The reverse exists: data in conflict with its own rules can satisfy others. Proposed: what
   counts is the pair, so this question has an answer.
3. **Inputs that the rules do not know.** Proposed: ignore them when a question combines two
   times, because rules that do not mention them cannot depend on them. When data is written,
   an unknown input is a conflict: it is probably a mistake in a name.
4. **A journal of operations**, as in Jujutsu, to undo a merge. Proposed: later, with the
   storage. Pruning would stay impossible to undo.

Later, because they need something else first:

- Data that no longer has the right shape is refused. A rule could compute the old shape from
  the new one. A default value would be a guess.
- "As of" is the time when a rule was recorded. A rate decided in December and valid from
  January has two dates. The second one could be a column of a `fact`, once dates exist.

## What it changes for storage and the index

- Storage has to write two kinds of rows, declarations and data. A declaration is a text, so
  the format of the rows must not assume `input` rows.
- The note of a version of the data must name a version of the rules, in a way that is still
  right after a restart. The numbers of today are only valid in memory. **A hash of the
  content** would be, so it should be decided before the format on disk.
- Pruning the rules must keep the versions that the data still names.
- An index belongs to a pair, or to the data alone. It should not be stored: it can be computed
  again.
