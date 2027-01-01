# Actions and changes

Rules derive, and never modify. What modifies the data is an *effect*.

**Decided by the owner, and implemented**: effects are a part of the language, instead of files
in another format. There are three levels, in `src/action.rs`:

| | What it is | Where |
| --- | --- | --- |
| `+ row`, `- row` | An effect: one row to add, or to remove | In both of the others |
| `action` | A rule with effects: from the data, it gives some effects | In the program |
| `change "name"` | A named group of effects, applied together | In a file of its own |

```
action promote(c: Person)
| enough: client(c, Standard), points(c, n), n >= 100
       -> - client(c, Standard), + client(c, Vip)
```

```
change "c50 arrives, and c42 becomes Vip"
  + client(c50, Standard)
  promote(c42)

change "c43 leaves"
  - client(c43, Standard)
```

A change is not a declaration of the program. The order of the declarations has no meaning, and
what is proved about them is always true; a change happens once, after another one. A program
that contains one is an error.

## What an action means

- A case reads the parameters by their name. Apart from this, its conditions are those of a
  rule: same types, same order of evaluation, same errors.
- **Every case that applies gives its effects**, for each way to satisfy its conditions. So an
  action can change one row, or all those that it finds.
- A parameter that no case uses is an error. One that some case does not need is not.
- An effect is on an `input`, and names all its values: `- client(c, _)` is an error.
- A `Nat` is at least 0, as in a rule: `+ points(c, m - n)` gives nothing if `n` is too large.

An action changes nothing to the proofs: the kernel and SWI-Prolog do not see it.

## What a change means

- **Everything in a change reads the data as it was before.** Its order has no meaning. To read
  the result of an effect, write another change below: they are applied in the order of the file.
- **The effects are put together.** The same one given twice counts once.
- **An effect that changes nothing is an error**: to add a row that is there, or to remove one
  that is not. It is often a mistake in a name. So no row can be both added and removed.
- **An action that gives no effect is an error.**
- It contains only plain values. To search the data, declare an action: it has a name, and is
  checked with the program.
- **All the changes of a file are applied, or none**, when one of these errors is found.

Then each `given` is checked, once for each change. If one is broken, the version is recorded
in conflict, as for any other version: see [connectors.md](connectors.md#history). An action
cannot run on data in conflict, because its conditions would read wrong data: solve it with `+`
and `-` first, possibly in the same file.

## The command

```
$ herbrand new shop shop.herbrand           a folder, with the rules, and inputs without rows
$ herbrand apply shop january.changes       each change makes a version
$ herbrand query shop 'client(c?, Vip)'
$ herbrand query shop 'client(c?, Vip)' --data-at 2026-01-31 --rules-at 2026-03-01
$ herbrand log shop                         the history of the data, and that of the rules
$ herbrand rules shop shop.herbrand         other rules, and the data checked with them
$ herbrand branch shop trial                then --branch trial with the others
$ herbrand merge shop trial
```

- The operations on the history are commands, and not a part of the language: as `git`, they
  work on versions, and not on rows.
- **`log` prints a file of changes.** The actions are replaced by their effects, and the rest is
  in comments. Applied to a new folder, it gives the same data.
- Times are in UTC. A date alone is the end of this day. `--time` says when a version is
  recorded, to import an old history.
- An `input` that new rules have added starts without rows. One that they have removed goes away
  if it has no rows. Otherwise the data is in conflict, and nothing is lost: bring the
  declaration back, remove the rows, and take it away again.
- The command fails when the last version that it records is in conflict. The version is there
  all the same.

Measured with 200,000 customers, and as many rows of points: 5.5 s to add everything from a file,
1.8 s for an action on one customer, of which 1 s to read and check the data.

## Next

**Proposed:**

1. **To prove that an action keeps each `given`**, whatever the data. `promote` can never give
   two segments to a customer: proved once, instead of checked each time. This is what a
   database cannot do. It needs the kernel to talk about the data before and after.
2. A mode where only actions can change the data, which is then always valid.
3. Files of another format, such as JSON: a program that writes changes is enough for now.
