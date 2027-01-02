# The kernel in Rocq

A model of the Herbrand kernel, and the proof that what it accepts is true. The
rules are explained in [docs/types.md](../docs/types.md#specification).

```
$ apt-get install coq      # 8.18
$ ./check.sh               # about 20 seconds the first time
$ ./check.sh --all         # compiles everything again
```

A file is compiled again only when its text, or a compiled file that it uses, changed.

| File | Content |
| --- | --- |
| `Syntax.v` | Shapes, terms, literals, programs |
| `Model.v` | Meaning of a program: exactly one model, if it is stratified |
| `Arith.v` | Arithmetic certificates, and their correctness |
| `Kernel.v` | The checker, as a program that runs |
| `Eval.v` | Substitution lemmas |
| `Soundness.v` | Each step of the checker is correct |
| `Main.v` | Accepted laws are true; `0 = 1` is never accepted |
| `Types.v` | Types with conditions mean the same as their translation |
| `Typing.v` | Rules and laws with types: their meaning, the closest common type, the result that disappears, the conditions that can be left out |
| `Script.v` | Proofs written with tactics: sound, resistant to new facts, and complete |
| `Examples.v` | Real proofs, accepted; forged proofs, refused |

One axiom is used, the excluded middle; `check.sh --all` prints it.

This is a model, written by hand next to `src/kernel`. It shows that the rules are
right, not that the Rust code follows them. When you change a rule in one place,
change it in the other. To try a new forged proof, first remove the guard that it
aims at: it must then be accepted, or it is refused for another reason.
