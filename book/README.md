# The Herbrand Book

For a developer who writes business rules, and does not know logic. Written with
[Typst](https://typst.app):

```
$ typst compile --ignore-system-fonts book/herbrand.typ
```

| File | Content |
| --- | --- |
| `herbrand.typ` | The book: it includes the `chapters/` |
| `examples/` | The programs, and the files of changes, shown with `#changes`. A chapter shows one with `#code("shop", "fair")`: a file, and the declarations to print |
| `sessions/` | Commands and what they print, shown with `#session("shop-check")` |
| `theme.typ` | Cover, pages, code blocks, tables, logo |
| `specimen.typ` | One page of each thing, to judge the look |
| `syntax/` | Which word is what, and the colour of each kind of word |
| `logo/` | The logo: in green, on a dark background, in black, and as an icon |

**What the book prints is checked.** `base/tests/book.rs` runs each command of `sessions/` again,
and compares. After a change of a message, `UPDATE=1 cargo test -p herbrand-base --test book` rewrites them:
read the diff, and the text around it. The sessions run in the order of their names, in one copy
of `examples/`: those of the chapter on data continue each other. To add a session, write its lines `$ herbrand ...`
and do the same. A program that does not work yet is shown with `#planned`.

**The logo.** `|` starts each case of a rule, and `⊢` means "can be proved". The bar,
then the sign turned around (`⊣`), form an H: the rules, and what is proved about them. There is one colour, bottle green (`#006A4E`).

Only the fonts that Typst contains are used: the result is the same everywhere.
