# The Herbrand book

Written with [Typst](https://typst.app). There is no text yet: only what it needs.

```
$ typst compile --ignore-system-fonts book/specimen.typ
```

| File | Content |
| --- | --- |
| `theme.typ` | Cover, pages, code blocks, and the functions `logo` and `wordmark` |
| `specimen.typ` | One page of each thing, to judge the look |
| `syntax/herbrand.sublime-syntax` | Which word is what |
| `syntax/herbrand.tmTheme` | The colour of each kind of word |
| `logo/` | The logo: in green, on a dark background, in black, and as an icon |

**The logo.** `⊢` means "can be proved". `|` starts each case of a rule. Stuck
together, they form an H: rules, and what is proved about them. There is one colour,
bottle green (`#006A4E`).

Only the fonts that Typst contains are used: the result is the same everywhere.
