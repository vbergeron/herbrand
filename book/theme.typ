// The look of the Herbrand book. Only the fonts that Typst contains are used, so
// the result is the same everywhere.

// Bottle green, the only colour of the logo.
#let bottle = rgb("#006A4E")
#let ink = rgb("#1C2B27")
#let mist = rgb("#F5F8F7")
#let code-font = "DejaVu Sans Mono"

#let logo(width: 1em, dark: false) = image(
  if dark { "logo/herbrand-on-dark.svg" } else { "logo/herbrand.svg" },
  width: width,
  alt: "Herbrand",
)

// The logo with the name.
#let wordmark(size: 24pt, dark: false) = grid(
  columns: 2,
  align: horizon,
  column-gutter: size * 0.3,
  logo(width: size * 1.5, dark: dark),
  text(font: "Libertinus Serif", size: size, weight: "semibold", fill: if dark { white } else { bottle })[Herbrand],
)

// A program of `examples/`, or only the declarations that are named. They are
// separated by blank lines in the file. `base/tests/book.rs` checks every example.
#let code(file, ..names) = {
  let whole = read("examples/" + file + ".herbrand").trim()
  let parts = whole.split("\n\n")
  let shown = if names.pos().len() == 0 { whole } else {
    names.pos().map(name => {
      let declared = regex("(?m)^(admit law|law|given|rule|action|fact|input|symbol|type) " + name + "\\b")
      let found = parts.filter(p => p.contains(declared))
      assert(found.len() == 1, message: file + ": " + name + " is declared " + str(found.len()) + " times")
      found.first()
    }).dedup().join("\n\n")
  }
  block(breakable: false, width: 100%, {
    raw(shown, lang: "herbrand", block: true)
    place(top + right, dx: -8pt, dy: 6pt, text(7.5pt, fill: luma(130), font: code-font, file + ".herbrand"))
  })
}

// A file of changes of `examples/`, whole.
#let changes(file) = block(breakable: false, width: 100%, {
  raw(read("examples/" + file + ".changes").trim(), lang: "herbrand", block: true)
  place(top + right, dx: -8pt, dy: 6pt, text(7.5pt, fill: luma(130), font: code-font, file + ".changes"))
})

// Commands and what they print, from `sessions/`: `base/tests/book.rs` runs them again.
#let session(name) = {
  show regex("(?m)^\\$ .*$"): set text(weight: "bold", fill: ink)
  show regex("(?m)^(error|FALSE|in conflict)"): set text(weight: "bold", fill: rgb("#B3261E"))
  show regex("(?m)^(warning|UNPROVED|ADMITTED)"): set text(weight: "bold", fill: rgb("#8A4B08"))
  show regex("(?m)^(proved|ok)\\b"): set text(weight: "bold", fill: bottle)
  show raw: set text(size: 0.92em)
  raw(read("sessions/" + name + ".txt").trim(), block: true)
}

// A program that Herbrand does not accept yet.
#let planned(body) = block(breakable: false, width: 100%, {
  body
  place(top + right, dx: -8pt, dy: 6pt, text(7.5pt, fill: rgb("#8A4B08"), weight: "bold")[NOT IMPLEMENTED YET])
})

// A point worth remembering.
#let key(body) = block(
  width: 100%,
  inset: (x: 12pt, y: 10pt),
  stroke: (top: 0.8pt + bottle, bottom: 0.8pt + bottle),
  breakable: false,
  text(fill: bottle, body),
)

#let grid-table(columns: (), ..cells) = {
  set text(size: 0.93em)
  set par(justify: false)
  show table.cell.where(y: 0): set text(weight: "semibold", fill: bottle)
  show table: block.with(breakable: false)
  table(
    columns: columns,
    stroke: (x, y) => (bottom: if y == 0 { 0.8pt + bottle } else { 0.4pt + luma(205) }),
    inset: (x: 6pt, y: 5.5pt),
    align: left,
    ..cells,
  )
}

#let cover(title: none, subtitle: none, author: none, version: none) = page(
  fill: bottle,
  margin: 2.6cm,
  header: none,
  footer: none,
  {
    set text(fill: white)
    set par(justify: false)
    // The drawing has a margin of 18% inside its box.
    move(dx: -0.95cm, logo(width: 5.2cm, dark: true))
    v(1fr)
    block(text(size: 44pt, weight: "semibold", title), below: 0.9cm)
    text(size: 17pt, fill: rgb("#BFE3D7"), subtitle)
    v(1fr)
    line(length: 3cm, stroke: 1.5pt + white)
    v(0.3cm)
    text(size: 11pt)[#author #h(1fr) #version]
  },
)

#let book(title: none, subtitle: none, author: none, version: none, contents: false, body) = {
  set document(title: title, ..if author != none { (author: author) })
  set text(font: "Libertinus Serif", size: 11pt, fill: ink, lang: "en")
  set par(justify: true, leading: 0.68em, spacing: 1.1em)
  set raw(syntaxes: "syntax/herbrand.sublime-syntax", theme: "syntax/herbrand.tmTheme")
  show raw: set text(font: code-font, size: 0.86em)
  show raw.where(block: true): it => block(
    width: 100%,
    fill: mist,
    inset: (x: 12pt, y: 10pt),
    stroke: (left: 2pt + if it.lang == "herbrand" { bottle } else { luma(190) }),
    breakable: false,
    align(left, it),
  )
  show link: set text(fill: rgb("#1F5FA8"))
  set heading(numbering: "1.1", supplement: [Chapter])
  show figure.caption: set text(size: 0.92em, fill: luma(80))
  show heading: set text(fill: bottle)
  show heading.where(level: 1): it => {
    pagebreak(weak: true)
    v(1.2cm)
    block(text(size: 25pt, it), below: 0.9cm)
  }
  show heading.where(level: 2): set block(above: 1.7em, below: 0.9em)

  cover(title: title, subtitle: subtitle, author: author, version: version)
  set page(
    paper: "a4",
    margin: (x: 2.8cm, top: 2.8cm, bottom: 2.6cm),
    header: context if here().page() > 2 {
      grid(columns: (auto, 1fr), align: (horizon, horizon + right), logo(width: 13pt), text(9pt, fill: luma(110), title))
    },
    footer: context align(center, text(9pt, fill: luma(110), counter(page).display())),
  )
  if contents {
    show outline.entry.where(level: 1): set block(above: 0.6em)
    show outline.entry.where(level: 1): set text(weight: "semibold", fill: bottle)
    set text(size: 9pt)
    set par(leading: 0.3em, spacing: 0.3em)
    outline(depth: 2, title: [Contents])
  }
  body
}
