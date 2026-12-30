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

#let book(title: none, subtitle: none, author: none, version: none, body) = {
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
  set heading(numbering: "1.1")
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
  body
}
