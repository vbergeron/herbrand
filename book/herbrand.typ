// The Herbrand book.
//   typst compile --ignore-system-fonts book/herbrand.typ
#import "theme.typ": *

#show: book.with(
  title: "The Herbrand Book",
  subtitle: [Business rules you can run, query and prove],
  version: "Second edition, draft",
  contents: true,
)

#include "chapters/1-why.typ"
#include "chapters/2-tour.typ"
#include "chapters/3-language.typ"
#include "chapters/4-queries.typ"
#include "chapters/5-data.typ"
#include "chapters/6-proofs.typ"
#include "chapters/7-trust.typ"
#include "chapters/8-next.typ"
#include "chapters/9-reference.typ"
