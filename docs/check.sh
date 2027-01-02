#!/bin/sh
# The documents lead somewhere: each link and each path exists, and no file is missing from
# the maps. Prints what is wrong. Run by `./check.sh docs`.
cd "$(dirname "$0")/.." || exit 2
wrong=$(
    # Links between documents. Those to a site or to a title of the same page are left.
    git ls-files '*.md' | while read -r file; do
        # Code is not a link.
        sed -e '/^```/,/^```/d' -e 's/`[^`]*`//g' "$file" | grep -o '](\([^)#]*\)' | cut -c3- |
            grep -v '^$\|^https\{0,1\}:' | while read -r link; do
            [ -e "$(dirname "$file")/$link" ] || echo "$file: the link $link leads nowhere"
        done
    done
    # Paths between backquotes in the maps. In `architecture.md`, they are in a table.
    for file in AGENTS.md docs/architecture.md; do
        grep -o '`[A-Za-z./_-]*/[A-Za-z./_-]*`' "$file" | tr -d '`' | sort -u | while read -r path; do
            [ -e "$path" ] || echo "$file: there is no $path"
        done
    done
    git ls-files 'src/*.rs' 'base/src/*.rs' 'history/src/*.rs' | while read -r path; do
        grep -q "^| .*\`$path\`.*|" docs/architecture.md ||
            echo "docs/architecture.md: $path is not in the table"
    done
    git ls-files 'docs/*.md' | while read -r path; do
        grep -q "^| .*\`$path\`" AGENTS.md || echo "AGENTS.md: $path is not in the table"
    done
)
[ -z "$wrong" ] || { echo "$wrong" && exit 1; }
