#!/bin/sh
# Checks the Coq model of the kernel. Needs coq 8.18 (`apt-get install coq`).
#
# A file is compiled again only when its text, a compiled file that it uses, or Coq
# changed. This looks at contents, not dates, so it also works in a fresh clone where
# only `*.vo` and `.checked` were restored. `./check.sh --all` compiles everything.
set -e
cd "$(dirname "$0")"
if grep -nE "Admitted|admit\.|Axiom|Parameter" ./*.v; then echo "not proved" && exit 1; fi

mkdir -p .checked
[ "$1" = --all ] && rm -f .checked/*
# What was compiled from a file that no longer exists must not be used.
for vo in *.vo; do
    [ -f "${vo%o}" ] || rm -f "$vo"
done

version=$(coqc --print-version)
digest() { cat "$@" 2>/dev/null | sha256sum | cut -d" " -f1; }

files=$(coqdep -sort ./*.v)
for v in $files; do
    v=${v#./}
    f=${v%.v}
    rules=$(coqdep "$v")
    uses=$(echo "$rules" | sed -n "s/^$f\.vo .*: $f\.v//p")
    # shellcheck disable=SC2086
    input=$(
        echo "$version"
        for i in $v $uses; do echo "$i $(digest "$i")"; done
    )
    if [ "$(cat ".checked/$f" 2>/dev/null)" = "$input
$(digest "$f.vo")" ]; then
        echo "$f (unchanged)"
        continue
    fi
    echo "$f"
    timeout 120 coqc -q "$v"
    printf '%s\n%s\n' "$input" "$(digest "$f.vo")" >".checked/$f"
done
