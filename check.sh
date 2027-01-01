#!/bin/sh
# Runs every check, and prints only what fails. Usage: ./check.sh [rust|book|formal|docs]
# Without an argument, all the parts run. The CI runs each one with this script.
cd "$(dirname "$0")" || exit 2
part=${1:-all}
case $part in all | rust | book | formal | docs) ;; *) sed -n 2,3p "$0" && exit 2 ;; esac
log=$(mktemp) && trap 'rm -f "$log"' EXIT
status=0

step() {
    name=$1 && shift
    if timeout "${LIMIT:-120}" "$@" >"$log" 2>&1; then
        echo "ok      $name"
    else
        code=$?
        status=1
        [ $code = 124 ] && echo "TIMEOUT $name" || echo "FAILED  $name"
        grep -v "^test .* ok$\|^running \|^     Running\|^$" "$log" | head -n 80
    fi
}

wanted() { [ "$part" = all ] || [ "$part" = "$1" ]; }

# Something is not checked: a warning on a computer, an error in the CI.
has() {
    command -v "$1" >/dev/null && return
    echo "WARNING $1 is missing: $2"
    [ -n "${CI:-}" ] && status=1
    return 1
}

# The model of the kernel does not depend on the rest: it runs at the same time.
if wanted formal && has coqc "the model of the kernel is not checked"; then
    formal_out=$(mktemp) && trap 'rm -f "$log" "$formal_out"' EXIT
    (log=$(mktemp); LIMIT=${LIMIT:-600} step formal formal/check.sh >"$formal_out"; rm -f "$log"; exit $status) &
    formal=$!
fi
if wanted rust; then
    has swipl "the tests that run Prolog are skipped"
    step format cargo fmt --all --check
    step clippy cargo clippy --quiet --workspace --all-targets -- -D warnings
    # Apart, so that the time limit of the tests does not count the compiler.
    step build cargo test --quiet --workspace --no-run
    # Without --no-fail-fast, a failure would hide those of the next files.
    step tests cargo test --quiet --workspace --no-fail-fast
fi
if wanted book && has typst "the book is not compiled"; then
    step book typst compile --ignore-system-fonts book/herbrand.typ /dev/null --format pdf
    step specimen typst compile --ignore-system-fonts book/specimen.typ /dev/null --format pdf
fi
if wanted docs; then
    step docs docs/check.sh
fi
if [ -n "${formal:-}" ]; then
    wait "$formal" || status=1
    cat "$formal_out"
fi
exit $status
