#!/bin/sh
# Runs every check, and prints only what fails. Usage: ./check.sh
cd "$(dirname "$0")" || exit 2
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

command -v swipl >/dev/null || echo "WARNING swipl is missing: the tests that run Prolog are skipped"
# The model of the kernel does not depend on the rest: it runs at the same time.
if command -v coqc >/dev/null; then
    formal_out=$(mktemp) && trap 'rm -f "$log" "$formal_out"' EXIT
    (log=$(mktemp); step formal formal/check.sh >"$formal_out"; rm -f "$log"; exit $status) &
    formal=$!
else
    echo "WARNING coqc is missing: the model of the kernel is not checked"
fi
step format cargo fmt --check
step clippy cargo clippy --quiet --all-targets -- -D warnings
# Without --no-fail-fast, a failure would hide those of the next files.
step tests cargo test --quiet --no-fail-fast
if command -v typst >/dev/null; then
    step book typst compile --ignore-system-fonts book/herbrand.typ /dev/null --format pdf
    step specimen typst compile --ignore-system-fonts book/specimen.typ /dev/null --format pdf
else
    echo "WARNING typst is missing: the book is not compiled"
fi
if [ -n "${formal:-}" ]; then
    wait "$formal" || status=1
    cat "$formal_out"
fi
exit $status
