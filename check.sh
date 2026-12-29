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
step format cargo fmt --check
step clippy cargo clippy --quiet --all-targets -- -D warnings
# Without --no-fail-fast, a failure would hide those of the next files.
step tests cargo test --quiet --no-fail-fast
exit $status
