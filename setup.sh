#!/bin/sh
# Says which tools are missing to work on Herbrand. Usage: ./setup.sh [--install]
# With --install, adds them (Debian or Ubuntu). The versions are those of the CI.
cd "$(dirname "$0")" || exit 2
case ${1:-} in '' | --install) ;; *) sed -n 2,3p "$0" && exit 2 ;; esac
install=${1:-}
ci=.github/workflows/ci.yml
version() { sed -n "s/^ *$1: *\"\{0,1\}\([^\" ]*\)\"\{0,1\}\$/\1/p" "$ci" | head -n 1; }
root() { if [ "$(id -u)" = 0 ]; then "$@"; else sudo "$@"; fi; }
package() { root apt-get update -qq && root apt-get install -qq --no-install-recommends "$1" >/dev/null; }
status=0

# tool NAME PURPOSE HINT COMMAND...
tool() {
    name=$1 purpose=$2 hint=$3 && shift 3
    if ! command -v "$name" >/dev/null && [ -n "$install" ]; then
        echo "adding  $name" && "$@"
    fi
    if command -v "$name" >/dev/null; then
        echo "ok      $name"
    else
        echo "MISSING $name: $purpose. $hint" && status=1
    fi
}

typst_release() (
    set -e
    dir=$(mktemp -d) && trap 'rm -rf "$dir"' EXIT
    name=typst-x86_64-unknown-linux-musl
    curl -sSfL -o "$dir/typst.tar.xz" \
        "https://github.com/typst/typst/releases/download/v$(version TYPST)/$name.tar.xz"
    echo "$(version TYPST_SHA256)  $dir/typst.tar.xz" | sha256sum -c >/dev/null
    tar xf "$dir/typst.tar.xz" -C "$dir"
    root install "$dir/$name/typst" /usr/local/bin/
)

by_hand() { echo "        not installed by this script"; }

tool cargo "needed for everything" "See https://rustup.rs; the CI uses $(version RUSTUP_TOOLCHAIN)" by_hand
tool swipl "runs the queries, and some tests" "apt-get install swi-prolog-nox" package swi-prolog-nox
tool typst "compiles the book" "Version $(version TYPST), from https://typst.app" typst_release
tool coqc "checks the model of the kernel in formal/" "apt-get install coq" package coq
[ $status = 0 ] && echo "Next: ./check.sh, then AGENTS.md says what to read."
exit $status
