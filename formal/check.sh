#!/bin/sh
# Checks the Coq model of the kernel. Needs coq 8.18 (`apt-get install coq`).
set -e
cd "$(dirname "$0")"
for f in Syntax Model Arith Kernel Eval Soundness Main Types Script Examples; do
    echo "$f"
    timeout 120 coqc -q "$f.v"
done
if grep -nE "Admitted|admit\.|Axiom|Parameter" ./*.v; then echo "not proved" && exit 1; fi
