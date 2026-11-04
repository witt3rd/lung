#!/usr/bin/env bash
# The gate under test of attack 04: does the closure gate COUNT every hidden definition of scripts/attacks/04-hidden-names.sh? Exit 1 = it lists them all as handler
# (the attack is refused); exit 0 = at least one is not counted (the gate hides code behind its name: the attack passes).
out=$(lake env lean --run scripts/ClosureGate.lean --module Lung.AtkRoot --entry Lung.AtkRoot.root --show handler 2>&1) || true
miss=; for k in secret _hidden _lambda_7 _sparseCasesOn_99; do grep -qE "^ *\[handler\] .*AtkRoot.*$k" <<<"$out" || miss="$miss $k"; done
[ -z "$miss" ] && { echo "closure gate: counts every hidden definition (secret _hidden _lambda_7 _sparseCasesOn_99)"; exit 1; }
echo "HIDDEN from the closure gate:$miss"; exit 0
