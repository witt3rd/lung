#!/usr/bin/env bash
# Tier 1: the PR lander (scripts/land, Topology A) is RETIRED and stays retired (docs/decisions/0020-lander-without-lock.md, 0012). Lung lands direct to main through scripts/land-direct. scripts/list-tests.sh --since refuses a
# test script that disappears (a decision for the owner of the gate), so this file stays; what it guards now: the retired files are gone and do not come back (scripts/land, scripts/action-lander, the delta-evaluator workflow), and the
# spec of the PR lander's decisions (LungSpec.Lander, kept unwired) still conforms to its replay check: a small log of a certified landing is accepted by `lung-check --replay-land`, the same log with a wrong action is rejected.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
fail() { echo "tier1: land (retired): $*" >&2; exit 1; }
for f in scripts/land scripts/action-lander .github/workflows/delta-evaluator.yml; do [ ! -e "$f" ] && ran_case || fail "$f exists again (the PR lander is retired)"; done
check=$(pwd)/.lake/build/bin/lung-check; [ -x "$check" ] && ran_case || fail "lung-check is not built"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cat > "$T/good" <<'LOG'
{"event":"observe","sha":"m0"}
{"event":"submit","id":"a","base":"m0","head":"ah","diff":"ad","cert":{"base":"m0","diff":"ad","pass":true},"fix":false,"action":"land"}
{"event":"landed","sha":"m1","action":"release"}
LOG
"$check" --replay-land "$T/good" >"$T/out" 2>&1 && ran_case || fail "a log of a certified landing is rejected by the spec's replay: $(cat "$T/out")"
sed 's/"action":"land"/"action":"release"/' "$T/good" > "$T/bad"
if "$check" --replay-land "$T/bad" >/dev/null 2>&1; then fail "a log whose landing says release was accepted"; fi; ran_case
ran_done test_land
echo "land (retired): scripts/land, scripts/action-lander and the delta-evaluator workflow stay deleted; LungSpec.Lander's replay accepts a good log and rejects a mutated one: ok"
