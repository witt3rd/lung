#!/usr/bin/env bash
# Tier 1: the differential test of decision 0016 slice W2. The old tick's pre-check (scripts/chief-run) and `lung-agent wake` (the spec's LungSpec.Wake) are run over a seeded corpus
# of ledgers (file and gh), chief records, resolutions, caps and gates (liveness states, a held runner lock, the off switch) in the same scratch world, and must give the same outcome and
# the same words. The two drifts of 2026-11-05 (d6d4d37, d2e4ee2) are cases, and the same corpus run against the old script with each drift put back must differ (the test can fail).
# Pinned, expected differences (the old Python is the wrong side, or the new side fails closed): see KNOWN in scripts/wake_diff.py. No model, no network, no spend.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
BIN=${1:-$PWD/.lake/build/bin/lung-agent}
[ -x "$BIN" ] || { echo "tier1: wake-diff: no binary at $BIN" >&2; exit 1; }
out=$(python3 scripts/wake_diff.py "$BIN" "$PWD/scripts/chief-run" --cases "${WAKE_DIFF_CASES:-60}" --mutants 2>&1) || { printf '%s\n' "$out" >&2; echo "tier1: wake-diff: FAILED" >&2; exit 1; }
printf '%s\n' "$out" | tail -4
n=$(sed -n 's/^wake-diff: \([0-9][0-9]*\) of \([0-9][0-9]*\) cases agree$/\1/p' <<<"$out")
[ -n "$n" ] || { echo "tier1: wake-diff: no case count in the output" >&2; exit 1; }
for _ in $(seq "$n"); do ran_case; done          # each agreeing case, the pinned known differences and the gate scenarios; the mutants below each had to differ
grep -q "mutant .no cap.*cases differ" <<<"$out" && ran_case
grep -q "mutant .cap counts the record.*cases differ" <<<"$out" && ran_case
echo "tier1: wake-diff: ok"
ran_done test_wake_diff
