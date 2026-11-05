#!/usr/bin/env bash
# The ledger's "proved" must mean proved about code the binary runs (owner ruling). Offline; runs the ledger gate and reads docs/proof-ledger.md.
#  - every claim row has a "reached by lung-agent" value, generated from the closure gate's reach data
#  - a claim whose cited theorems are all model-only is demoted to partial, never proved
#  - the spend cap says it bounds ISSUED CALLS; observer / peer / follow-up rules say "not live"
#  - the gate's reach agrees with the closure gate's, and a bridge that does not bridge is refused
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
L=docs/proof-ledger.md
fail() { echo "test_ledger_reach: FAIL: $*" >&2; exit 1; }
row() { grep -F "| \`$1\` |" "$L" && ran_case || fail "no row for $1"; }

# Three independent Lean processes (~4-6 s each) run at the same time as the ledger gate's first run: the closure gate's measure (step 6), and the ledger gate run on a bogus bridge (step 7:
# it FAILS, and a failing run writes nothing: LedgerGate.lean writes docs/proof-ledger.md only when it passes). The two runs that DO write the ledger (the first and the last) stay in order,
# one at a time, with the greps between them. Each background result is read below (a missing one fails the test); only the pids started here are waited for or killed.
bb=$(mktemp); cl=$(mktemp); trap 'rm -f "$bb" "$cl"; kill ${p1:-} ${p2:-} 2>/dev/null || true' EXIT
printf 'LungSpec.System.turnCore LungSpec.mask_clean LungSpec.System.hostTurn\n' > "$bb"
lake env lean --run scripts/ClosureGate.lean > "$cl" 2>&1 & p1=$!
lake env lean --run scripts/LedgerGate.lean --bridges "$bb" >/dev/null 2>&1 & p2=$!
out=$(lake env lean --run scripts/LedgerGate.lean 2>&1) && ran_case || fail "the ledger gate failed: $out"
grep -q '| reached by lung-agent |' "$L" && ran_case || fail "no 'reached by lung-agent' column"
grep -q 'reached by lung-agent:' "$L" && ran_case || fail "no reached share in the summary"

# 1. model-only claims are not proved
for s in duplicate-delivery-is-idempotent an-observer-cannot-prompt; do
  row "$s" | grep '| partial |' >/dev/null && ran_case || fail "$s is still counted as proved; all its theorems are about models the binary never runs"
done
# 1b. three-roles was the demoted example until the binary's depth guard was proved (LungSpec.RoleGuard.admit_iff_depth_rule): it keeps a reached theorem now
row three-roles | grep '\*\*proved\*\*' >/dev/null && ran_case || fail "three-roles (admit_iff_depth_rule is about the guard the binary runs) was demoted"
# 2. no proved row is model-only
if grep -F '**proved**' "$L" | grep -F '| no |' >/dev/null; then fail "a proved claim has no theorem about code the binary runs"; fi
# 3. a claim with a reached theorem keeps its status
row delegation-is-a-ladder | grep '\*\*proved\*\*' >/dev/null && ran_case || fail "delegation-is-a-ladder (reached) was demoted"

# 4. wording: the spend cap bounds issued calls, and the channel rules are not live
row a-spend-cap-stops-and-says-why | grep 'ISSUED CALLS' >/dev/null && ran_case || fail "spend cap row does not say it bounds issued calls"
row a-spend-cap-stops-and-says-why | grep 'budget + 1' >/dev/null && ran_case || fail "spend cap row does not say cap = budget + 1"
for s in an-observer-cannot-prompt a-steer-is-an-inbox-item escalation-goes-up-one-level; do
  row "$s" | grep 'not live' >/dev/null && ran_case || fail "$s does not say 'proved of the machine, not live'"
done
grep -q 'ISSUED CALLS' docs/limits.md && ran_case || fail "docs/limits.md does not say the cap bounds issued calls"

# 5. the baseline matches the re-based counts (proved may only rise from here)
p=$(sed -n 's/^\*\*\([0-9]*\) proved.*/\1/p' "$L")
[ "$(sed -n 's/^proved //p' scripts/ledger-baseline.txt)" = "$p" ] && ran_case || fail "ledger-baseline.txt is not re-based to $p proved"

# 6. the gate's reach is the closure gate's: same count of spec definitions reachable from main
mine=$(printf '%s\n' "$out" | sed -n 's/^ledger: reach: \([0-9]*\) spec definitions.*/\1/p')
wait $p1 && ran_case || fail "the closure gate failed: $(cat "$cl")"; p1=
theirs=$(sed -n 's/^  spec: //p' "$cl" | sed -n 1p)
pinned=$(sed -n 's/^  (of which a verified pinned library.s: \([0-9]*\);.*/\1/p' "$cl" | sed -n 1p)   # decision 0015: a verified pinned library's definitions are counted as spec by the closure gate, not reached through LungSpec's theorems
[ -n "$pinned" ] && [ -n "$theirs" ] && ran_case || fail "the closure gate prints no pinned-library part of its spec count"
theirs=$((theirs - pinned))
[ -n "$mine" ] && [ "$mine" = "$theirs" ] && ran_case || fail "reach differs: ledger gate '$mine', closure gate '$theirs'"

# 6b. F2: the aux filter (the closed set of kinds the gates do not count) is one text in both gates, so they cannot disagree on what is hidden;
# the block must be non-empty, must not hide by underscore alone, and a perturbed copy must be detected
blk() { sed -n '/^-- BEGIN GATE-AUX/,/^-- END GATE-AUX/p' "$1"; }
[ "$(blk scripts/ClosureGate.lean | wc -l)" -gt 10 ] && ran_case || fail "ClosureGate.lean has no GATE-AUX block"
[ "$(blk scripts/ClosureGate.lean)" = "$(blk scripts/LedgerGate.lean)" ] && ran_case || fail "the GATE-AUX block differs between ClosureGate.lean and LedgerGate.lean"
[ "$(blk scripts/ClosureGate.lean | grep -c 'isInternal' || true)" = 0 ] && ran_case || fail "the aux filter hides by an internal (underscore) name component again"
[ "$(blk scripts/ClosureGate.lean | sed 's/_sunfold/_x/')" != "$(blk scripts/LedgerGate.lean)" ] && ran_case || fail "the aux-agreement check cannot fail"

# 7. a bridge that does not mention what it bridges is refused (the gate can fail here)
if wait $p2; then p2=; fail "a bogus bridge was accepted"; fi; p2=
lake env lean --run scripts/LedgerGate.lean >/dev/null
ran_done test_ledger_reach
echo "test_ledger_reach: ok"
