#!/usr/bin/env bash
# The ledger's "proved" must mean proved about code the binary runs (owner ruling). Offline; runs the ledger gate and reads docs/proof-ledger.md.
#  - every claim row has a "reached by lung-agent" value, generated from the closure gate's reach data
#  - a claim whose cited theorems are all model-only is demoted to partial, never proved
#  - the spend cap says it bounds ISSUED CALLS; observer / peer / follow-up rules say "not live"
#  - the gate's reach agrees with the closure gate's, and a bridge that does not bridge is refused
set -euo pipefail
cd "$(dirname "$0")/.."
L=docs/proof-ledger.md
fail() { echo "test_ledger_reach: FAIL: $*" >&2; exit 1; }
row() { grep -F "| \`$1\` |" "$L" || fail "no row for $1"; }

out=$(lake env lean --run scripts/LedgerGate.lean 2>&1) || fail "the ledger gate failed: $out"
grep -q '| reached by lung-agent |' "$L" || fail "no 'reached by lung-agent' column"
grep -q 'reached by lung-agent:' "$L" || fail "no reached share in the summary"

# 1. model-only claims are not proved
for s in duplicate-delivery-is-idempotent an-observer-cannot-prompt; do
  row "$s" | grep '| partial |' >/dev/null || fail "$s is still counted as proved; all its theorems are about models the binary never runs"
done
# 1b. three-roles was the demoted example until the binary's depth guard was proved (LungSpec.RoleGuard.admit_iff_depth_rule): it keeps a reached theorem now
row three-roles | grep '\*\*proved\*\*' >/dev/null || fail "three-roles (admit_iff_depth_rule is about the guard the binary runs) was demoted"
# 2. no proved row is model-only
if grep -F '**proved**' "$L" | grep -F '| no |' >/dev/null; then fail "a proved claim has no theorem about code the binary runs"; fi
# 3. a claim with a reached theorem keeps its status
row delegation-is-a-ladder | grep '\*\*proved\*\*' >/dev/null || fail "delegation-is-a-ladder (reached) was demoted"

# 4. wording: the spend cap bounds issued calls, and the channel rules are not live
row a-spend-cap-stops-and-says-why | grep 'ISSUED CALLS' >/dev/null || fail "spend cap row does not say it bounds issued calls"
row a-spend-cap-stops-and-says-why | grep 'budget + 1' >/dev/null || fail "spend cap row does not say cap = budget + 1"
for s in an-observer-cannot-prompt a-steer-is-an-inbox-item escalation-goes-up-one-level; do
  row "$s" | grep 'not live' >/dev/null || fail "$s does not say 'proved of the machine, not live'"
done
grep -q 'ISSUED CALLS' docs/limits.md || fail "docs/limits.md does not say the cap bounds issued calls"

# 5. the baseline matches the re-based counts (proved may only rise from here)
p=$(sed -n 's/^\*\*\([0-9]*\) proved.*/\1/p' "$L")
[ "$(sed -n 's/^proved //p' scripts/ledger-baseline.txt)" = "$p" ] || fail "ledger-baseline.txt is not re-based to $p proved"

# 6. the gate's reach is the closure gate's: same count of spec definitions reachable from main
mine=$(printf '%s\n' "$out" | sed -n 's/^ledger: reach: \([0-9]*\) spec definitions.*/\1/p')
theirs=$(lake env lean --run scripts/ClosureGate.lean | sed -n 's/^  spec: //p' | sed -n 1p)
[ -n "$mine" ] && [ "$mine" = "$theirs" ] || fail "reach differs: ledger gate '$mine', closure gate '$theirs'"

# 6b. F2: the aux filter (the closed set of kinds the gates do not count) is one text in both gates, so they cannot disagree on what is hidden;
# the block must be non-empty, must not hide by underscore alone, and a perturbed copy must be detected
blk() { sed -n '/^-- BEGIN GATE-AUX/,/^-- END GATE-AUX/p' "$1"; }
[ "$(blk scripts/ClosureGate.lean | wc -l)" -gt 10 ] || fail "ClosureGate.lean has no GATE-AUX block"
[ "$(blk scripts/ClosureGate.lean)" = "$(blk scripts/LedgerGate.lean)" ] || fail "the GATE-AUX block differs between ClosureGate.lean and LedgerGate.lean"
[ "$(blk scripts/ClosureGate.lean | grep -c 'isInternal' || true)" = 0 ] || fail "the aux filter hides by an internal (underscore) name component again"
[ "$(blk scripts/ClosureGate.lean | sed 's/_sunfold/_x/')" != "$(blk scripts/LedgerGate.lean)" ] || fail "the aux-agreement check cannot fail"

# 7. a bridge that does not mention what it bridges is refused (the gate can fail here)
bb=$(mktemp); trap 'rm -f "$bb"' EXIT
printf 'LungSpec.System.turnCore LungSpec.mask_clean LungSpec.System.hostTurn\n' > "$bb"
if lake env lean --run scripts/LedgerGate.lean --bridges "$bb" >/dev/null 2>&1; then fail "a bogus bridge was accepted"; fi
lake env lean --run scripts/LedgerGate.lean >/dev/null
echo "test_ledger_reach: ok"
