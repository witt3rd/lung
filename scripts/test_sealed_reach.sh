#!/usr/bin/env bash
# Tier 1: the Lean code a sealed test is allowed to depend on (scripts/sealed-tests.txt: the `mod:`/`only:` allowances of scripts/test_land.sh, which runs `lung-check --replay-land`) is checked against
# what that executable REALLY reaches (scripts/SealedReach.lean walks every definition `Lung.LanderCheck.replayFile` can run, like the closure gate): each must live in a declared module or the toolchain,
# none may be an @[extern] of ours. The check can fail: dropping any declared token, or declaring nothing, must be rejected. One Lean process (an environment is ~2 GB: four in parallel OOM-killed a capped Tier 1).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
fail() { echo "tier1: sealed-reach: $*" >&2; exit 1; }
out=$(lake env lean --run scripts/SealedReach.lean --selftest 2>&1) && ran_case || fail "the replay reaches Lean code that scripts/sealed-tests.txt does not declare, or the check cannot fail (a change there would not select scripts/test_land.sh): $out"
echo "$out"
ran_done test_sealed_reach
echo "sealed-reach: the replay runs only the declared Lean modules, no C substrate; a narrower declaration is rejected: ok"
