#!/usr/bin/env bash
# Tier 1 runs every test under a private HOME (scripts/tier1.sh). mise must still find the installed toolchain there: with an empty HOME a `mise exec` downloads and installs Lean
# (22 tools, ~55 s on et, 20 tests at once), which made scripts/test_task.sh fail in parallel and pass alone on the CI runner (2026-11-05). Auto-install is turned OFF here, so a mise
# that cannot see the toolchain fails at once instead of installing it. Run outside Tier 1 (real HOME) it is the same check and passes.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
out=$(MISE_NOT_FOUND_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0 timeout 60 mise exec -- lean --print-prefix 2>&1) && ran_case || { echo "test_mise_home: mise does not find the Lean toolchain under HOME=$HOME: $out" >&2; exit 1; }
[ -x "$out/bin/lean" ] && ran_case || { echo "test_mise_home: 'mise exec -- lean --print-prefix' printed '$out', not a toolchain" >&2; exit 1; }
ran_done test_mise_home
echo "test_mise_home: ok (mise finds $out under HOME=$HOME)"
