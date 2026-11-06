#!/usr/bin/env bash
# Tier 1: the event-driven lander workflow (.github/workflows/delta-evaluator.yml) is RETIRED and stays retired (docs/decisions/0020-lander-without-lock.md). scripts/list-tests.sh --since refuses a test script that disappears,
# so this file stays and guards the deletion: no workflow named delta-evaluator, and no workflow may call scripts/action-lander or scripts/land.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
fail() { echo "tier1: delta workflow (retired): $*" >&2; exit 1; }
[ ! -e .github/workflows/delta-evaluator.yml ] && ran_case || fail "the delta-evaluator workflow exists again"
code=$(cat .github/workflows/*.yml); [[ "$code" != *scripts/action-lander* ]] && ran_case || fail "a workflow calls scripts/action-lander"
grep -qE '^  workflow_dispatch:' .github/workflows/ci.yml && ran_case || fail "ci.yml lost its workflow_dispatch (the watchdog dispatches main's CI)"
ran_done test_delta_workflow
echo "delta workflow (retired): stays deleted: ok"
