#!/usr/bin/env bash
# Tier 1: the landing Action (scripts/action-lander, .github/workflows/delta-evaluator.yml) is RETIRED and stays retired (docs/decisions/0020-lander-without-lock.md). scripts/list-tests.sh --since refuses a test script that
# disappears, so this file stays and guards the deletion.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
fail() { echo "tier1: action-lander (retired): $*" >&2; exit 1; }
for f in scripts/action-lander .github/workflows/delta-evaluator.yml docs/ci/README.md; do [ ! -e "$f" ] && ran_case || fail "$f exists again"; done
ran_done test_action_lander
echo "action-lander (retired): stays deleted: ok"
