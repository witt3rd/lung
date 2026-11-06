#!/usr/bin/env bash
# Tier 1: the red-main gate of the landers (scripts/red-check) and its known-flaky rerun are RETIRED and stay retired (docs/decisions/0020-lander-without-lock.md): landing reads no CI and a red main does not stop it; a Tier 1 that fails
# only with failures the bare base also has lands as inherited red. scripts/list-tests.sh --since refuses a test script that disappears, so this file stays and guards the deletion: no scripts/red-check, the list of known-flaky tests
# (kept only because scripts/tier1.sh cannot lose its lint line through the gate-diff check) has no entry, and the lander does not read CI.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
fail() { echo "tier1: known-flaky (retired): $*" >&2; exit 1; }
[ ! -e scripts/red-check ] && ran_case || fail "scripts/red-check exists again (decision 0020 deleted it)"
n=$(grep -Evc '^(#|[[:space:]]*$)' scripts/known-flaky.txt || true); [ "$n" = 0 ] && ran_case || fail "scripts/known-flaky.txt has $n entr(ies): nothing reads the list any more, a flake is fixed, not listed"
code=$(grep -v '^[[:space:]]*#' scripts/land-direct); [[ "$code" != *red-check* && "$code" != *"gh "* && "$code" != *RED_* ]] && ran_case || fail "scripts/land-direct reads CI or calls red-check again: $(grep -nE 'red-check|gh |RED_' <<<"$code")"
ran_done test_known_flaky
echo "known-flaky (retired): red-check stays deleted, the list stays empty, the lander reads no CI: ok"
