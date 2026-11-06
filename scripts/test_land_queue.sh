#!/usr/bin/env bash
# Tier 1: the batch queue is RETIRED and stays retired (docs/decisions/0020-lander-without-lock.md). scripts/land-queue spooled commits behind the lander's lock; with no lock there is nothing to spool behind, so the script and its
# self-test's cases are deleted. This file stays because scripts/list-tests.sh --since refuses a test script that disappears (a decision for the owner of the gate, not a side effect of a deletion); what it guards now is that
# the queue does not come back: no scripts/land-queue, no spool directory or batch knob in the lander, no mention of it as a live tool in the scripts that ran it.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
fail() { echo "tier1: land-queue is retired: $*" >&2; exit 1; }
[ ! -e scripts/land-queue ] && ran_case || fail "scripts/land-queue exists again (decision 0020 deleted it with the lock)"
code=$(grep -v '^[[:space:]]*#' scripts/land-direct)
[[ "$code" != *land-queue* && "$code" != *LAND_BATCH* && "$code" != *--group* ]] && ran_case || fail "scripts/land-direct names the queue, its batch knob or --group again: $(grep -nE 'land-queue|LAND_BATCH|--group' <<<"$code")"
ran_done test_land_queue
echo "tier1: land-queue stays deleted: ok"
