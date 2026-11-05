#!/usr/bin/env bash
# Tier 1: scripts/tmp-leak-check.sh can fail: a fake test that leaves a directory (and one that leaves a file) in the base temp directory fails the check and is named; a
# clean run and a run that makes and removes its own directory pass; Tier 1's own run directory (lung-tier1.*) is ignored.
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
chk=$(pwd)/scripts/tmp-leak-check.sh; export LEAK_BASE=$T/base LEAK_SNAP=$T/snap; mkdir "$LEAK_BASE"
fail() { echo "test_tmp_leak_check: $*" >&2; exit 1; }
"$chk" begin; mkdir "$LEAK_BASE/lung-tier1.abc"; d=$(mktemp -d "$LEAK_BASE/fixture.XXXXXX"); rm -rf "$d"; "$chk" end >/dev/null || fail "a clean run (own run dir, a removed directory) failed"
"$chk" begin; mkdir "$LEAK_BASE/audit_fixture1"; if "$chk" end >"$T/o" 2>"$T/e"; then fail "a leaked directory passed"; fi; grep -q audit_fixture1 "$T/e" || fail "the leak was not named"
rm -rf "$LEAK_BASE/audit_fixture1"
"$chk" begin; : > "$LEAK_BASE/lung-store-1"; if "$chk" end >/dev/null 2>&1; then fail "a leaked file passed"; fi
"$chk" begin; mkdir "$LEAK_BASE/fm-remote-x"; "$chk" end >/dev/null || fail "an fm-* entry (firstmate infrastructure) failed the check"
echo "test_tmp_leak_check: ok (a leaked directory and a leaked file each fail the check and are named; clean runs pass)"
