#!/usr/bin/env bash
# Binary diet P0 (Gate): verifies that ClosureGate's --lean-free-selftest passes
# (positive: Lung.ProtectedExe, negative: Lung.CoreMain) and that the Lean-free
# executable roots (Lung.Skeleton, Lung.ProtectedExe) have no Lean.* or
# LungSpec.JsonBridge in their transitive import closure.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-lean-free.XXXXXX")
trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: lean-free: $1" >&2; exit 1; }

# 1. Self-test (positive: Lung.ProtectedExe; negative: Lung.CoreMain)
lake env lean --run scripts/ClosureGate.lean --lean-free-selftest > "$T/selftest.out" 2>&1 || {
  cat "$T/selftest.out" >&2
  fail "ClosureGate --lean-free-selftest failed"
}
grep -q 'lean-free selftest ok' "$T/selftest.out" && ran_case || fail "unexpected --lean-free-selftest output: $(cat "$T/selftest.out")"

# 2. Lean-free executable roots: Lung.Skeleton and Lung.ProtectedExe
lake env lean --run scripts/ClosureGate.lean --lean-free Lung.Skeleton Lung.ProtectedExe > "$T/roots.out" 2>&1 || {
  cat "$T/roots.out" >&2
  fail "ClosureGate --lean-free Lung.Skeleton Lung.ProtectedExe failed"
}
grep -q 'lean-free ok: Lung.Skeleton' "$T/roots.out" && ran_case || fail "missing ok line for Lung.Skeleton"
grep -q 'lean-free ok: Lung.ProtectedExe' "$T/roots.out" && ran_case || fail "missing ok line for Lung.ProtectedExe"

# 3. Negative check: a known Lean-importing root must fail with exit != 0
must_fail "lean-free rejects Lung.CoreMain" lake env lean --run scripts/ClosureGate.lean --lean-free Lung.CoreMain
grep -q 'lean-free FAIL (Lung.CoreMain)' <<<"$MUST_FAIL_ERR" && ran_case || fail "missing FAIL line for Lung.CoreMain: $MUST_FAIL_ERR"

ran_done test_lean_free
echo "lean-free gate: selftest, Lung.Skeleton, Lung.ProtectedExe, and negative check: ok"
