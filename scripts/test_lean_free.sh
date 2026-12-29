#!/usr/bin/env bash
# Binary diet P0 (Gate): verifies that ClosureGate's --lean-free-selftest passes
# (positive: Lung.ProtectedExe, negative: Lung.Check) and that the Lean-free
# executable roots (Lung.Skeleton, Lung.ProtectedExe, Lung.JudgeReportExe, Lung.TelemetryExe,
# Lung.WorkExe, Lung.ServeExe, Lung.DispatchExe, Lung.QueueExe, Lung.CoreMain) have no Lean.* or
# LungSpec.JsonBridge in their transitive import closure.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-lean-free.XXXXXX")
trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: lean-free: $1" >&2; exit 1; }

# 1. Ensure ClosureGate imports (LungSpec, Lung) are built for the active Lean toolchain, then run self-test
# Share the build lock with test_flag_check.sh through every large import,
# including the negative control. Failure to lock must fail the suite itself.
exec 9>.lake/test-build.lock
flock 9
lake build LungSpec Lung >/dev/null
lake env lean --run scripts/ClosureGate.lean --lean-free-selftest > "$T/selftest.out" 2>&1 || {
  cat "$T/selftest.out" >&2
  fail "ClosureGate --lean-free-selftest failed"
}
grep -q 'lean-free selftest ok' "$T/selftest.out" && ran_case || fail "unexpected --lean-free-selftest output: $(cat "$T/selftest.out")"

# 2. Lean-free executable roots (ensure all checked roots are freshly built for the active Lean toolchain)
ROOTS=(Lung.Skeleton Lung.ProtectedExe Lung.JudgeReportExe Lung.TelemetryExe Lung.WorkExe Lung.ServeExe Lung.DispatchExe Lung.QueueExe Lung.CoreMain)
lake build "${ROOTS[@]}" >/dev/null
lake env lean --run scripts/ClosureGate.lean --lean-free "${ROOTS[@]}" > "$T/roots.out" 2>&1 || {
  cat "$T/roots.out" >&2
  fail "ClosureGate --lean-free ${ROOTS[*]} failed"
}
for r in "${ROOTS[@]}"; do
  grep -q "lean-free ok: $r" "$T/roots.out" && ran_case || fail "missing ok line for $r"
done

# 3. Negative check: a known Lean-importing root must fail with exit != 0
must_fail "lean-free rejects Lung.Check" lake env lean --run scripts/ClosureGate.lean --lean-free Lung.Check
grep -q 'lean-free FAIL (Lung.Check)' <<<"$MUST_FAIL_ERR" && ran_case || fail "missing FAIL line for Lung.Check: $MUST_FAIL_ERR"

ran_done test_lean_free
echo "lean-free gate: selftest, ${ROOTS[*]}, and negative check: ok"
