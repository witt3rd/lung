#!/usr/bin/env bash
# Tier 1: the finish check (scripts/gate-finish.py, docs/decisions/0020-finish-check.md) on a scratch copy of this tree, with the real selector and test list and a stand-in `lake` (canned closure output;
# the build and the test runner record what they were asked). It must: pass a docs-only edit whose closure figures are the gate's and run no test; FAIL a doc that states a stale figure and name it;
# select by the diff (a Lean edit selects the tests that use the changed module); exclude from the JAIL the tests that need a writable scripts/ or .git or the real HOME (scripts/gate-finish-outside.txt) and run them OUTSIDE;
# say UNJUDGED, not FAIL, when it cannot judge (exit 0 in the jail, 3 outside); and fail a build failure.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
fail() { echo "tier1: gate-finish: $*" >&2; [ -f "${T:-/nonexistent}/out" ] && cat "$T/out" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/repo" "$T/bin"; git ls-files -co --exclude-standard -z | tar --null -T - -cf - | tar -xf - -C "$T/repo"
# stand-ins: `lake env lean --run ...` prints the canned closure gate output (or nothing: CLOSURE_OUT=none), `lake build ...` records itself and exits $BUILD_RC; the test runner records its arguments
cat > "$T/closure.out" <<'EOT'
closure gate: definitions reachable from main, by class
  spec: 1586
  handler: 332
  UNVERIFIED: 7
code mass (expression nodes):
  spec: 212644
  handler: 65583
  UNVERIFIED: 1860
EOT
cat > "$T/bin/lake" <<'EOT'
#!/usr/bin/env bash
case $1 in env) [ "${CLOSURE_OUT:-}" = none ] || cat "$T/closure.out";; build) echo "lake $*" >> "$T/calls"; exit "${BUILD_RC:-0}";; esac
EOT
chmod +x "$T/bin/lake"
printf '#!/usr/bin/env bash\necho "$*" >> "$T/tests-run"; exit "${TESTS_RC:-0}"\n' > "$T/repo/scripts/run-tests-parallel.sh"
git -C "$T/repo" init -q -b main; git -C "$T/repo" add -A; git -C "$T/repo" commit -qm base   # the stand-ins are part of the base: a change to the runner would select every test
chk() { # chk MODE: run the finish check in the scratch tree -> rc, output in $T/out
  rc=0; : > "$T/calls"; : > "$T/tests-run"
  (cd "$T/repo" && T=$T PATH="$T/bin:$PATH" python3 scripts/gate-finish.py "--$1") > "$T/out" 2>&1 || rc=$?
}
edit_doc() { git -C "$T/repo" checkout -q -- . ; printf '%s\n' "$1" >> "$T/repo/$D/HANDOFF.md"; }
D=docs; L=impl   # (the selector reads a literal path in this script as a dependency: a doc edit would select this test)
GOOD='Closure: 1586 spec definitions (about 212.6k mass), 332 handler definitions (about 65.6k mass, ratcheted at 73.9k; the 71.2k target is met), 7 UNVERIFIED definitions (about 1.9k mass).'
STALE='Closure: about 270 spec definitions (about 38k mass), about 390 handler definitions (about 125.3k mass, ratcheted; the 125.7k target is met).'

edit_doc "$GOOD"; chk jail
[ $rc = 0 ] && grep -q 'finish-check: PASS' "$T/out" && [ ! -s "$T/tests-run" ] && [ ! -s "$T/calls" ] && ran_case || fail "a docs-only edit with the gate's figures must pass with no test and no build (rc $rc)"
edit_doc "$STALE"; chk jail
[ $rc = 1 ] && grep -q "FAIL: .*$D/HANDOFF.md states '270 spec definitions'.*the gate has \[1586\]" "$T/out" && grep -q "'125.7k target'" "$T/out" && ran_case || fail "a stale closure figure must FAIL and name the figure and the gate's (rc $rc)"
edit_doc "$GOOD"; CLOSURE_OUT=none chk jail
[ $rc = 0 ] && grep -q 'UNJUDGED: .*no figures to read.*nothing to fix here' "$T/out" && ! grep -q 'FAIL' "$T/out" && ran_case || fail "no figures to read must be UNJUDGED (exit 0 in the jail), not a failure (rc $rc)"
CLOSURE_OUT=none chk outside
[ $rc = 3 ] && grep -q 'UNJUDGED' "$T/out" && ran_case || fail "outside the jail UNJUDGED must be exit 3 (rc $rc)"
git -C "$T/repo" checkout -q -- .; chk jail
[ $rc = 0 ] && grep -q 'PASS: nothing changed' "$T/out" && ran_case || fail "no change must pass trivially"
# a Lean edit: the build runs and the tests the diff selects; in the jail the outside-only ones are deferred, outside they run
git -C "$T/repo" checkout -q -- .; printf -- '-- touched\n' >> "$T/repo/$L/Lung/Breaker.lean"; chk jail
[ $rc = 0 ] && grep -q 'lake bui[l]d Lung LungSpec' "$T/calls" && grep -q 'scripts/test_breaker.sh' "$T/tests-run" && ran_case || fail "a Lean edit must build and run the selected tests in the jail (rc $rc)"
! grep -qE 'test_task.sh|test_select_tests.sh|test_mise_home.sh' "$T/tests-run" && grep -q 'deferred to the harness.*scripts/test_task.sh' "$T/out" && grep -q 'PASS in the jail; the harness runs' "$T/out" && ran_case || fail "the outside-only tests must not run in the jail and must be named as deferred"
! grep -q 'scripts/test_cli.sh' <(cd "$T/repo" && python3 scripts/select-tests.py --files $D/HANDOFF.md --tests scripts/test_cli.sh) && ran_case || fail "the stand-in is wrong: a docs file selected a Lean test"
chk outside
[ $rc = 0 ] && grep -q 'scripts/test_task.sh' "$T/tests-run" && grep -q 'scripts/test_breaker.sh' "$T/tests-run" && ! grep -q deferred "$T/out" && ran_case || fail "outside the jail nothing is excluded (rc $rc)"
BUILD_RC=1 chk jail
[ $rc = 1 ] && grep -q 'FAIL: the build failed' "$T/out" && [ ! -s "$T/tests-run" ] && ran_case || fail "a failed build must FAIL and run no test (rc $rc)"
TESTS_RC=1 chk jail
[ $rc = 1 ] && grep -q 'FAIL: selected tests failed' "$T/out" && ran_case || fail "a failing selected test must FAIL (rc $rc)"
ran_done test_gate_finish
echo "tier1: gate-finish: ok"
