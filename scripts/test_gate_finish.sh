#!/usr/bin/env bash
# Tier 1: the finish check (scripts/gate-finish.py, docs/decisions/0020-finish-check.md) on a scratch copy of this tree, with the real selector and test list and a stand-in `lake` (canned closure output;
# the build and the test runner record what they were asked). It must: pass a docs-only edit whose closure figures are the gate's and run no test; FAIL a doc that states a stale figure and name it;
# select by the diff (a Lean edit selects the tests that use the changed module); run NO test in the JAIL (they run once, OUTSIDE, after the finish; LUNG_FINISH_JAIL_TESTS=1 is the old split with scripts/gate-finish-outside.txt);
# say UNJUDGED, not FAIL, when it cannot judge (exit 0 in the jail, 3 outside); and fail a build failure.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
fail() { echo "tier1: gate-finish: $*" >&2; [ -f "${T:-/nonexistent}/out" ] && cat "$T/out" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/repo" "$T/bin"; git ls-files -co --exclude-standard -z | tar --null --ignore-failed-read -T - -cf - | tar -xf - -C "$T/repo"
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
# the stand-in runner records its arguments (in the scratch tree it ran in) and prints the runner's `FAIL scripts/test_X.sh` line for a test whose marker file exists there: red/X in the base commit (a failure the
# base has too), newred/X made by the change (a failure it brings); it exits $TESTS_RC when no marker fired (a failure with no recognisable line)
cat > "$T/repo/scripts/run-tests-parallel.sh" <<'EOT'
#!/usr/bin/env bash
echo "$(basename "$PWD"): $*" >> "$T/tests-run"; rc=${TESTS_RC:-0}
for t in "$@"; do n=${t##*/}; n=${n%.sh}; if [ ! -f "$t" ]; then echo "FAIL $t: no such script" >&2; rc=1; elif [ -z "${NOMARK:-}" ] && { [ -e "red/$n" ] || [ -e "newred/$n" ]; }; then echo "FAIL $t: exit 1 after 1 s" >&2; rc=1; fi; done
exit "$rc"
EOT
chmod +x "$T/repo/scripts/run-tests-parallel.sh"; mkdir -p "$T/repo/red"; : > "$T/repo/red/test_core"   # test_core is red on the base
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
# a Lean edit: the jail builds (the agent can fix a warning at once) and runs NO test; the tests run ONCE, outside, after the finish (the verdict that counts)
git -C "$T/repo" checkout -q -- .; printf -- '-- touched\n' >> "$T/repo/$L/Lung/Breaker.lean"; chk jail
[ $rc = 0 ] && grep -q 'lake bui[l]d Lung LungSpec' "$T/calls" && [ ! -s "$T/tests-run" ] && grep -q 'left to the harness, which runs them once after the finish.*scripts/test_breaker.sh' "$T/out" && grep -q 'PASS in the jail; the harness runs' "$T/out" && ran_case || fail "a Lean edit must build in the jail, run no test there and name the tests left to the harness (rc $rc)"
! grep -q 'scripts/test_cli.sh' <(cd "$T/repo" && python3 scripts/select-tests.py --files $D/HANDOFF.md --tests scripts/test_cli.sh) && ran_case || fail "the stand-in is wrong: a docs file selected a Lean test"
TESTS_RC=1 chk jail
[ $rc = 0 ] && [ ! -s "$T/tests-run" ] && ran_case || fail "a failing test cannot fail the jail run, which runs none (rc $rc)"
chk outside
[ $rc = 0 ] && grep -q 'scripts/test_task.sh' "$T/tests-run" && grep -q 'scripts/test_breaker.sh' "$T/tests-run" && ! grep -q 'left to the harness' "$T/out" && [ "$(grep -c test_breaker "$T/tests-run")" = 1 ] && ran_case || fail "outside the jail every selected test runs, once (rc $rc)"
# LUNG_FINISH_JAIL_TESTS=1: the old split, kept as a switch: the jail runs the tests it can judge and defers the outside-only ones
LUNG_FINISH_JAIL_TESTS=1 chk jail
[ $rc = 0 ] && grep -q 'scripts/test_breaker.sh' "$T/tests-run" && ! grep -qE 'test_task.sh|test_select_tests.sh|test_mise_home.sh' "$T/tests-run" && grep -q 'scripts/test_task.sh' "$T/out" && ran_case || fail "the old split switch must run the judgeable tests in the jail and defer the outside-only ones (rc $rc)"
# INHERITED RED (slice 1): a failed test is re-run ONCE on the base (a clean clone of HEAD), only the failed ones; the failures must be a subset of the base's, by name
git -C "$T/repo" checkout -q -- .; git -C "$T/repo" clean -fdq; printf -- '-- touched\n' >> "$T/repo/$L/Lung/Breaker.lean"; chk outside
[ $rc = 0 ] && grep -q 'scripts/test_core.sh' "$T/tests-run" && grep -q 'PASS; done, with inherited red (the base fails them too): scripts/test_core.sh$' "$T/out" && ran_case || fail "a test red on the base too must be named as inherited, and the check must pass (rc $rc)"
line=$(grep '^  inh=' scripts/task); fco=$T/out; eval "${line%%   \#*}"   # the harness's own line that lifts the names into its verdict (scripts/task), run on the real output
[ "$inh" = "done, with inherited red (the base fails them too): scripts/test_core.sh" ] && grep -q 'verified: the finish check passed${inh:+; $inh}' scripts/task && ran_case || fail "scripts/task must carry the inherited names into its verdict (got '$inh')"
[ "$(wc -l < "$T/tests-run")" = 2 ] && [ "$(tail -1 "$T/tests-run")" = "base: scripts/test_core.sh" ] && [ "$(grep -c 'lake bui[l]d' "$T/calls")" = 2 ] && ran_case || fail "the base run must be ONE run of only the failed test, after the base is rebuilt (the diff touches Lean): $(tail -c 300 "$T/tests-run")"
mkdir -p "$T/repo/newred"; : > "$T/repo/newred/test_breaker"; chk outside
[ $rc = 1 ] && grep -q 'FAIL: selected tests failed.*new: scripts/test_breaker.sh' "$T/out" && ! grep -q 'new:.*test_core' "$T/out" && ! grep -q 'inherited red' "$T/out" && ran_case || fail "a failure the base does not have must FAIL the check, named as new, even beside an inherited one (rc $rc)"
rm -r "$T/repo/newred"; printf 'x\n' > "$T/repo/scripts/test_added.sh"; mkdir -p "$T/repo/newred"; : > "$T/repo/newred/test_added"; chk outside   # the change ADDS test_added, which fails: it is not on the base, so it is new
[ $rc = 1 ] && grep -q 'FAIL: selected tests failed.*new: scripts/test_added.sh' "$T/out" && ran_case || fail "a failing test the change adds is not on the base: its failure is new (rc $rc)"
rm -r "$T/repo/newred" "$T/repo/scripts/test_added.sh"; NOMARK=1 TESTS_RC=1 chk outside   # the runner fails and prints no test line: nothing to compare, nothing inherited
[ $rc = 1 ] && grep -q 'FAIL: selected tests failed' "$T/out" && ! grep -q inherited "$T/out" && [ "$(wc -l < "$T/tests-run")" = 1 ] && ran_case || fail "a failure with no recognisable test line is never inherited and the base is not run (rc $rc)"
BUILD_RC=1 chk jail
[ $rc = 1 ] && grep -q 'FAIL: the build failed' "$T/out" && [ ! -s "$T/tests-run" ] && ran_case || fail "a failed build must FAIL and run no test (rc $rc)"

ran_done test_gate_finish
echo "tier1: gate-finish: ok"
