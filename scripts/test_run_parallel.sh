#!/usr/bin/env bash
# Tier 1: scripts/run-tests-parallel.sh runs scripts concurrently, in separate temp dirs, and can fail: a failing script, a missing script, and a
# script the runner silently skipped, and a script that fails and then passes on a lone re-run (FLAKY) each fail the run and name the script; the failing script's log is printed; a clean run passes.
set -euo pipefail
cd "$(dirname "$0")/.."
run=$(pwd)/scripts/run-tests-parallel.sh
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: run-tests-parallel: $*" >&2; exit 1; }
mk() { printf '#!/usr/bin/env bash\n%s\n' "$2" > "$T/$1.sh"; }
# pa and pb rendezvous: each announces itself and waits for the other, so they can only both finish if they ran at the same time (no clock involved;
# the wait is bounded (30 s) only so that a serial runner fails instead of hanging)
export RDV="$T"
rdv='touch "$RDV/$ME"; for _ in $(seq "${RDV_TRIES:-600}"); do [ -e "$RDV/$OTHER" ] && break; sleep 0.05; done; [ -e "$RDV/$OTHER" ] || { echo "no rendezvous: $OTHER never ran alongside $ME" >&2; exit 8; }'
mk pa 'ME=pa; OTHER=pb; '"$rdv"
mk pb 'ME=pb; OTHER=pa; '"$rdv"
mk ok1 'echo hi-from-ok1'
mk ok2 'd=$(mktemp -d); case "$d" in "$TMPDIR"/*) ;; *) echo "mktemp left TMPDIR: $d" >&2; exit 9;; esac'   # its mktemp lands in its own TMPDIR
mk bad 'echo boom-from-bad >&2; exit 3'
mk skipme 'echo never-runs'
# an xargs that silently drops the script named skipme (a runner that loses a script): the runner must notice there is no result for it
mkdir "$T/bin"; real=$(command -v xargs)
printf '#!/usr/bin/env bash\ntr "\\0" "\\n" | grep -v skipme | tr "\\n" "\\0" | %s "$@"\n' "$real" > "$T/bin/xargs"; chmod +x "$T/bin/xargs"
# 1. two scripts that each wait for the other to start pass only if the runner runs them in parallel
"$run" "$T/pa.sh" "$T/pb.sh" > "$T/out" 2>&1 || fail "two scripts that must overlap did not run in parallel: $(cat "$T/out")"
# 1a. a clean run passes and reports both
"$run" "$T/ok1.sh" "$T/ok2.sh" > "$T/out" 2>&1 || fail "a clean run failed: $(cat "$T/out")"
grep -q 'ok   .*ok1.sh' "$T/out" && grep -q 'ok   .*ok2.sh' "$T/out" && grep -q '2 scripts passed' "$T/out" || fail "the clean run did not report both: $(cat "$T/out")"
# 1b. negative: with one job at a time the same two scripts cannot rendezvous, so a serial runner fails
rm -f "$T/pa" "$T/pb"
if RDV_TRIES=10 TEST_JOBS=1 "$run" "$T/pa.sh" "$T/pb.sh" > "$T/out" 2>&1; then fail "a serial run passed the overlap check"; fi
# 2. a failing script fails the run, is named, and its log is printed; the others still ran
if "$run" "$T/ok1.sh" "$T/bad.sh" > "$T/out" 2>&1; then fail "a failing script passed"; fi
grep -q 'FAIL .*bad.sh: exit 3' "$T/out" && grep -q 'boom-from-bad' "$T/out" && grep -q 'ok   .*ok1.sh' "$T/out" || fail "a failing script is not reported with its log: $(cat "$T/out")"
# 3. a missing script fails the run
if "$run" "$T/ok1.sh" "$T/nothere.sh" > "$T/out" 2>&1; then fail "a missing script passed"; fi
grep -q 'FAIL .*nothere.sh: no such script' "$T/out" || fail "a missing script is not named: $(cat "$T/out")"
# 4. a script that is silently skipped (no result recorded) fails the run
if PATH="$T/bin:$PATH" "$run" "$T/ok1.sh" "$T/skipme.sh" > "$T/out" 2>&1; then fail "a silently skipped script passed"; fi
grep -q 'FAIL .*skipme.sh: no result' "$T/out" || fail "a silently skipped script is not reported: $(cat "$T/out")"
# 4b. FLAKE RULE: a script that fails the first time and passes the second still fails the run, and is named FLAKY (not merely FAIL); a script that
# fails both times is FAIL; a script that passes the first time is not re-run (it would count its runs)
mk flaky 'if [ -e "$FLAKE_MARK" ]; then echo second-run-ok; exit 0; fi; touch "$FLAKE_MARK"; echo first-run-boom >&2; exit 5'
mk counted 'echo x >> "$COUNT_FILE"'
export FLAKE_MARK="$T/flake.mark" COUNT_FILE="$T/count"
if "$run" "$T/ok1.sh" "$T/flaky.sh" > "$T/out" 2>&1; then fail "a script that failed once and passed on the re-run made the run pass: $(cat "$T/out")"; fi
grep -q 'FLAKY .*flaky.sh' "$T/out" && grep -q 'FAILED (flaky: .*flaky.sh)' "$T/out" && grep -q 'first-run-boom' "$T/out" && grep -q 'ok   .*ok1.sh' "$T/out" || fail "a flaky script is not named FLAKY with its log: $(cat "$T/out")"
grep -q 'FAIL .*bad.sh' "$T/out" && fail "the flaky run named an innocent script"
if "$run" "$T/ok1.sh" "$T/bad.sh" > "$T/out" 2>&1; then fail "a script failing twice passed"; fi
grep -q 'FAIL .*bad.sh: exit 3' "$T/out" && ! grep -q FLAKY "$T/out" || fail "a script that fails twice is not a plain FAIL: $(cat "$T/out")"
"$run" "$T/counted.sh" > "$T/out" 2>&1 || fail "a clean script failed: $(cat "$T/out")"
[ "$(wc -l < "$T/count")" = 1 ] || fail "a passing script was run more than once"
# 5. a script listed twice and an empty list are refused
if "$run" "$T/ok1.sh" "$T/ok1.sh" >/dev/null 2>&1; then fail "a duplicate was accepted"; fi
if "$run" >/dev/null 2>&1; then fail "an empty list passed"; fi
# 6. the SERIAL group (after --serial): runs one at a time AFTER the parallel batch. sa and sb rendezvous like pa and pb, so they can only pass alongside each other: in the serial group they must FAIL;
# `slowp` (parallel) finishes by touching pdone, and `after` (serial) fails unless pdone is already there; a serial script that fails and then passes alone is FLAKY, a failing one a plain FAIL
rm -f "$T/pa" "$T/pb"; mk slowp 'sleep 1; touch "$RDV/pdone"'; mk after '[ -e "$RDV/pdone" ] || { echo "the serial script ran before the parallel batch finished" >&2; exit 7; }'
"$run" "$T/ok1.sh" "$T/slowp.sh" --serial "$T/after.sh" > "$T/out" 2>&1 || fail "a serial script did not run after the parallel batch: $(cat "$T/out")"
grep -q 'ok   .*after.sh' "$T/out" && grep -q '3 scripts passed' "$T/out" || fail "the serial script is not reported: $(cat "$T/out")"
rm -f "$T/pa" "$T/pb"; if RDV_TRIES=10 "$run" --serial "$T/pa.sh" "$T/pb.sh" > "$T/out" 2>&1; then fail "two serial scripts ran alongside each other"; fi
grep -q 'no rendezvous' "$T/out" || fail "the serial rendezvous failure is not reported: $(cat "$T/out")"
rm -f "$FLAKE_MARK"; if "$run" "$T/ok1.sh" --serial "$T/flaky.sh" > "$T/out" 2>&1; then fail "a serial script that failed once and passed on the re-run made the run pass"; fi
grep -q 'FLAKY .*flaky.sh' "$T/out" && grep -q 'FAILED (flaky: .*flaky.sh)' "$T/out" || fail "a flaky serial script is not named FLAKY: $(cat "$T/out")"
if "$run" "$T/ok1.sh" --serial "$T/bad.sh" > "$T/out" 2>&1; then fail "a failing serial script passed"; fi
grep -q 'FAIL .*bad.sh: exit 3' "$T/out" || fail "a failing serial script is not reported: $(cat "$T/out")"
if "$run" --serial "$T/ok1.sh" "$T/ok1.sh" >/dev/null 2>&1; then fail "a duplicate in the serial group was accepted"; fi
echo "run-tests-parallel: parallel, isolated, and fails on a failing, flaky, missing or silently skipped script: ok"
