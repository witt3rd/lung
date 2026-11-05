#!/usr/bin/env bash
# Tier 1: scripts/run-tests-parallel.sh runs scripts concurrently, in separate temp dirs, and can fail: a failing script, a missing script, and a
# script the runner silently skipped, and a script that fails and then passes on a lone re-run (FLAKY) each fail the run and name the script; the failing script's log is printed; a clean run passes.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
run=$(pwd)/scripts/run-tests-parallel.sh
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: run-tests-parallel: $*" >&2; exit 1; }
mk() { printf '#!/usr/bin/env bash\n%s\necho "ran: %s: 1 cases"\n' "$2" "$1" > "$T/$1.sh"; }   # a fixture that passes carries its ran-evidence line (a script without one fails the runner: scripts/test_ran_evidence.sh)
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
"$run" "$T/pa.sh" "$T/pb.sh" > "$T/out" 2>&1 && ran_case || fail "two scripts that must overlap did not run in parallel: $(cat "$T/out")"
# 1a. a clean run passes and reports both
"$run" "$T/ok1.sh" "$T/ok2.sh" > "$T/out" 2>&1 && ran_case || fail "a clean run failed: $(cat "$T/out")"
grep -q 'ok   .*ok1.sh' "$T/out" && grep -q 'ok   .*ok2.sh' "$T/out" && grep -q '2 scripts passed' "$T/out" && ran_case || fail "the clean run did not report both: $(cat "$T/out")"
# 1b. negative: with one job at a time the same two scripts cannot rendezvous, so a serial runner fails
rm -f "$T/pa" "$T/pb"
if RDV_TRIES=10 TEST_JOBS=1 "$run" "$T/pa.sh" "$T/pb.sh" > "$T/out" 2>&1; then fail "a serial run passed the overlap check"; fi
# 2. a failing script fails the run, is named, and its log is printed; the others still ran
if "$run" "$T/ok1.sh" "$T/bad.sh" > "$T/out" 2>&1; then fail "a failing script passed"; fi
grep -q 'FAIL .*bad.sh: exit 3' "$T/out" && grep -q 'boom-from-bad' "$T/out" && grep -q 'ok   .*ok1.sh' "$T/out" && ran_case || fail "a failing script is not reported with its log: $(cat "$T/out")"
# 3. a missing script fails the run
if "$run" "$T/ok1.sh" "$T/nothere.sh" > "$T/out" 2>&1; then fail "a missing script passed"; fi
grep -q 'FAIL .*nothere.sh: no such script' "$T/out" && ran_case || fail "a missing script is not named: $(cat "$T/out")"
# 4. a script that is silently skipped (no result recorded) fails the run
if PATH="$T/bin:$PATH" "$run" "$T/ok1.sh" "$T/skipme.sh" > "$T/out" 2>&1; then fail "a silently skipped script passed"; fi
grep -q 'FAIL .*skipme.sh: no result' "$T/out" && ran_case || fail "a silently skipped script is not reported: $(cat "$T/out")"
# 4b. FLAKE RULE: a script that fails the first time and passes the second still fails the run, and is named FLAKY (not merely FAIL); a script that
# fails both times is FAIL; a script that passes the first time is not re-run (it would count its runs)
mk flaky 'if [ -e "$FLAKE_MARK" ]; then echo second-run-ok; exit 0; fi; touch "$FLAKE_MARK"; echo first-run-boom >&2; exit 5'
mk counted 'echo x >> "$COUNT_FILE"'
export FLAKE_MARK="$T/flake.mark" COUNT_FILE="$T/count"
if "$run" "$T/ok1.sh" "$T/flaky.sh" > "$T/out" 2>&1; then fail "a script that failed once and passed on the re-run made the run pass: $(cat "$T/out")"; fi
grep -q 'FLAKY .*flaky.sh' "$T/out" && grep -q 'FAILED (flaky: .*flaky.sh)' "$T/out" && grep -q 'first-run-boom' "$T/out" && grep -q 'ok   .*ok1.sh' "$T/out" && ran_case || fail "a flaky script is not named FLAKY with its log: $(cat "$T/out")"
grep -q 'FAIL .*bad.sh' "$T/out" && fail "the flaky run named an innocent script"
if "$run" "$T/ok1.sh" "$T/bad.sh" > "$T/out" 2>&1; then fail "a script failing twice passed"; fi
grep -q 'FAIL .*bad.sh: exit 3' "$T/out" && ! grep -q FLAKY "$T/out" && ran_case || fail "a script that fails twice is not a plain FAIL: $(cat "$T/out")"
"$run" "$T/counted.sh" > "$T/out" 2>&1 && ran_case || fail "a clean script failed: $(cat "$T/out")"
[ "$(wc -l < "$T/count")" = 1 ] && ran_case || fail "a passing script was run more than once"
# 5. a script listed twice and an empty list are refused
if "$run" "$T/ok1.sh" "$T/ok1.sh" >/dev/null 2>&1; then fail "a duplicate was accepted"; fi
if "$run" >/dev/null 2>&1; then fail "an empty list passed"; fi
# 6. the SERIAL group (after --serial): runs one at a time AFTER the parallel batch. sa and sb rendezvous like pa and pb, so they can only pass alongside each other: in the serial group they must FAIL;
# `slowp` (parallel) finishes by touching pdone, and `after` (serial) fails unless pdone is already there; a serial script that fails and then passes alone is FLAKY, a failing one a plain FAIL
rm -f "$T/pa" "$T/pb"; mk slowp 'sleep 1; touch "$RDV/pdone"'; mk after '[ -e "$RDV/pdone" ] || { echo "the serial script ran before the parallel batch finished" >&2; exit 7; }'
"$run" "$T/ok1.sh" "$T/slowp.sh" --serial "$T/after.sh" > "$T/out" 2>&1 && ran_case || fail "a serial script did not run after the parallel batch: $(cat "$T/out")"
grep -q 'ok   .*after.sh' "$T/out" && grep -q '3 scripts passed' "$T/out" && ran_case || fail "the serial script is not reported: $(cat "$T/out")"
rm -f "$T/pa" "$T/pb"; if RDV_TRIES=10 "$run" --serial "$T/pa.sh" "$T/pb.sh" > "$T/out" 2>&1; then fail "two serial scripts ran alongside each other"; fi
grep -q 'no rendezvous' "$T/out" && ran_case || fail "the serial rendezvous failure is not reported: $(cat "$T/out")"
rm -f "$FLAKE_MARK"; if "$run" "$T/ok1.sh" --serial "$T/flaky.sh" > "$T/out" 2>&1; then fail "a serial script that failed once and passed on the re-run made the run pass"; fi
grep -q 'FLAKY .*flaky.sh' "$T/out" && grep -q 'FAILED (flaky: .*flaky.sh)' "$T/out" && ran_case || fail "a flaky serial script is not named FLAKY: $(cat "$T/out")"
if "$run" "$T/ok1.sh" --serial "$T/bad.sh" > "$T/out" 2>&1; then fail "a failing serial script passed"; fi
grep -q 'FAIL .*bad.sh: exit 3' "$T/out" && ran_case || fail "a failing serial script is not reported: $(cat "$T/out")"
if "$run" --serial "$T/ok1.sh" "$T/ok1.sh" >/dev/null 2>&1; then fail "a duplicate in the serial group was accepted"; fi
# 7. HEAVY-TEST SEMAPHORE (scripts/heavy-tests.txt, HEAVY_TESTS_FILE here): at most 2 listed scripts alive at once, however many jobs; a non-heavy script is never delayed by it; the slot is released on failure; the real list is sane.
# Each heavy script registers itself (mkdir), records how many are registered, holds for a moment, and unregisters; `lightw` is non-heavy and passes only if it ran while BOTH slots were taken (so a
# semaphore that made it wait for a free slot would fail it, bounded), `hbad*` fail while holding a slot (the next ones must still run: no leaked lock).
export HV="$T/hv"; mkdir -p "$HV"
for i in 1 2 3 4 5; do mk "h$i" 'mkdir "$HV/live.'$i'"; ls "$HV" | grep -c "^live\." >> "$HV/counts"; sleep 1; rmdir "$HV/live.'$i'"'; done
mk lightw 'for _ in $(seq 100); do [ "$(ls "$HV" | grep -c "^live\.")" = 2 ] && { echo "ran: lightw: 1 cases"; exit 0; }; sleep 0.1; done; echo "the light script never saw two heavy ones running: it was delayed" >&2; exit 4'
printf '%s\n' "$T/h1.sh" "$T/h2.sh" "$T/h3.sh" "$T/h4.sh" "$T/h5.sh" > "$T/heavy.txt"
HEAVY_TESTS_FILE="$T/heavy.txt" TEST_JOBS=16 "$run" "$T/h1.sh" "$T/h2.sh" "$T/h3.sh" "$T/h4.sh" "$T/h5.sh" "$T/lightw.sh" > "$T/out" 2>&1 && ran_case || fail "five heavy scripts and a light one failed: $(cat "$T/out")"
[ "$(wc -l < "$HV/counts")" = 5 ] && [ "$(sort -n "$HV/counts" | tail -1)" = 2 ] && ran_case || fail "the heavy semaphore did not cap at exactly 2 alive (counts: $(tr '\n' ' ' < "$HV/counts"))"
grep -q '6 scripts passed' "$T/out" && ran_case || fail "the heavy run did not report all six: $(cat "$T/out")"
# the same five with no list entry for them: all alive together (the negative of the above: the cap comes from the list, so the check above is not vacuous)
: > "$HV/counts"; : > "$T/noheavy.txt"
HEAVY_TESTS_FILE="$T/noheavy.txt" TEST_JOBS=16 "$run" "$T/h1.sh" "$T/h2.sh" "$T/h3.sh" "$T/h4.sh" "$T/h5.sh" > "$T/out" 2>&1 && ran_case || fail "the unlisted five failed: $(cat "$T/out")"
[ "$(sort -n "$HV/counts" | tail -1)" = 5 ] && ran_case || fail "unlisted scripts were capped: the heavy check is vacuous (counts: $(tr '\n' ' ' < "$HV/counts"))"
# a failing heavy script releases its slot: five failing heavy scripts (two slots) all run, are all reported FAIL, and the run ends (bounded)
for i in 1 2 3 4 5; do mk "hbad$i" 'exit 3'; done
printf '%s\n' "$T"/hbad[1-5].sh > "$T/heavybad.txt"
if HEAVY_TESTS_FILE="$T/heavybad.txt" TEST_JOBS=16 timeout 120 "$run" "$T"/hbad[1-5].sh > "$T/out" 2>&1; then fail "failing heavy scripts passed"; fi
[ "$(grep -c 'FAIL .*hbad[1-5].sh: exit 3' "$T/out")" = 5 ] && ran_case || fail "a failing heavy script leaked its slot or lost its exit code: $(cat "$T/out")"
# HEAVY_SLOTS above 2, a list naming a missing script, and a missing list are refused
if HEAVY_SLOTS=3 "$run" "$T/ok1.sh" >/dev/null 2>&1; then fail "HEAVY_SLOTS=3 was accepted"; fi
echo "$T/gone.sh" > "$T/stale.txt"; if HEAVY_TESTS_FILE="$T/stale.txt" "$run" "$T/ok1.sh" >/dev/null 2>&1; then fail "a heavy list naming a missing script was accepted"; fi
if HEAVY_TESTS_FILE="$T/none.txt" "$run" "$T/ok1.sh" >/dev/null 2>&1; then fail "a missing heavy list was accepted"; fi
# WEIGHTS: `hall` (weight all) runs alone among the heavy ones: it sees no other heavy script alive while it runs, and no heavy one starts while it runs (a registry count of 1 for it, and for every other one never above 2);
# two weight-all scripts and light ones mix without a deadlock; a forged weight (0, 3, text) and HEAVY_SLOTS=1 with weight 2 are refused
mk hall 'mkdir "$HV/live.all"; ls "$HV" | grep -c "^live\." >> "$HV/countall"; sleep 1; rmdir "$HV/live.all"'
mk hall2 'mkdir "$HV/live.all2"; ls "$HV" | grep -c "^live\." >> "$HV/countall"; sleep 1; rmdir "$HV/live.all2"'
printf '%s\n' "$T/h1.sh" "$T/h2.sh" "$T/h3.sh" "$T/hall.sh all" "$T/hall2.sh all # alone" > "$T/heavyw.txt"
: > "$HV/counts"; : > "$HV/countall"
HEAVY_TESTS_FILE="$T/heavyw.txt" TEST_JOBS=16 timeout 120 "$run" "$T/hall.sh" "$T/h1.sh" "$T/h2.sh" "$T/hall2.sh" "$T/h3.sh" > "$T/out" 2>&1 && ran_case || fail "weighted heavy run failed: $(cat "$T/out")"
[ "$(sort -n "$HV/countall" | uniq -c | tr -s ' ' | tr '\n' ';')" = " 2 1;" ] && ran_case || fail "a weight-all script ran alongside another heavy one (counts: $(tr '\n' ' ' < "$HV/countall"))"
[ "$(sort -n "$HV/counts" | tail -1)" -le 2 ] && ran_case || fail "weighted run exceeded 2 alive heavy"
for w in 0 3 abc -1; do echo "$T/ok1.sh $w" > "$T/forged.txt"; if HEAVY_TESTS_FILE="$T/forged.txt" "$run" "$T/ok1.sh" >/dev/null 2>&1; then fail "a forged weight '$w' was accepted"; fi; done
echo "$T/ok1.sh 2" > "$T/forged.txt"; if HEAVY_SLOTS=1 HEAVY_TESTS_FILE="$T/forged.txt" "$run" "$T/ok1.sh" >/dev/null 2>&1; then fail "weight 2 with one slot was accepted"; fi
# an aborted run leaks no lock: the runner is killed (SIGKILL, its own pid) while a weight-all script holds both slots; a second run with the same list starts at once (the locks live in the dead run's own directory: nothing to leak)
mk hslow 'sleep 30'; echo "$T/hslow.sh all" > "$T/slow.txt"
HEAVY_TESTS_FILE="$T/slow.txt" "$run" "$T/hslow.sh" > /dev/null 2>&1 & rp=$!; sleep 1; kill -9 "$rp"; wait "$rp" 2>/dev/null || true
HEAVY_TESTS_FILE="$T/slow.txt" timeout 20 "$run" "$T/ok1.sh" > "$T/out" 2>&1 && ran_case || fail "a run after an aborted one did not start: $(cat "$T/out")"
# the real list: relabel_attacks holds the whole cap, and it caps its own parallel runs
grep -qE '^scripts/test_relabel_attacks.sh +all\b' scripts/heavy-tests.txt && ran_case || fail "test_relabel_attacks is not weight all in scripts/heavy-tests.txt"
grep -q 'i < 4' scripts/test_relabel_attacks.sh && ran_case || fail "test_relabel_attacks no longer caps its own parallel runs at 4"
# the real list: every entry is a test script Tier 1 runs (list-tests.sh), so a rename or a typo cannot silently un-heavy a script; the four lean --run tests are in it
real=$(sed -e 's/#.*//' -e 's/[[:space:]]*$//' -e '/^$/d' scripts/heavy-tests.txt | awk '{print $1}'); alltests=$(scripts/list-tests.sh)
for h in $real; do grep -qxF "$h" <<<"$alltests" && ran_case || fail "scripts/heavy-tests.txt names $h, which is not a Tier 1 test script"; done
for h in scripts/test_gate_cache.sh scripts/test_ledger_reach.sh scripts/test_relabel_attacks.sh scripts/test_sealed_reach.sh; do grep -qxF "$h" <<<"$real" && ran_case || fail "$h (a full-Lean-environment test, ~3.7 GB) is not in scripts/heavy-tests.txt"; done
ran_done test_run_parallel
echo "run-tests-parallel: parallel, isolated, and fails on a failing, flaky, missing or silently skipped script, and caps the heavy tests at 2 alive: ok"
