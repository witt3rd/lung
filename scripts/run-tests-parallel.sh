#!/usr/bin/env bash
# Run independent test scripts in parallel (Tier 1 wall time = the longest script, not the sum). Usage: scripts/run-tests-parallel.sh SCRIPT... [--serial SCRIPT...]
# SERIAL GROUP: the scripts after `--serial` run one at a time, AFTER the parallel batch has finished (never alongside it or each other): the tests that exercise the lander (scripts/land,
# scripts/red-check, scripts/tier2-revert.sh) live there, a STOPGAP for a load flake in them (scripts/known-flaky.txt, entries are debt); a serial script is run, reported and flake-ruled like any other.
# Each script runs in its own TMPDIR (so its mktemp dirs cannot clash) with its output captured; a passing script prints one line, a failing
# one prints its whole log. The run FAILS if any script fails, is missing, or leaves no result (killed, or never started): a skipped script
# is a failure, never a pass; so is a script that exits 0 without a ran-evidence line (`ran: NAME: N cases`, N > 0; scripts/lib-ran.sh) or that reports SKIPPED. TEST_JOBS caps the parallelism (default: the core count). Scripts must bind port 0 (scripts/mock-serve.sh).
# FLAKE RULE (agentic-delta-proofs: a flaky result invalidates the certificate): a script that FAILS is re-run ONCE, alone, after the others have
# finished. If it then passes the run is reported FLAKY, names the script, and still FAILS: the re-run is a diagnosis, never a way to a green run.
# A test that passes alone but fails here (or only on the CI runner) is a bug in the test: find it, never retry it or raise a timeout. Reproduce
# CI's 4 cores with `mise exec -- taskset -c 0-3 scripts/run-tests-parallel.sh $(scripts/list-tests.sh)`,
# and one script in a loop with `for i in $(seq 30); do taskset -c 0-3 bash scripts/test_X.sh || break; done` (docs/worktrees.md, "A test that fails only in CI").
# HEAVY-TEST SEMAPHORE: the scripts listed in scripts/heavy-tests.txt (each measured singly above ~2 GB peak, the lean --run ones at ~3.7 GB) hold one of HEAVY_SLOTS (default and maximum 2) slots while they run, so
# at most 2 of them are alive at once whatever TEST_JOBS says (16 at 3.7 GB broke the 12 GB rule); every other script is never delayed by it. A slot is an flock on a lock file in this run's own TMPDIR directory, held on a
# descriptor the script does not inherit: the OS releases it when the runner's job dies, fails, is killed or the run is aborted, so a lock cannot leak. The wait polls every free slot (no ordering, so no deadlock for any
# heavy count); the recorded secs start after the slot is taken, so a script's time is its run, not its wait. HEAVY_TESTS_FILE overrides the list (self-test only). Self-test: scripts/test_run_parallel.sh.
# Do not wait a fixed time; wait on the readiness signal. Do not `kill $!` of a backgrounded function or pipeline and assume the program in it died.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -uo pipefail
cd "$(dirname "$0")/.."
[ $# -gt 0 ] || { echo "run-tests-parallel: no scripts given" >&2; exit 1; }
[ -z "$(printf '%s\n' "$@" | sort | uniq -d)" ] || { echo "run-tests-parallel: a script is listed twice" >&2; exit 1; }
par=(); ser=(); grp=par   # the scripts before --serial run in parallel, those after it one at a time once the batch is done
for a in "$@"; do case $a in --serial) grp=ser;; *) if [ $grp = par ]; then par+=("$a"); else ser+=("$a"); fi;; esac; done
all=("${par[@]}" "${ser[@]}"); [ ${#all[@]} -gt 0 ] || { echo "run-tests-parallel: no scripts given" >&2; exit 1; }
set -- "${all[@]}"
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
export out
heavy_file=${HEAVY_TESTS_FILE:-scripts/heavy-tests.txt}; HEAVY_SLOTS=${HEAVY_SLOTS:-2}
[[ $HEAVY_SLOTS =~ ^[12]$ ]] || { echo "run-tests-parallel: HEAVY_SLOTS must be 1 or 2 (the 12 GB rule: never more than 2 heavy tests at once), got '$HEAVY_SLOTS'" >&2; exit 1; }
[ -f "$heavy_file" ] || { echo "run-tests-parallel: no heavy-test list $heavy_file" >&2; exit 1; }
# one entry per line: SCRIPT [WEIGHT], the path as given on the command line, WEIGHT the slots it holds (1 default; "all" = every slot: it runs alone among the heavy tests)
heavy=""; heavyw=""
while read -r h w extra; do
  case $h in ""|"#"*) continue;; esac
  w=${w%%#*}; w=${w:-1}
  [ -z "${extra:-}" ] || [ "${extra:0:1}" = "#" ] || { echo "run-tests-parallel: $heavy_file: bad line for $h" >&2; exit 1; }
  [ "$w" != all ] || w=$HEAVY_SLOTS
  [[ $w =~ ^[12]$ ]] && [ "$w" -le "$HEAVY_SLOTS" ] || { echo "run-tests-parallel: $heavy_file: weight of $h must be 1, 2 or all and at most HEAVY_SLOTS" >&2; exit 1; }
  [ -f "$h" ] || { echo "run-tests-parallel: $heavy_file names $h, which does not exist (a renamed heavy test must be renamed there)" >&2; exit 1; }
  heavy="$heavy$h"$'\n'; heavyw="$heavyw$h $w"$'\n'
done < "$heavy_file"
export heavy heavyw HEAVY_SLOTS
# PRIVATE /tmp (scripts/tmp-leak-check.sh): where bwrap works each script runs with its own empty /tmp, its TMPDIR the directory below as /tmp/t; anything else left in that /tmp is a leak of THAT
# script (a write outside its TMPDIR), recorded in <name>.leaks and failed below. The run's own host-side /tmp entries (other processes') are not in it, so nothing needs an exemption.
[ -n "${LUNG_PRIVATE_TMP:-}" ] || ! scripts/tmp-leak-check.sh probe || : > "$out/.private"   # already inside a private /tmp (a test running this runner on fake scripts): no nesting
name() { echo "${1//\//_}"; }
exec_one() {  # exec_one SCRIPT TMPDIR LEAKDIR: the script's output on stdout/stderr, its exit code as ours
  if [ -f "$out/.private" ]; then scripts/tmp-leak-check.sh run "$3" "$2" bash "$1" < /dev/null; else TMPDIR="$2" bash "$1" < /dev/null; fi
}
heavy_acquire() {  # heavy_acquire WEIGHT: take WEIGHT free heavy slots (flock on the fds in $hfds, never inherited by the script). Admission is ONE AT A TIME (a blocking flock on heavy.gate.lock, held only while collecting
  # slots; a slot holder never needs the gate), so two waiting heavy tests cannot each hold part of what the other needs: no deadlock for any weights or heavy count
  local w=$1 i fd got=0 held=""; hfds=""
  exec {gfd}> "$out/heavy.gate.lock"; flock "$gfd"
  while [ $got -lt "$w" ]; do
    for ((i = 0; i < HEAVY_SLOTS && got < w; i++)); do
      case " $held " in *" $i "*) continue;; esac
      exec {fd}> "$out/heavy.$i.lock"
      if flock -n "$fd"; then held="$held $i"; hfds="$hfds $fd"; got=$((got + 1)); else exec {fd}>&-; fi
    done
    [ $got -ge "$w" ] || sleep 0.1
  done
  exec {gfd}>&-
}
run_one() {  # run_one SCRIPT: result files rc and secs only when the script ran to its end
  local n hfds= hw f gfd; n=$(name "$1"); mkdir "$out/$n.tmp" "$out/$n.leak"
  hw=$(printf '%s' "$heavyw" | awk -v s="$1" '$1 == s {print $2}'); [ -z "$hw" ] || heavy_acquire "$hw"
  local t0=$SECONDS
  # the script gets none of the slot descriptors (close each: the OS releases a slot when this job ends, however it ends)
  ( for f in $hfds; do eval "exec $f>&-"; done; exec_one "$1" "$out/$n.tmp" "$out/$n.leak" ) > "$out/$n.log" 2>&1; local rc=$?
  for f in $hfds; do eval "exec $f>&-"; done
  [ ! -f "$out/.private" ] || scripts/tmp-leak-check.sh leaks "$out/$n.leak" > "$out/$n.leaks"
  echo $(( SECONDS - t0 )) > "$out/$n.secs"; echo $rc > "$out/$n.rc"
}
export -f name exec_one heavy_acquire run_one
[ ${#par[@]} -eq 0 ] || printf '%s\0' "${par[@]}" | xargs -0 -n1 -P "${TEST_JOBS:-$(nproc)}" bash -c 'run_one "$0"'
for s in "${ser[@]}"; do run_one "$s"; done   # the serial group: one script at a time, after the parallel batch (xargs has returned)
ev=$(pwd)/scripts/ran-evidence.sh   # a script that exits 0 without `ran: NAME: N cases` (N > 0), or that reports SKIPPED, did not run its checks: a failure (docs/decisions/0016-ran-evidence.md)
bad=0; flaky=""
rerun_alone() {  # rerun_alone SCRIPT: the exit code of one more run, by itself (no other script running), in a fresh TMPDIR
  local n; n=$(name "$1"); mkdir "$out/$n.rerun.tmp" "$out/$n.rerun.leak"
  exec_one "$1" "$out/$n.rerun.tmp" "$out/$n.rerun.leak" > "$out/$n.rerun.log" 2>&1; echo $?
}
for s in "$@"; do
  n=$(name "$s")
  if [ ! -f "$s" ]; then echo "FAIL $s: no such script" >&2; bad=1
  elif [ ! -f "$out/$n.rc" ]; then echo "FAIL $s: no result (it was skipped, or died before it finished)" >&2; cat "$out/$n.log" 2>/dev/null >&2; bad=1
  elif [ "$(cat "$out/$n.rc")" != 0 ]; then
    rc2=$(rerun_alone "$s")
    if [ "$rc2" = 0 ]; then
      echo "FLAKY $s: exit $(cat "$out/$n.rc") in the parallel run, then passed when re-run alone: the result is not a certificate" >&2; cat "$out/$n.log" >&2
      flaky="$flaky $s"
    else echo "FAIL $s: exit $(cat "$out/$n.rc") after $(cat "$out/$n.secs") s (re-run alone: exit $rc2)" >&2; cat "$out/$n.log" >&2; fi
    bad=1
  elif ! "$ev" check "$s" "$out/$n.log" 2> "$out/$n.ev"; then echo "FAIL $s: exit 0 but no ran-evidence ($(tr '\n' ' ' < "$out/$n.ev"))" >&2; cat "$out/$n.log" >&2; bad=1
  else cat "$out/$n.ev" 2>/dev/null >&2; echo "ok   $s ($(cat "$out/$n.secs") s, $(awk '/^ran: [^:]+: [0-9]+ cases$/ {t += $3} END {print t + 0}' "$out/$n.log") cases)"
  fi
  if [ -s "$out/$n.leaks" ]; then echo "FAIL $s: it left entries in /tmp outside its TMPDIR (use mktemp -d and remove it):" >&2; sed 's/^/  /' "$out/$n.leaks" >&2; bad=1; fi
done
if [ $bad = 0 ]; then echo "run-tests-parallel: $# scripts passed"; echo "ran: tests: $(cat "$out"/*.log | awk '/^ran: [^:]+: [0-9]+ cases$/ {t += $3} END {print t + 0}') cases"   # the evidence of the whole batch
else echo "run-tests-parallel: FAILED${flaky:+ (flaky:$flaky)}" >&2; fi
# DURABLE TEST TIMES (docs/decisions/0025-proportional-tier1.md): the same per-script seconds, the ten slowest, appended to tier1.sh's own log, so a script that dominates
# stage 20 is visible after the lander has discarded the output above. The path is tier1.sh's `tier1_times`, exported because section 1d replaces HOME with a private one
# (standalone, the default is a log in this shell's HOME). A failed write is ignored: nothing here changes an exit code, an output line or the order of the run.
times_log=${tier1_times:-$HOME/.lung/tier1-times.log}; times_head=$(git rev-parse --short HEAD 2>/dev/null) || times_head=none
mkdir -p "$(dirname "$times_log")" 2>/dev/null &&
  { printf 'tests-times: %s head=%s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "${times_head:-none}"
    for s in "$@"; do awk -v n="$s" '{print "test-time: " $1 "s " n}' "$out/$(name "$s").secs" 2>/dev/null; done | LC_ALL=C sort -k2,2nr | head -n 10
  } >>"$times_log" 2>/dev/null || :
exit $bad
