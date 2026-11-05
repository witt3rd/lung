#!/usr/bin/env bash
# Run independent test scripts in parallel (Tier 1 wall time = the longest script, not the sum). Usage: scripts/run-tests-parallel.sh SCRIPT... [--serial SCRIPT...]
# SERIAL GROUP: the scripts after `--serial` run one at a time, AFTER the parallel batch has finished (never alongside it or each other): the tests that exercise the lander (scripts/land,
# scripts/red-check, scripts/tier2-revert.sh) live there, a STOPGAP for a load flake in them (scripts/known-flaky.txt, entries are debt); a serial script is run, reported and flake-ruled like any other.
# Each script runs in its own TMPDIR (so its mktemp dirs cannot clash) with its output captured; a passing script prints one line, a failing
# one prints its whole log. The run FAILS if any script fails, is missing, or leaves no result (killed, or never started): a skipped script
# is a failure, never a pass. TEST_JOBS caps the parallelism (default: the core count). Scripts must bind port 0 (scripts/mock-serve.sh).
# FLAKE RULE (agentic-delta-proofs: a flaky result invalidates the certificate): a script that FAILS is re-run ONCE, alone, after the others have
# finished. If it then passes the run is reported FLAKY, names the script, and still FAILS: the re-run is a diagnosis, never a way to a green run.
# A test that passes alone but fails here (or only on the CI runner) is a bug in the test: find it, never retry it or raise a timeout. Reproduce
# CI's 4 cores with `mise exec -- taskset -c 0-3 scripts/run-tests-parallel.sh $(scripts/list-tests.sh)`,
# and one script in a loop with `for i in $(seq 30); do taskset -c 0-3 bash scripts/test_X.sh || break; done` (docs/worktrees.md, "A test that fails only in CI").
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
# PRIVATE /tmp (scripts/tmp-leak-check.sh): where bwrap works each script runs with its own empty /tmp, its TMPDIR the directory below as /tmp/t; anything else left in that /tmp is a leak of THAT
# script (a write outside its TMPDIR), recorded in <name>.leaks and failed below. The run's own host-side /tmp entries (other processes') are not in it, so nothing needs an exemption.
[ -n "${LUNG_PRIVATE_TMP:-}" ] || ! scripts/tmp-leak-check.sh probe || : > "$out/.private"   # already inside a private /tmp (a test running this runner on fake scripts): no nesting
name() { echo "${1//\//_}"; }
exec_one() {  # exec_one SCRIPT TMPDIR LEAKDIR: the script's output on stdout/stderr, its exit code as ours
  if [ -f "$out/.private" ]; then scripts/tmp-leak-check.sh run "$3" "$2" bash "$1" < /dev/null; else TMPDIR="$2" bash "$1" < /dev/null; fi
}
run_one() {  # run_one SCRIPT: result files rc and secs only when the script ran to its end
  local n; n=$(name "$1"); mkdir "$out/$n.tmp" "$out/$n.leak"
  local t0=$SECONDS
  exec_one "$1" "$out/$n.tmp" "$out/$n.leak" > "$out/$n.log" 2>&1; local rc=$?
  [ ! -f "$out/.private" ] || scripts/tmp-leak-check.sh leaks "$out/$n.leak" > "$out/$n.leaks"
  echo $(( SECONDS - t0 )) > "$out/$n.secs"; echo $rc > "$out/$n.rc"
}
export -f name exec_one run_one
[ ${#par[@]} -eq 0 ] || printf '%s\0' "${par[@]}" | xargs -0 -n1 -P "${TEST_JOBS:-$(nproc)}" bash -c 'run_one "$0"'
for s in "${ser[@]}"; do run_one "$s"; done   # the serial group: one script at a time, after the parallel batch (xargs has returned)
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
  else echo "ok   $s ($(cat "$out/$n.secs") s)"
  fi
  if [ -s "$out/$n.leaks" ]; then echo "FAIL $s: it left entries in /tmp outside its TMPDIR (use mktemp -d and remove it):" >&2; sed 's/^/  /' "$out/$n.leaks" >&2; bad=1; fi
done
[ $bad = 0 ] && echo "run-tests-parallel: $# scripts passed" || echo "run-tests-parallel: FAILED${flaky:+ (flaky:$flaky)}" >&2
exit $bad
