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
# CI's 4 cores with `mise exec -- taskset -c 0-3 scripts/run-tests-parallel.sh $(grep -o '^par scripts/[a-z_]*\.sh' scripts/tier1.sh | cut -d' ' -f2)`,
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
name() { echo "${1//\//_}"; }
run_one() {  # run_one SCRIPT: result files rc and secs only when the script ran to its end
  local n; n=$(name "$1"); mkdir "$out/$n.tmp"
  local t0=$SECONDS
  TMPDIR="$out/$n.tmp" bash "$1" > "$out/$n.log" 2>&1 < /dev/null; local rc=$?
  echo $(( SECONDS - t0 )) > "$out/$n.secs"; echo $rc > "$out/$n.rc"
}
export -f name run_one
[ ${#par[@]} -eq 0 ] || printf '%s\0' "${par[@]}" | xargs -0 -n1 -P "${TEST_JOBS:-$(nproc)}" bash -c 'run_one "$0"'
for s in "${ser[@]}"; do run_one "$s"; done   # the serial group: one script at a time, after the parallel batch (xargs has returned)
bad=0; flaky=""
rerun_alone() {  # rerun_alone SCRIPT: the exit code of one more run, by itself (no other script running), in a fresh TMPDIR
  local n; n=$(name "$1"); mkdir "$out/$n.rerun.tmp"
  TMPDIR="$out/$n.rerun.tmp" bash "$1" > "$out/$n.rerun.log" 2>&1 < /dev/null; echo $?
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
done
[ $bad = 0 ] && echo "run-tests-parallel: $# scripts passed" || echo "run-tests-parallel: FAILED${flaky:+ (flaky:$flaky)}" >&2
exit $bad
