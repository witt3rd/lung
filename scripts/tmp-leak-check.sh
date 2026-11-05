#!/usr/bin/env bash
# Tier 1: the tests must not leak into /tmp (a past run left tens of thousands of directories there and exhausted its inodes). Each test script runs under its OWN private /tmp
# (scripts/run-tests-parallel.sh): a bwrap bind mount (the jail the python executor already needs) of a fresh directory over /tmp, with that test's private TMPDIR (/tmp/t, the
# directory the runner gave it) the only place a test may write. Only the test's own process tree can write into that /tmp, so whatever is in it besides t afterwards is, by
# construction, a write that test made outside its TMPDIR (a hard-coded /tmp path, a stray mktemp -p /tmp). What other processes put on the host's /tmp (firstmate's fm-*, a scout's
# scratch) is not visible in it: there is no exemption list and no flake class. The runner fails the test and names the leak. Self-test: scripts/test_tmp_leak_check.sh.
#   begin | end      Tier 1's two plain steps: `begin` checks the sandbox works (no usable bwrap: a warning, and with CI set a failure), `end` states the verdict
#   probe            exit 0 when bwrap can build the private /tmp here
#   run LEAK T CMD.. run CMD with LEAK bind-mounted over /tmp and the directory T at /tmp/t (TMPDIR=/tmp/t); both exist and are the caller's
#   leaks LEAK       print, sorted, every entry of LEAK except t (the test's TMPDIR)
set -euo pipefail
export LC_ALL=C
# Tier 1's own run directory (the first component of the caller's TMPDIR under /tmp, lung-tier1.*; its HOME is in it): the tests may write there, as they always could, so it is visible at its own path
runroot() { case "${TMPDIR:-}" in /tmp/?*) local r=${TMPDIR#/tmp/}; echo "${r%%/*}";; esac; }   # hermetic-ok: the shared /tmp is what is being fenced
# ...and so is the first component of the caller's cwd when the checkout itself lives in /tmp (Tier 2's e2e runs a nested Tier 1 in /tmp/lung-e2e.*/...: without it the cwd vanishes under the
# bind and every test script is "No such file or directory", exit 127; found 2026-11-05 on the CI runner)
cwdroot() { case "$PWD" in /tmp/?*) local r=${PWD#/tmp/}; echo "${r%%/*}";; esac; }   # hermetic-ok: the shared /tmp is what is being fenced
mode() { echo "${TMPDIR:?tmp-leak-check: TMPDIR unset}/tmp-leak.mode"; }
case "${1:-}" in
  probe) bwrap --dev-bind / / true 2>/dev/null;;
  run) [ $# -ge 4 ] || { echo "usage: tmp-leak-check.sh run LEAK T CMD..." >&2; exit 2; }
       leak=$2 t=$3; shift 3; keep=(); run=$(runroot); [ -z "$run" ] || [ "$run" = t ] || keep=(--bind "/tmp/$run" "/tmp/$run")   # hermetic-ok: the private /tmp is the point
       cr=$(cwdroot); [ -z "$cr" ] || [ "$cr" = "$run" ] || [ "$cr" = t ] || keep+=(--bind "/tmp/$cr" "/tmp/$cr")   # hermetic-ok: likewise
       exec env TMPDIR=/tmp/t LUNG_PRIVATE_TMP=1 bwrap --dev-bind / / --bind "$leak" /tmp --bind "$t" /tmp/t "${keep[@]}" --die-with-parent "$@";;  # hermetic-ok: likewise
  leaks) [ $# -eq 2 ] || { echo "usage: tmp-leak-check.sh leaks LEAK" >&2; exit 2; }
         find "$2" -mindepth 1 -maxdepth 1 -not -name t -not -name "$(runroot)" -not -name "$(cwdroot)" -printf '%f\n' | sort;;
  begin) if "$0" probe; then echo private > "$(mode)"
         else [ -z "${CI:-}" ] || { echo "tmp-leak-check: bwrap cannot build a private /tmp on this CI runner" >&2; exit 1; }
              echo "tmp-leak-check: WARNING: no usable bwrap: the tests run on the shared /tmp and are not checked for leaks" >&2; echo none > "$(mode)"; fi;;
  end) if [ "$(cat "$(mode)")" = private ]; then echo "tmp-leak-check: ok (each test ran under its own private /tmp and left nothing outside its TMPDIR)"
       else echo "tmp-leak-check: SKIPPED (no private /tmp on this machine: bwrap unusable)"; fi;;
  *) echo "usage: tmp-leak-check.sh begin|end|probe|run LEAK T CMD...|leaks LEAK" >&2; exit 2;;
esac
