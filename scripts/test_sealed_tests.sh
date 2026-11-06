#!/usr/bin/env bash
# Tier 1: the SEALED tests (scripts/sealed-tests.txt, decision 0014 item 2) really run no Lean code, so that the selector may leave them out of a Lean slice. Each listed test runs, whole, in a copy of the
# tree where
#  - every Lean source (impl/ spec/ scripts/*.lean) and every C source of the substrate holds a line of poison: a test whose verdict depends on what Lean code SAYS fails;
#  - `lake`, `lean` and `leanc` on the PATH, and every executable in .lake/build/bin except the one the list allows (exe=NAME), are tripwires: running one is recorded and fails;
# and it must exit 0 with no tripwire fired. (A tool a test reaches through `mise exec` finds a poisoned tree and fails the test just the same.) The checker can FAIL: three stand-ins that run lake, run
# an executable, and read a Lean source (each is rejected here) and one that does none of them (accepted). This script is itself sealed: it names the lander tests but runs no Lean.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); fail() { echo "tier1: sealed-tests: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
exes="lung-agent lung-sim lung-footprint skeleton lung-check"
# mk_world DIR [EXE]: a poisoned copy of the tree with tripwires (DIR/tree, DIR/bin, DIR/trip.log); EXE is the one executable kept
mk_world() {
  local d=$1 keep=${2:-} f x
  mkdir -p "$d/tree" "$d/bin"; : > "$d/trip.log"
  git ls-files -co --exclude-standard -z | tar --null --ignore-failed-read -T - -cf - 2>/dev/null | tar -xf - -C "$d/tree"
  git ls-files -co --exclude-standard -z -- 'impl/*.lean' 'spec/*.lean' 'scripts/*.lean' 'substrate/*' | while IFS= read -r -d '' f; do
    printf 'POISON: this file is not source code (scripts/test_sealed_tests.sh): a sealed test must not depend on what it says\n' > "$d/tree/$f"; done
  # a NEW Lean or C file (a slice that adds a module): the sealed tests must not depend on the NAMES of the Lean sources either (a new file is poison too; its path joins every listing)
  for f in impl/Lung/ZzSealedProbe.lean spec/LungSpec/ZzSealedProbe.lean scripts/ZzSealedProbe.lean substrate/zz_sealed_probe.c; do
    printf 'POISON: this file is not source code (scripts/test_sealed_tests.sh): a sealed test must not depend on what it says\n' > "$d/tree/$f"; done
  ( cd "$d/tree"
    git init -q -b main . && git config core.hooksPath /dev/null && git add -A && git commit -q -m "poisoned tree"
    mkdir -p .lake/build/bin
    for x in $exes; do
      if [ "$x" = "$keep" ]; then [ -x "$root/.lake/build/bin/$x" ] && ran_case || { echo "tier1: sealed-tests: $x is not built" >&2; exit 1; }; ln -f "$root/.lake/build/bin/$x" ".lake/build/bin/$x" 2>/dev/null || cp --reflink=auto "$root/.lake/build/bin/$x" ".lake/build/bin/$x"
      else printf '#!/bin/sh\necho "tripwire: %s $*" >> "%s/trip.log"\nexit 97\n' "$x" "$d" > ".lake/build/bin/$x"; chmod +x ".lake/build/bin/$x"; fi
    done ) || exit 1
  for x in lake lean leanc; do printf '#!/bin/sh\necho "tripwire: %s $*" >> "%s/trip.log"\nexit 97\n' "$x" "$d" > "$d/bin/$x"; chmod +x "$d/bin/$x"; done
}
# verdict DIR CMD...: run CMD in DIR/tree with the tripwires first on the PATH: 0 = it passed and no tripwire fired
verdict() {
  local d=$1; shift; local rc=0
  ( cd "$d/tree" && PATH="$d/bin:$PATH" timeout 900 "$@" ) > "$d/out" 2>&1 || rc=$?
  [ "$rc" = 0 ] && [ ! -s "$d/trip.log" ]
}
# 0. the world is what it says: the Lean sources are poisoned and the Lean executables are tripwires (a poison that silently did not happen would seal everything)
mk_world "$T/probe"; read -r first < "$T/probe/tree/spec/LungSpec/Basic.lean"; case $first in POISON*) ;; *) fail "the poisoned world has an unpoisoned Lean source";; esac
if "$T/probe/tree/.lake/build/bin/lung-agent" >/dev/null 2>&1 || [ ! -s "$T/probe/trip.log" ]; then fail "a tripwire executable did not fire"; fi
: > "$T/probe/trip.log"; if PATH="$T/probe/bin:$PATH" lake --version >/dev/null 2>&1 || [ ! -s "$T/probe/trip.log" ]; then fail "the lake tripwire did not fire"; fi
# 1. the negative controls (cheap): the checker must reject a stand-in that runs Lean, an executable, or reads a Lean source, and accept one that does none
ctl() {   # NAME BODY: the stand-in's verdict in a poisoned world with every executable a tripwire
  mk_world "$T/ctl-$1"; printf '#!/usr/bin/env bash\nset -e\n%s\n' "$2" > "$T/ctl-$1/tree/scripts/test_ctl.sh"
  if verdict "$T/ctl-$1" bash scripts/test_ctl.sh; then echo ok; else echo rejected; fi
}
[ "$(ctl clean 'echo fine; test -f scripts/land-direct')" = ok ] && ran_case || fail "the clean stand-in was rejected: the checker rejects everything ($(cat "$T/ctl-clean/out"))"
[ "$(ctl lake 'lake build >/dev/null 2>&1 || true')" = rejected ] && ran_case || fail "a stand-in that runs lake (and hides its failure) passed: the tripwire cannot fire"
[ "$(ctl bin '.lake/build/bin/lung-agent --help >/dev/null 2>&1 || true')" = rejected ] && ran_case || fail "a stand-in that runs an executable (and hides its failure) passed: the tripwire cannot fire"
[ "$(ctl src 'read -r first < spec/LungSpec/Basic.lean; case $first in POISON*) exit 1;; esac')" = rejected ] && ran_case || fail "a stand-in that reads a Lean source passed: the poison cannot be seen"
# 2. the listed tests, in parallel (each in its own copy): every one must pass in its poisoned world
n=0; names=()
while read -r t rest; do
  case $t in ''|'#'*) continue;; esac
  [ "$t" != scripts/test_sealed_tests.sh ] || continue      # this script: it cannot run itself (it is the checker, and runs no Lean code of its own)
  [ -f "$t" ] && ran_case || fail "scripts/sealed-tests.txt names $t, which is not a file"
  keep=; for w in $rest; do case $w in exe=*) keep=${w#exe=};; esac; done
  name=${t##*/}; names+=("$name"); mk_world "$T/$name" "$keep"
  ( verdict "$T/$name" bash "$t" && echo 0 || echo 1 ) > "$T/$name.rc" & n=$((n + 1))
done < scripts/sealed-tests.txt
wait
[ "$n" -ge 4 ] && ran_case || fail "scripts/sealed-tests.txt lists only $n tests (expected the four lander-family tests)"
for name in "${names[@]}"; do
  [ "$(cat "$T/$name.rc")" = 0 ] || { tail -8 "$T/$name/out" >&2; cat "$T/$name/trip.log" >&2; fail "$name is not sealed: in a tree with poisoned Lean sources and tripwire Lean tools it fails (or fired a tripwire, above): remove it from scripts/sealed-tests.txt"; }
done
ran_done test_sealed_tests
echo "sealed-tests: $n sealed tests pass with every Lean source poisoned and every Lean tool and executable (but the one each is allowed) a tripwire; the checker rejects lake, an executable and a source read: ok"
