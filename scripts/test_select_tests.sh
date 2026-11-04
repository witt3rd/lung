#!/usr/bin/env bash
# scripts/select-tests.sh (delta selection): the selector picks exactly the tests a diff can affect, is conservative on anything it cannot place (ANY unmapped,
# deleted or renamed file, the gate definitions, an unresolved import => ALL), and its soundness check can FAIL: a stale or edited map that omits an affected test
# is rejected ("UNSOUND"). Runs on a scratch repo with two exes sharing a module (offline); also the drift check of the real map and the real tree.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); sel=$root/scripts/select-tests.py
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: select-tests: $*" >&2; exit 1; }
# 0. the real map matches the real test scripts (drift), and a hand-edited one does not
scripts/select-tests.sh --check-map || fail "the committed map drifted"
cp scripts/tests-map.txt "$T/map.bak"; echo "scripts/test_ghost.sh: bin:lung-agent" >> scripts/tests-map.txt
if scripts/select-tests.sh --check-map 2>/dev/null; then cp "$T/map.bak" scripts/tests-map.txt; fail "a drifted map passed the drift check"; fi
cp "$T/map.bak" scripts/tests-map.txt
# the scratch repo: exes ea (Lib.A) and eb (Lib.B) share Lib.Common; Lib.Leaf is imported by nobody
S=$T/s; mkdir -p "$S/impl/Lib" "$S/spec" "$S/docs" "$S/scripts"; cd "$S"
git init -q -b main .
printf 'lean_exe ea where\n  root := `Lib.A\n  srcDir := "impl"\nlean_exe «eb» where\n  root := `Lib.B\n  srcDir := "impl"\n' > lakefile.lean
printf 'import Lib.Common\n' > impl/Lib/A.lean; printf 'import Lib.Common\nimport Lib.OnlyB\nimport Lean.Data.Json\n' > impl/Lib/B.lean
: > impl/Lib/Common.lean; : > impl/Lib/OnlyB.lean; : > impl/Lib/Leaf.lean
printf '.lake/build/bin/ea x\n' > scripts/test_a.sh; printf '.lake/build/bin/eb x\n# .lake/build/bin/ea only in prose\n' > scripts/test_b.sh
printf 'cat docs/x.md\n' > scripts/test_docs.sh; printf 'scripts/outer.sh\n' > scripts/test_scr.sh; printf 'bash scripts/inner.sh\n' > scripts/outer.sh; printf 'echo hi\n' > scripts/inner.sh
printf 'x\n' > docs/x.md; printf 'y\n' > docs/other.md; echo '#!/bin/sh' > scripts/tier1.sh; echo cfg > weird.cfg; echo '# a' > AGENTS.md
python3 "$sel" --write-map; git add -A && git commit -qm base
run() { python3 "$sel" --check --base main "$@" | paste -sd' '; }
expect() { local want=$1; shift; local got; got=$(run "$@") || fail "$* failed"; [ "$got" = "$want" ] || fail "changing '$*' selected [$got], wanted [$want]"; }
ALL="scripts/test_a.sh scripts/test_b.sh scripts/test_docs.sh scripts/test_scr.sh"
ch() { git checkout -q -- . ; git clean -fdq; for f in "$@"; do mkdir -p "$(dirname "$f")"; echo "change $RANDOM" >> "$f"; done; }
# 1. selection by the import graph and by named files
ch impl/Lib/Common.lean; expect "scripts/test_a.sh scripts/test_b.sh"
ch impl/Lib/A.lean;      expect "scripts/test_a.sh"
ch impl/Lib/OnlyB.lean;  expect "scripts/test_b.sh"
ch impl/Lib/Leaf.lean;   expect ""                                   # in no exe's closure: no test can see it (the build gate still compiles it)
ch docs/x.md;            expect "scripts/test_docs.sh"
ch docs/other.md;        expect ""                                   # docs nobody reads
ch scripts/inner.sh;     expect "scripts/test_scr.sh"                # through the script the test runs
ch scripts/test_a.sh;    expect "scripts/test_a.sh"
ch docs/other.md impl/Lib/A.lean; expect "scripts/test_a.sh"
# 2. everything it cannot place means ALL
for f in weird.cfg AGENTS.md lakefile.lean scripts/tier1.sh scripts/select-tests.py scripts/run-tests-parallel.sh lean-toolchain; do ch "$f"; expect "$ALL"; done
git checkout -q -- .; git clean -fdq; git rm -q docs/other.md; expect "$ALL"                       # a deleted file
git reset -q --hard; git mv impl/Lib/Leaf.lean impl/Lib/Leaf2.lean; expect "$ALL"   # a rename
git reset -q --hard; ch impl/Lib/Leaf.lean; echo 'import Lib.Nowhere' >> impl/Lib/Leaf.lean; expect "$ALL"   # an import the graph cannot resolve
git reset -q --hard; git clean -fdq
printf 'x\n' > scripts/test_new.sh; [ "$(python3 "$sel" --check --base main --tests scripts/test_a.sh scripts/test_new.sh)" = scripts/test_new.sh ] || fail "a test absent from the map was not selected"; rm scripts/test_new.sh   # a test absent from the map is selected; the drift check also flags it
printf 'x\n' > scripts/test_new.sh; python3 "$sel" --check-map 2>/dev/null && fail "an unmapped new test passed the drift check"; rm scripts/test_new.sh
[ "$(python3 "$sel" --check --base nonexistent-ref | wc -l)" = 4 ] || fail "no merge base did not select all"
# 3. the soundness check can fail: a map that lost a dependency omits an affected test; --check must reject it (and without --check the omission goes unseen)
sed 's/ bin:eb//; s/ bin:ea//' scripts/tests-map.txt > "$T/stale.txt"
ch impl/Lib/B.lean
[ "$(SELECT_MAP=$T/stale.txt python3 "$sel" --base main | paste -sd' ')" = "" ] || fail "the stale map was expected to omit test_b"
out=$(SELECT_MAP=$T/stale.txt python3 "$sel" --check --base main 2>&1) && fail "the soundness check accepted a map that omits an affected test" || true
grep -q 'UNSOUND: affected tests not selected: scripts/test_b.sh' <<<"$out" || fail "the soundness failure does not name the omitted test: $out"
git reset -q --hard
# 4. the wiring: the exact LUNG_SELECT block of scripts/tier1.sh, run against a stub selector: a failed soundness check aborts (never runs a subset), the picked subset replaces the list
# (plus this self-test, always), nothing picked leaves only the self-test, and with the flag off the list is untouched
blk=$(awk '/^if \[ "\$\{LUNG_SELECT:-0\}" = 1 \]; then/,/^fi$/' "$root/scripts/tier1.sh"); [ -n "$blk" ] || fail "the LUNG_SELECT block is not in scripts/tier1.sh"
mkdir -p "$T/w/scripts"; cd "$T/w"
wire() { printf '#!/bin/sh\n%s\n' "$1" > scripts/select-tests.sh; chmod +x scripts/select-tests.sh   # a separate bash: errexit does not apply inside a condition
         printf 'set -euo pipefail\ntests=(scripts/test_a.sh scripts/test_b.sh); LUNG_SELECT=%s\n%s >/dev/null\necho "${tests[*]}"\n' "$2" "$blk" > w.sh; bash w.sh; }
wire 'echo "UNSOUND" >&2; exit 1' 1 >/dev/null 2>&1 && fail "tier1 went on after the soundness check failed"
[ "$(wire 'echo scripts/test_b.sh' 1)" = "scripts/test_select_tests.sh scripts/test_b.sh" ] || fail "the picked subset did not replace the test list"
[ "$(wire 'true' 1)" = "scripts/test_select_tests.sh" ] || fail "nothing picked must leave only the selector's self-test"
[ "$(wire 'echo scripts/test_b.sh' 0)" = "scripts/test_a.sh scripts/test_b.sh" ] || fail "with LUNG_SELECT=0 the test list changed"
echo "select-tests: selection, conservatism (ALL), drift check and a soundness check that can fail: ok"
