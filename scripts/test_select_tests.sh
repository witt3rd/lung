#!/usr/bin/env bash
# scripts/select-tests.sh (delta selection): the selector picks exactly the tests a diff can affect, is conservative on anything it cannot place (ANY unmapped,
# deleted or renamed file, the gate definitions, an unresolved import => ALL), and its soundness check can FAIL: a stale or edited map that omits an affected test
# is rejected ("UNSOUND"). Runs on a scratch repo with two exes sharing a module (offline); also the drift check of the real map and the real tree.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
export LC_ALL=C
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); sel=$root/scripts/select-tests.py
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: select-tests: $*" >&2; exit 1; }
# 0. the real map matches the real test scripts (drift), and a hand-edited one does not
scripts/select-tests.sh --check-map && ran_case || fail "the committed map drifted"
cp scripts/tests-map.txt "$T/map.bak"; echo "scripts/test_ghost.sh: bin:lung-agent" >> scripts/tests-map.txt
if scripts/select-tests.sh --check-map 2>/dev/null; then cp "$T/map.bak" scripts/tests-map.txt; fail "a drifted map passed the drift check"; fi
cp "$T/map.bak" scripts/tests-map.txt
# 0b. the REAL tree and the REAL map, with the negatives (each fails if the selector or the map loses it):
#  - a delta touching X selects the test of X: a Lean module its test runs, a script a test runs, a baseline a test reads (the gates' own tests: closure-baseline -> the baseline and gate-diff tests);
#  - an unmapped path (AGENTS.md, a file no rule knows) selects EVERY test; a docs file nobody reads selects none of the test scripts that run executables;
#  - the oracle: every existing scripts/ file a test names in code, however the path is built ("$root/scripts/x", "$(pwd)/scripts/x"), selects that test.
all=$(scripts/list-tests.sh); nall=$(wc -l <<<"$all")
real() { python3 scripts/select-tests.py --check --files "$@" --tests $all | paste -sd' '; }
has() { local got want=$1; shift; got=$(real "$@"); case " $got " in *" $want "*) ;; *) fail "a delta touching '$*' did not select $want (selected: $got)";; esac; }
has scripts/test_breaker.sh impl/Lung/Breaker.lean; has scripts/test_baseline_monotone.sh scripts/baseline-monotone.py; has scripts/test_land_direct.sh scripts/land-direct
has scripts/test_baseline_monotone.sh scripts/closure-baseline.txt; has scripts/test_gate_diff_improving.sh scripts/closure-baseline.txt; has scripts/test_gate_diff_improving.sh scripts/gate-diff-improving.sh
# sealed tests (scripts/sealed-tests.txt, decision 0014 item 2): a Lean change selects none of the lander-family tests and not their checker, except through the allowances of the one that runs `lung-check --replay-land`
lean=$(real spec/LungSpec/Say.lean spec/LungSpec/Basic.lean impl/Lung/Breaker.lean)
# (every entry of the list but the ones with allowances; the Lean slice above touches none of the allowed modules)
for t in $(grep -v '^#' scripts/sealed-tests.txt | awk 'NF && !/(mod|only):/ {print $1}') scripts/test_sealed_tests.sh; do case " $lean " in *" $t "*) fail "a Lean change selected the sealed test $t";; esac; done
has scripts/test_sealed_reach.sh spec/LungSpec/Say.lean; has scripts/test_breaker.sh impl/Lung/Breaker.lean         # the reach check and the executables' tests are still selected by Lean
for f in spec/LungSpec/Lander.lean impl/Lung/LanderCheck.lean impl/Lung/Check.lean; do has scripts/test_land.sh $f; has scripts/test_sealed_tests.sh $f; done   # the declared allowances
has scripts/test_land_direct.sh scripts/land-direct; has scripts/test_sealed_tests.sh scripts/land-direct   # what they run still selects them
[ "$(real scripts/sealed-tests.txt | wc -w)" = "$nall" ] && ran_case || fail "a change to the sealed list did not select every test (it is gate-defining)"
for f in AGENTS.md lakefile.toml; do [ "$(real $f | wc -w)" = "$nall" ] && ran_case || fail "the unmapped path $f did not select every test ($nall)"; done
[ "$(real docs/decisions/0013-tier1-speed.md | wc -w)" -lt "$nall" ] && ran_case || fail "a docs file nobody reads selected every test"
# the 2026-11 case on the REAL tree: README.md is only NAMED (a path tail, a sample list, the selector's own classification) by these, never read: a README-only change selects none of them
rd=$(real README.md); for n in action_lander feasibility task agents_md; do t=scripts/test_$n.sh; case " $rd " in *" $t "*) fail "README.md selected $t, which only names it";; esac; done; ran_case   # select: data
python3 - "$sel" <<'PY' && ran_case || fail "the oracle: a test names a scripts/ file that its map entry does not depend on (the selector would miss a change to it)"
import importlib.util, re, sys
s = importlib.util.spec_from_file_location("st", sys.argv[1]); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
tree = m.Tree("."); fresh = m.derive(tree); bad = []
for t in sorted(fresh):
    text = "\n".join(m.code(l) for l in tree.read(t).split("\n"))
    for f in sorted(set(re.findall(r"(?<![\w.-])(scripts/[\w./+-]+)", text))):
        if f in tree.files and f != t and t not in m.select(tree, fresh, {f}, set(), sorted(fresh))[0]: bad.append(f"{f} -> {t}")
print("\n".join(bad), file=sys.stderr); sys.exit(1 if bad else 0)
PY
# the scratch repo: exes ea (Lib.A) and eb (Lib.B) share Lib.Common; Lib.Leaf is imported by nobody
S=$T/s; mkdir -p "$S/impl/Lib" "$S/spec" "$S/docs" "$S/scripts"; cd "$S"
git init -q -b main .
printf 'lean_exe ea where\n  root := `Lib.A\n  srcDir := "impl"\nlean_exe «eb» where\n  root := `Lib.B\n  srcDir := "impl"\n' > lakefile.lean
printf 'import Lib.Common\n' > impl/Lib/A.lean; printf 'import Lib.Common\nimport Lib.OnlyB\nimport Lean.Data.Json\n' > impl/Lib/B.lean
: > impl/Lib/Common.lean; : > impl/Lib/OnlyB.lean; : > impl/Lib/Leaf.lean
printf '.lake/build/bin/ea x\n' > scripts/test_a.sh; printf '.lake/build/bin/eb x\n# .lake/build/bin/ea only in prose\n' > scripts/test_b.sh
printf 'cat docs/x.md\n' > scripts/test_docs.sh; printf 'scripts/outer.sh\n' > scripts/test_scr.sh; printf 'bash scripts/inner.sh\n' > scripts/outer.sh; printf 'echo hi\n' > scripts/inner.sh
# a test names what it runs through a variable, "$root/scripts/x": how most real tests do it
printf 'r=$(pwd); bash "$r/scripts/viavar.sh"\n' > scripts/test_var.sh; printf 'echo v\n' > scripts/viavar.sh; printf 'x\n' > docs/x.md; printf 'y\n' > docs/other.md; echo '#!/bin/sh' > scripts/tier1.sh; echo cfg > weird.cfg; echo '# a' > AGENTS.md
python3 "$sel" --write-map; git add -A && git commit -qm base
run() { python3 "$sel" --check --base main "$@" | paste -sd' '; }
expect() { local want=$1; shift; local got; got=$(run "$@") && ran_case || fail "$* failed"; [ "$got" = "$want" ] && ran_case || fail "changing '$*' selected [$got], wanted [$want]"; }
ALL="scripts/test_a.sh scripts/test_b.sh scripts/test_docs.sh scripts/test_scr.sh scripts/test_var.sh"
ch() { git checkout -q -- . ; git clean -fdq; for f in "$@"; do mkdir -p "$(dirname "$f")"; echo "change $RANDOM" >> "$f"; done; }
# 1. selection by the import graph and by named files
ch impl/Lib/Common.lean; expect "scripts/test_a.sh scripts/test_b.sh"
ch impl/Lib/A.lean;      expect "scripts/test_a.sh"
ch impl/Lib/OnlyB.lean;  expect "scripts/test_b.sh"
ch impl/Lib/Leaf.lean;   expect ""                                   # in no exe's closure: no test can see it (the build gate still compiles it)
ch docs/x.md;            expect "scripts/test_docs.sh"
ch docs/other.md;        expect ""                                   # docs nobody reads
ch scripts/inner.sh;     expect "scripts/test_scr.sh"                # through the script the test runs
ch scripts/viavar.sh;    expect "scripts/test_var.sh"                # named as "$r/scripts/viavar.sh": a prefix before the repo-relative path is still the file
ch scripts/test_a.sh;    expect "scripts/test_a.sh"
ch docs/other.md impl/Lib/A.lean; expect "scripts/test_a.sh"
# 2. everything it cannot place means ALL
for f in weird.cfg AGENTS.md lakefile.lean scripts/tier1.sh scripts/select-tests.py scripts/run-tests-parallel.sh lean-toolchain; do ch "$f"; expect "$ALL"; done
git checkout -q -- .; git clean -fdq; git rm -q docs/other.md; expect "$ALL"                       # a deleted file
git reset -q --hard; git mv impl/Lib/Leaf.lean impl/Lib/Leaf2.lean; expect "$ALL"   # a rename
git reset -q --hard; ch impl/Lib/Leaf.lean; echo 'import Lib.Nowhere' >> impl/Lib/Leaf.lean; expect "$ALL"   # an import the graph cannot resolve
git reset -q --hard; git clean -fdq
printf 'x\n' > scripts/test_new.sh; [ "$(python3 "$sel" --check --base main --tests scripts/test_a.sh scripts/test_new.sh)" = scripts/test_new.sh ] && ran_case || fail "a test absent from the map was not selected"; rm scripts/test_new.sh   # a test absent from the map is selected; the drift check also flags it
printf 'x\n' > scripts/test_new.sh; python3 "$sel" --check-map 2>/dev/null && fail "an unmapped new test passed the drift check"; rm scripts/test_new.sh
[ "$(python3 "$sel" --check --base nonexistent-ref | wc -l)" = 5 ] && ran_case || fail "no merge base did not select all"
# 2b. sealed tests (the list is scripts/sealed-tests.txt in the tree): test_s runs no Lean code (it names the executable and `lake` only in text the stub never runs); test_m runs one executable;
#     the tree's own tests are listed as sealed with allowances `only:Lib.Leaf` / `mod:Lib.A` (A and what it imports)
git reset -q --hard; git clean -fdq; base0=$(git rev-parse HEAD)
printf 'lake env lean --run x\n.lake/build/bin/ea x\nbash scripts/helper.sh\ncat impl/Lib/Common.lean\n' > scripts/test_s.sh; printf 'echo help\n' > scripts/helper.sh
printf 'scripts/test_s.sh only:Lib.Leaf mod:Lib.A\n' > scripts/sealed-tests.txt; python3 "$sel" --write-map; git add -A; git commit -qm sealed; ALL5="scripts/test_a.sh scripts/test_b.sh scripts/test_docs.sh scripts/test_s.sh scripts/test_scr.sh scripts/test_var.sh"
ch impl/Lib/OnlyB.lean;  expect "scripts/test_b.sh"                  # a Lean module the sealed test's text names (a path, an executable) does not select it
ch impl/Lib/Common.lean; expect "scripts/test_a.sh scripts/test_b.sh scripts/test_s.sh"   # ... except through `mod:Lib.A`, which imports Common
ch impl/Lib/Leaf.lean;   expect "scripts/test_s.sh"                  # `only:Lib.Leaf`: the file itself, though no executable links it
ch impl/Lib/A.lean;      expect "scripts/test_a.sh scripts/test_s.sh"
ch scripts/helper.sh;    expect "scripts/test_s.sh"                  # what it runs still selects it
ch scripts/sealed-tests.txt; expect "$ALL5"                          # the list is gate-defining
printf 'scripts/test_s.sh\n' > scripts/sealed-tests.txt; git add -A; git commit -q --allow-empty -m sealed2
ch impl/Lib/Common.lean; expect "scripts/test_a.sh scripts/test_b.sh"; ch impl/Lib/Leaf.lean; expect ""   # sealed with no allowance: no Lean change selects it
git reset -q --hard; git rm -q -f scripts/sealed-tests.txt; git commit -qm unsealed; python3 "$sel" --write-map; git add -A; git commit -q --allow-empty -m unsealed2
ch impl/Lib/OnlyB.lean;  expect "scripts/test_b.sh scripts/test_s.sh"   # not sealed (no list entry): the static scan's Lean dependencies apply again
git reset -q --hard "$base0"; git clean -fdq
# 2c. a path is a WHOLE repository path, a sample list is data, a citation is rationale (the 2026-11 README.md case: a README-only change selected 26 tests):
#     test_tail names docs/ci/README.md (not README.md); test_sample lists README.md and docs/y.md as data it writes into a scratch tree; test_cite runs a script whose message cites a decision record;
#     test_real names README.md for real; $r/README.md is built from a variable (a prefix before the repo-relative path is still the file)
git reset -q --hard "$base0"; git clean -fdq; mkdir -p docs/decisions; echo r > README.md; echo y > docs/y.md; echo d > docs/decisions/0001-d.md   # select: data
printf 'ls docs/ci/README.md\n' > scripts/test_tail.sh; printf 'for f in README.md docs/y.md; do : ; done   # select: data\n' > scripts/test_sample.sh   # select: data
printf 'bash scripts/cite.sh\n' > scripts/test_cite.sh; printf 'echo "see docs/decisions/0001-d.md"\n' > scripts/cite.sh   # select: data
printf 'cat README.md\n' > scripts/test_real.sh; printf 'r=$(pwd); cat "$r/docs/y.md"\n' > scripts/test_rooted.sh   # select: data
python3 "$sel" --write-map; git add -A; git commit -qm whole
ch README.md;                   expect "scripts/test_real.sh"          # not test_tail (docs/ci/README.md), not test_sample (data)   # select: data
ch docs/y.md;                   expect "scripts/test_rooted.sh"        # a variable-rooted path is still the file; the data line of test_sample is not a dependency   # select: data
ch docs/decisions/0001-d.md;    expect ""                              # a script's citation of a decision record is not a dependency   # select: data
git reset -q --hard "$base0"; git clean -fdq
# 3. the soundness check can fail: a map that lost a dependency omits an affected test; --check must reject it (and without --check the omission goes unseen)
sed 's/ bin:eb//; s/ bin:ea//' scripts/tests-map.txt > "$T/stale.txt"
ch impl/Lib/B.lean
[ "$(SELECT_MAP=$T/stale.txt python3 "$sel" --base main | paste -sd' ')" = "" ] && ran_case || fail "the stale map was expected to omit test_b"
out=$(SELECT_MAP=$T/stale.txt python3 "$sel" --check --base main 2>&1) && fail "the soundness check accepted a map that omits an affected test" || true
grep -q 'UNSOUND: affected tests not selected: scripts/test_b.sh' <<<"$out" && ran_case || fail "the soundness failure does not name the omitted test: $out"
git reset -q --hard
# 4. the wiring: the exact LUNG_SELECT block of scripts/tier1.sh, run against a stub selector: a failed soundness check aborts (never runs a subset), the picked subset replaces the list
# (plus this self-test, always), nothing picked leaves only the self-test, and with the flag off the list is untouched
blk=$(awk '/^if \[ "\$\{LUNG_SELECT:-0\}" = 1 \]; then/,/^fi$/' "$root/scripts/tier1.sh"); [ -n "$blk" ] && ran_case || fail "the LUNG_SELECT block is not in scripts/tier1.sh"
mkdir -p "$T/w/scripts"; cd "$T/w"
wire() { printf '#!/bin/sh\n%s\n' "$1" > scripts/select-tests.sh; chmod +x scripts/select-tests.sh   # a separate bash: errexit does not apply inside a condition
         printf 'set -euo pipefail\ntests=(scripts/test_a.sh scripts/test_b.sh); LUNG_SELECT=%s\n%s >/dev/null\necho "${tests[*]}"\n' "$2" "$blk" > w.sh; bash w.sh; }
wire 'echo "UNSOUND" >&2; exit 1' 1 >/dev/null 2>&1 && fail "tier1 went on after the soundness check failed"
[ "$(wire 'echo scripts/test_b.sh' 1)" = "scripts/test_select_tests.sh scripts/test_b.sh" ] && ran_case || fail "the picked subset did not replace the test list"
[ "$(wire 'true' 1)" = "scripts/test_select_tests.sh" ] && ran_case || fail "nothing picked must leave only the selector's self-test"
[ "$(wire 'echo scripts/test_b.sh' 0)" = "scripts/test_a.sh scripts/test_b.sh" ] && ran_case || fail "with LUNG_SELECT=0 the test list changed"
ran_done test_select_tests
echo "select-tests: selection, conservatism (ALL), drift check and a soundness check that can fail: ok"
