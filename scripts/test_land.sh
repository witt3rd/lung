#!/usr/bin/env bash
# Tier 1: scripts/land can act and can stop. Against a local bare remote and a gh shim (the shim merges by moving main to the PR head only if
# --match-head-commit names the pushed head), with a stand-in Tier 1 ("fails when BAD exists") and a stand-in regenerator (rewrites base.txt from the
# measured m1/m2, exit 3 when a measure is above its recorded baseline):
#  two PRs that both rewrite the same baseline lines land one after the other with ZERO manual steps; a worsening baseline stops; a code conflict
#  stops and names the file; a failing Tier 1 stops; a second concurrent lander waits on the mutex; nothing but a merge ever moves main.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
land=$(pwd)/scripts/land
fail() { echo "tier1: land: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
cat > "$T/regen.sh" <<'SH'
for m in m1 m2 m3; do cur=$(cat $m); old=$(awk -v k=$m '$1==k{print $2}' base.txt); [ "$cur" -le "$old" ] || exit 3; done
for m in m1 m2 m3; do echo "$m $(cat $m)"; done > base.txt
SH
cat > "$T/gh" <<SH
#!/bin/bash
echo "\$@" >> $T/gh.calls
g() { git --git-dir=$T/remote.git "\$@"; }
case "\$1 \$2" in
  "pr view") row=\$(awk -v a="\$3" '\$1==a||\$2==a' $T/prs); [ -n "\$row" ] || exit 1; set -- \$row; printf '%s\t%s\tmain\tOPEN\t%s\n' "\$1" "\$2" "\$(cat $T/title.\$1 2>/dev/null || echo "feat: x")";;
  "run list") [ ! -e $T/ghdown ] || { echo "gh: network unreachable" >&2; exit 1; }; cat $T/run 2>/dev/null || true;;   # main's latest push run: id<TAB>sha<TAB>title
  "run view") [ ! -e $T/ghdown ] || { echo "gh: network unreachable" >&2; exit 1; }; cat $T/jobs 2>/dev/null || true;;   # its jobs: name<TAB>conclusion (empty: not finished)
  "pr merge") sha=; for a in "\$@"; do [ "\$prev" = --match-head-commit ] && sha=\$a; prev=\$a; done
     head=\$(g rev-parse "refs/heads/\$(awk -v n="\$3" '\$1==n{print \$2}' $T/prs)")
     [ "\$head" = "\$sha" ] || { echo "head moved" >&2; exit 1; }; g merge-base --is-ancestor main "\$sha" || { echo "not up to date" >&2; exit 1; }; g update-ref refs/heads/main "\$sha";;
esac
SH
chmod +x "$T/gh"
export GH="$T/gh" TIER1_CMD='test ! -e BAD && echo "closure gate: spec 4 | refined 0 | handler 9 | boundary 0 | unverified 1 | total 14 | deciding 5 (1 defs, 35.71% of executed) | specified share 25.28% (floor 25.00%)" && echo "trust ledger: 23 entries (stub)"' REGEN_CMD="sh $T/regen.sh"
commit() { git add -A; git commit -qm "$1"; }
printf '10\n' > m1; printf '10\n' > m2; printf '10\n' > m3; printf 'm1 10\nm2 10\nm3 10\n' > base.txt; printf 'line1\nline2\nline3\n' > code.txt
printf '# generated\nbase.txt\n' > scripts_generated.txt; mkdir -p scripts; mv scripts_generated.txt scripts/generated-paths.txt
commit base; git push -q origin HEAD:main
branch() { git checkout -q -b "$1" origin/main; }
push() { git push -q origin "$1"; git checkout -q main 2>/dev/null || git checkout -q --detach origin/main; }
# A and B each lower one measure and re-write base.txt: their hunks touch adjacent lines (a textual conflict once one has landed). C worsens; D edits code; E and F are independent.
branch a; echo 8 > m1; printf 'm1 8\nm2 10\nm3 10\n' > base.txt; commit a; push a
branch b; echo 7 > m2; printf 'm1 10\nm2 7\nm3 10\n' > base.txt; commit b; push b
branch c; echo 12 > m3; printf 'm1 10\nm2 10\nm3 12\n' > base.txt; commit c; push c
branch d; sed -i 2s/line2/mine/ code.txt; commit d; push d
branch e; echo e > e.txt; commit e; push e
branch f; echo f > f.txt; commit f; push f
branch g; touch BAD; commit g; push g
branch h; echo h > h.txt; commit h; push h
branch i; echo i > i.txt; commit i; push i
branch j; echo j > j.txt; commit j; push j
branch k; echo k > k.txt; commit k; push k
branch l; echo l > l.txt; commit l; push l
branch m; echo m > m.txt; commit m; push m
branch n; echo n > n.txt; commit n; push n
printf '1 a\n2 b\n3 c\n4 d\n5 e\n6 f\n7 g\n8 h\n9 i\n10 j\n11 k\n12 l\n13 m\n14 n\n' > "$T/prs"; echo "fix(ci): repair main" > "$T/title.11"; echo "revert: tier2 fails on abc (feat: bad)" > "$T/title.14"
# main moves under d: a code conflict that is not generated
git checkout -q -b mv origin/main; sed -i 2s/line2/theirs/ code.txt; commit mv; git push -q origin mv:main; git checkout -q --detach origin/main; git push -q origin :mv 2>/dev/null || true
run() { "$land" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
main() { git ls-remote origin refs/heads/main | cut -f1; }
showf() { git --git-dir="$T/remote.git" show "main:$1"; }
# a lands: a code-clean PR (a conflicts with nothing; main moved only in code.txt)
run 1; [ "$rc" = 0 ] && grep -q "merged" "$T/out" && grep -q "protected set" "$T/out" && grep -q "tier1 [0-9]*s" "$T/out" || fail "a did not land: $(cat "$T/out")"
grep -q "spec 4 | .* | total 14 | .*specified share 25.28% (floor 25.00%) trust ledger: 23 entries merged" "$T/out" || fail "a: the summary line lacks the specified share Tier 1 printed: $(cat "$T/out")"
[ "$(showf base.txt)" = "$(printf 'm1 8\nm2 10\nm3 10')" ] || fail "a: baseline wrong: $(showf base.txt)"
# b rewrites the same lines: lands next with zero manual steps, the baseline is main's improved by b's measure
run b; [ "$rc" = 0 ] && grep -q "took main's and regenerating" "$T/out" || fail "b (same baseline) did not land by itself: $(cat "$T/out")"
[ "$(showf base.txt)" = "$(printf 'm1 8\nm2 7\nm3 10')" ] && [ "$(showf m1)" = 8 ] && [ "$(showf m2)" = 7 ] || fail "b: baseline not the merge of both: $(showf base.txt)"
# c worsens m3 (12 > 10): stops, main untouched, nothing merged
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); run 3
[ "$rc" = 1 ] && grep -q "worsens" "$T/out" && [ "$(main)" = "$m0" ] && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ] || fail "a worsening baseline was not stopped: $(cat "$T/out")"
# d conflicts in code.txt: stops, names the file, leaves no rebase in progress
run 4; [ "$rc" = 1 ] && grep -q "not generated: code.txt" "$T/out" && [ "$(main)" = "$m0" ] || fail "a code conflict was not stopped: $(cat "$T/out")"
[ -z "$(git -C "$T/work/.git/lung-land/wt" status --porcelain)" ] || fail "the lander worktree is left dirty"
# g fails Tier 1: stops, nothing merged
run 7; [ "$rc" = 1 ] && grep -q "Tier 1 fails" "$T/out" && [ "$(main)" = "$m0" ] || fail "a failing Tier 1 was not stopped: $(cat "$T/out")"
# a second concurrent lander waits on the mutex: the two Tier 1 runs never overlap, both land
# (the first Tier 1 holds until released, so the second lander meets the mutex held: no clock decides who is first or who waits)
rm -f "$T/ser.log" "$T/release"; export TIER1_CMD="echo s >> $T/ser.log; for _ in \$(seq 1200); do [ -e $T/release ] && break; sleep 0.05; done; echo e >> $T/ser.log"
waitfor() { for _ in $(seq 1200); do eval "$1" && return 0; sleep 0.05; done; return 1; }   # waitfor CONDITION: bounded wait on a condition, never a fixed sleep
"$land" 5 >"$T/o5" 2>&1 & p5=$!; waitfor '[ -s "$T/ser.log" ]' || fail "the first lander never reached Tier 1"
"$land" 6 >"$T/o6" 2>&1 & p6=$!; waitfor 'grep -q waiting "$T/o6"' || fail "the second lander did not wait on the mutex: $(cat "$T/o6")"
touch "$T/release"
wait $p5 && wait $p6 || fail "concurrent landers did not both land: $(cat "$T/o5" "$T/o6")"
[ "$(tr -d '\n' < "$T/ser.log")" = "sese" ] && grep -q "waiting" "$T/o6" || fail "the second lander did not wait on the mutex: $(tr -d '\n' < "$T/ser.log"); $(cat "$T/o6")"
[ "$(showf e.txt)" = e ] && [ "$(showf f.txt)" = f ] || fail "e and f did not both land"
echo "land: two PRs rewriting the same baseline land one after the other with zero manual steps; a worsening baseline, a code conflict and a failing Tier 1 stop; a second lander waits on the mutex: ok"
# main is red => stop. ONE definition of red for landing: the Tier 1 job of main's latest push run failed. A Tier 2 failure alone lands; it makes the watchdog freeze (marker lung-tier2-freeze
# in the git common dir): then only a fix/revert PR lands, and the marker clears when it lands or when Tier 2 is green again. In progress does not block; an unreachable gh stops (fail closed).
export TIER1_CMD='test ! -e BAD && echo "trust ledger: 23 entries (stub)"'; fz=$T/work/.git/lung-tier2-freeze; m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls")
printf '77\tabc123def\tfeat: the red one\n' > "$T/run"; jobs() { printf 'tier1\t%s\ntier2\t%s\n' "$1" "$2" > "$T/jobs"; }
nomerge() { [ "$(main)" = "$m0" ] && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ]; }
jobs failure failure; run 8
[ "$rc" = 1 ] && grep -q "main is red" "$T/out" && grep -q "feat: the red one" "$T/out" && nomerge || fail "a red Tier 1 did not stop a normal PR: $(cat "$T/out")"
LAND_FIX_FOR_RED=1 run 8; [ "$rc" = 0 ] && [ "$(showf h.txt)" = h ] || fail "the fix PR (LAND_FIX_FOR_RED=1) did not land on a red main: $(cat "$T/out")"
run 11; [ "$rc" = 0 ] && [ "$(showf k.txt)" = k ] || fail "a fix(ci): titled PR did not land on a red main: $(cat "$T/out")"
jobs success success; run 9; [ "$rc" = 0 ] && [ "$(showf i.txt)" = i ] || fail "a green main did not land: $(cat "$T/out")"
jobs '' ''; run 10; [ "$rc" = 0 ] && [ "$(showf j.txt)" = j ] || fail "a Tier 1 in progress blocked a landing: $(cat "$T/out")"
jobs success failure; touch "$T/ghdown"; m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); run 12
[ "$rc" = 1 ] && grep -q "cannot tell" "$T/out" && nomerge || fail "an unreachable gh did not stop the lander: $(cat "$T/out")"
rm -f "$T/ghdown"; run 12; [ "$rc" = 0 ] && [ "$(showf l.txt)" = l ] || fail "a red Tier 2 alone (Tier 1 green, no freeze marker) blocked a landing: $(cat "$T/out")"
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); jobs success success; export TIER1_CMD="printf 'tier1\tfailure\ntier2\tfailure\n' > $T/jobs"; run 13
[ "$rc" = 1 ] && grep -q "main is red" "$T/out" && nomerge || fail "main going red during Tier 1 did not stop the merge: $(cat "$T/out")"
export TIER1_CMD='test ! -e BAD && echo "trust ledger: 23 entries (stub)"'; jobs success failure; touch "$fz"; run 13
[ "$rc" = 1 ] && grep -q "main is frozen" "$T/out" && [ -e "$fz" ] && nomerge || fail "a freeze marker did not stop a normal PR: $(cat "$T/out")"
run 14; [ "$rc" = 0 ] && [ "$(showf n.txt)" = n ] && [ ! -e "$fz" ] || fail "a revert PR did not land under the freeze (or the marker stayed): $(cat "$T/out")"
touch "$fz"; jobs success success; run 13; [ "$rc" = 0 ] && [ "$(showf m.txt)" = m ] && [ ! -e "$fz" ] || fail "a green Tier 2 did not clear the freeze marker: $(cat "$T/out")"
echo "land: a red Tier 1 on main stops a normal PR (at the start and again before the merge); the fix PR (env var, fix(ci): or revert title), a green main, a Tier 1 in progress and a red Tier 2 alone land; a freeze marker stops all but a fix/revert PR and clears when it lands or Tier 2 is green; an unreachable gh stops: ok"
