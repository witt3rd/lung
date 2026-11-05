#!/usr/bin/env bash
# Tier 1: scripts/land can act and can stop. Against a local bare remote and a gh shim (the shim merges by moving main to the PR head only if
# --match-head-commit names the pushed head), with a stand-in Tier 1 ("fails when BAD exists") and a stand-in regenerator (rewrites base.txt from the
# measured m1/m2, exit 3 when a measure is above its recorded baseline):
#  two PRs that both rewrite the same baseline lines land one after the other with ZERO manual steps; a worsening baseline stops; a code conflict
#  stops and names the file; a failing Tier 1 stops; land-time checks stop a bad title, no Task-ID, "Agent-Run: none recorded", >150 production lines without Diff-Budget (a waiver or generated/docs lines pass; trailers reach the squash message); a second concurrent lander waits on the mutex; nothing but a merge ever moves main.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
land=$(pwd)/scripts/land; check=$(pwd)/.lake/build/bin/lung-check
fail() { echo "tier1: land: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
cat > "$T/regen.sh" <<'SH'
for m in m1 m2 m3; do cur=$(cat $m); old=$(awk -v k=$m '$1==k{print $2}' base.txt); [ "$cur" -le "$old" ] || exit 3; done
for m in m1 m2 m3; do echo "$m $(cat $m)"; done > base.txt
SH
export T
cat > "$T/gh" <<'SH'
#!/bin/bash
echo "$@" >> $T/gh.calls
g() { git --git-dir=$T/remote.git "$@"; }
branch_of() { awk -v n="$1" '$1==n{print $2}' $T/prs; }
stale() { [ "$(cat $T/neversync 2>/dev/null)" = "$1" ] || [ "$(cat $T/stale_n 2>/dev/null || echo 0)" -gt 0 ]; }   # GitHub still shows the old head of PR $1
case "$1 $2" in
  "pr view") case "$*" in
     *headRefOid*) [ ! -e $T/slowhead ] || sleep 1.2; if [ "$(cat $T/neversync 2>/dev/null)" = "$3" ]; then echo stale0000000000000000000000000000000000000
       elif [ "$(cat $T/stale_n 2>/dev/null || echo 0)" -gt 0 ]; then echo $(( $(cat $T/stale_n) - 1 )) > $T/stale_n; echo stale0000000000000000000000000000000000000
       else g rev-parse "refs/heads/$(branch_of "$3")"; fi;;
     *"--json title"*) f=$T/title.$3; [ -e "$f" ] && cat "$f" || echo "feat(test): pr $3";;
     *"--json body"*) f=$T/body.$3; [ -e "$f" ] && cat "$f" || printf 'Task-ID: t%s\nAgent-Run: journal-%s\n' "$3" "$3";;
     *) row=$(awk -v a="$3" '$1==a||$2==a' $T/prs | sed -n 1p); [ -n "$row" ] || exit 1; set -- $row; printf '%s\t%s\tmain\tOPEN\t%s\n' "$1" "$2" "$(cat $T/title.$1 2>/dev/null || echo "feat(test): pr $1")";; esac;;
  "pr close") echo "$3" >> $T/closed;;
  "pr create") [ ! -e $T/nocreate ] || { echo "gh: create refused" >&2; exit 1; }
     head=; for a in "$@"; do [ "$prev" = --head ] && head=$a; prev=$a; done
     n=$(( 100 + $(grep -c . $T/created 2>/dev/null || echo 0) )); echo "$n" >> $T/created; echo "$n $head" >> $T/prs; echo "https://github.com/x/y/pull/$n";;
  "variable get") [ "$3" = LUNG_WATCHDOG ] && [ -s $T/watchdog ] && cat $T/watchdog || { echo "gh: HTTP 404: Not Found" >&2; exit 1; };;   # the repo variable: $T/watchdog (absent: unset)
  "run list") [ ! -e $T/ghdown ] || { echo "gh: network unreachable" >&2; exit 1; }; case "$*" in *"--status completed"*) cat $T/run 2>/dev/null || true;; *) cat $T/latest 2>/dev/null || cat $T/run 2>/dev/null || true;; esac;;   # (no --status: main's latest push run of ANY state, $T/latest when set)   # main's latest COMPLETED push run: id<TAB>sha<TAB>title (the call must say --status completed)
  "run view") [ ! -e $T/ghdown ] || { echo "gh: network unreachable" >&2; exit 1; }; case "$*" in *--log-failed*) cat $T/faillog 2>/dev/null || true;; *) id=$3; if [ -s "$T/seq.$id" ]; then l=$(head -1 "$T/seq.$id"); printf 'tier1\t%s\ntier2\t\n' "$l"; sed -i 1d "$T/seq.$id"; elif [ -e "$T/jobs.$id" ]; then cat "$T/jobs.$id"; else cat $T/jobs 2>/dev/null || true; fi;; esac;;   # its jobs (--log-failed: the failed log): name<TAB>conclusion (empty: not finished)
  "variable list") [ ! -e $T/ghdown ] || { echo "gh: network unreachable" >&2; exit 1; }; cat $T/var 2>/dev/null || true;;   # the repo variable LUNG_LANDER's value
    "pr merge") sha=; for a in "$@"; do [ "$prev" = --match-head-commit ] && sha=$a; [ "$prev" = --subject ] && printf '%s' "$a" > $T/merge.$3.subject; [ "$prev" = --body ] && printf '%s' "$a" > $T/merge.$3.body; prev=$a; done
     head=$(g rev-parse "refs/heads/$(branch_of "$3")")
     stale "$3" && { echo "Head branch was modified (the PR still shows its old head)" >&2; exit 1; }
     [ "$head" = "$sha" ] || { echo "head moved" >&2; exit 1; }; g merge-base --is-ancestor main "$sha" || { echo "not up to date" >&2; exit 1; }; g update-ref refs/heads/main "$sha";;
esac
SH
printf '#!/bin/sh\necho "$1" >> "%s/sleeps"\n' "$T" > "$T/sleep"; chmod +x "$T/sleep"
export RED_SLEEP="$T/sleep" RED_TIER1_WAIT=0 RED_TIER1_POLL=10   # red-check's wait for an unfinished Tier 1 of main: none here, a recording sleep shim where a test sets RED_TIER1_WAIT
chmod +x "$T/gh"
echo on > "$T/watchdog"   # the revert watchdog is ON for the freeze tests below (red-check: the Tier 2 freeze exists only while LUNG_WATCHDOG=on); the watchdog-off tests remove it
# the gate-defining set (stubs: GATE_DIFF_CMD answers --touched from $T/touched and --suite-judged from $T/gdi.rc; RELABEL_CMD records its call and exits $T/rel.rc)
printf '#!/bin/sh\ncase "$1" in --touched) cat "$T/touched" 2>/dev/null || true;; --suite-judged) exit "$(cat "$T/gdi.rc" 2>/dev/null || echo 0)";; esac\n' > "$T/gdi"
printf '#!/bin/sh\necho "$@" >> "$T/rel.calls"; echo "PASS relabel-attacks: stub"; exit "$(cat "$T/rel.rc" 2>/dev/null || echo 0)"\n' > "$T/rel"; chmod +x "$T/gdi" "$T/rel"
export GATE_DIFF_CMD="$T/gdi" RELABEL_CMD="$T/rel"
export GH="$T/gh" TIER1_CMD='test ! -e BAD && echo "ok   scripts/stub.sh (0 s)" && echo "closure gate: spec 4 | refined 0 | handler 9 | boundary 0 | unverified 1 | total 14 | deciding 5 (1 defs, 35.71% of executed) | specified share 25.28% (floor 25.00%)" && echo "footprint gate: m1 512 B/agent, m2 126 B/turn" && echo "trust ledger: 23 entries (stub)"' REGEN_CMD="sh $T/regen.sh" GEN_CMD=true
printf "# header\ntest_x.sh me 2099-01-01 #1\ntest_y.sh me 2000-01-01 #2\n" > "$T/kf.txt"; export KNOWN_FLAKY="$T/kf.txt"   # the known-flaky list (2 entries, 1 expired): its size is in every landing line
commit() { git add -A; git commit -qm "$1"; }
printf '10\n' > m1; printf '10\n' > m2; printf '10\n' > m3; printf 'm1 10\nm2 10\nm3 10\n' > base.txt; printf 'line1\nline2\nline3\n' > code.txt
printf '# generated\nbase.txt\nimpl/gen.txt\n' > scripts_generated.txt; mkdir -p scripts; mv scripts_generated.txt scripts/generated-paths.txt; printf 'handler_mass 9\nhandler_mass_target 5\n' > scripts/closure-baseline.txt
commit base; git push -q origin HEAD:main; base0=$(git rev-parse HEAD)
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
# land-time checks (squash message and the 150-line budget): ck1 bad title; ck2 no Task-ID; ck3 "Agent-Run: none recorded"; ck4 160 production lines, no waiver; ck5 the same with a
# Diff-Budget trailer (trailers must reach the squash message); ck6 200 lines in a generated file under impl/ and 160 under docs/ (neither counts)
seqf() { seq 1 "$1" | sed "s/^/$2/"; }
branch ck1; echo o > o.txt; commit ck1; push ck1
branch ck2; echo p > p.txt; commit ck2; push ck2
branch ck3; echo q > q.txt; commit ck3; push ck3
branch ck4; mkdir -p impl; seqf 160 r > impl/ck4.lean; commit ck4; push ck4
branch ck5; mkdir -p impl; seqf 160 s > impl/ck5.lean; commit ck5; push ck5
branch ck6; mkdir -p impl; seqf 200 t > impl/gen.txt; seqf 160 t > docs.md; commit ck6; push ck6
printf '60 ck1\n61 ck2\n62 ck3\n63 ck4\n64 ck5\n65 ck6\n' >> "$T/prs"
printf 'update stuff\n' > "$T/title.60"; printf 'Agent-Run: j\n' > "$T/body.61"; printf 'Task-ID: t32\nAgent-Run: none recorded\n' > "$T/body.62"
printf 'Task-ID: t34\nAgent-Run: journal-64\nDiff-Budget: split into l1 and l2 next; one parser, 160 lines of table\nFeature-Flag: LUNG_X\n' > "$T/body.64"
# main moves under d: a code conflict that is not generated
git checkout -q -b mv origin/main; sed -i 2s/line2/theirs/ code.txt; commit mv; git push -q origin mv:main; git checkout -q --detach origin/main; git push -q origin :mv 2>/dev/null || true
export LAND_LOG="$T/land.decisions.jsonl"
run() { "$land" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
# the machine-readable last line: JSON with pr, sha, tier1_seconds, handler_mass, specified_share, result; jf KEY prints its value (None for null)
jf() { python3 -c 'import json,sys; print(json.loads(sys.stdin.read().splitlines()[-1])[sys.argv[1]])' "$1" < "$T/out"; }
main() { git ls-remote origin refs/heads/main | cut -f1; }
showf() { git --git-dir="$T/remote.git" show "main:$1"; }
# a lands: a code-clean PR (a conflicts with nothing; main moved only in code.txt)
run 1; [ "$rc" = 0 ] && grep -q "merged" "$T/out" && grep -q "protected set" "$T/out" && grep -q "tier1 [0-9]*s" "$T/out" && ran_case || fail "a did not land: $(cat "$T/out")"
[ "$(jf pr)" = 1 ] && [ "$(jf result)" = landed ] && [ "$(jf sha)" = "$(main)" ] && [ "$(jf handler_mass)" = 9 ] && [ "$(jf specified_share)" = 25.28 ] && [[ "$(jf tier1_seconds)" =~ ^[0-9]+$ ]] && ran_case || fail "a: the last line is not the landing JSON: $(tail -1 "$T/out")"
grep -q "spec 4 | .* | total 14 | .*specified share 25.28% (floor 25.00%) footprint m1 512 B/agent, m2 126 B/turn trust ledger: 23 entries merged" "$T/out" && ran_case || fail "a: the summary line lacks the specified share Tier 1 printed: $(cat "$T/out")"
grep -q "entries merged; known-flaky list: 2 entries (1 expired)\$" "$T/out" && ran_case || fail "a: the landing line lacks the known-flaky list size: $(cat "$T/out")"
[ "$(showf base.txt)" = "$(printf 'm1 8\nm2 10\nm3 10')" ] && ran_case || fail "a: baseline wrong: $(showf base.txt)"
# the squash commit names the certificate the lander issued after its own Tier 1: Base-Certificate: <sha256 of the file under .git/certificates>
bc=$(grep -o 'Base-Certificate: [0-9a-f]\{64\}' "$T/gh.calls" | sed -n 1p | cut -d' ' -f2 || true); [ -n "$bc" ] && sha256sum .git/certificates/*.json | grep "^$bc " >/dev/null && ran_case || fail "a: no Base-Certificate trailer naming a certificate on disk: $(cat "$T/gh.calls")"
# b rewrites the same lines: lands next with zero manual steps, the baseline is main's improved by b's measure
run b; [ "$rc" = 0 ] && grep -q "took main's and regenerating" "$T/out" && ran_case || fail "b (same baseline) did not land by itself: $(cat "$T/out")"
[ "$(showf base.txt)" = "$(printf 'm1 8\nm2 7\nm3 10')" ] && [ "$(showf m1)" = 8 ] && [ "$(showf m2)" = 7 ] && ran_case || fail "b: baseline not the merge of both: $(showf base.txt)"
# c worsens m3 (12 > 10): stops, main untouched, nothing merged
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); run 3
[ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && [ "$(jf pr)" = 3 ] && [ "$(jf sha)" = None ] && grep -q "worsens" "$T/out" && [ "$(main)" = "$m0" ] && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ] && ran_case || fail "a worsening baseline was not stopped: $(cat "$T/out")"
# d conflicts in code.txt: stops, names the file, leaves no rebase in progress
run 4; [ "$rc" = 11 ] && [ "$(jf result)" = conflict ] && grep -q "not generated: code.txt" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a code conflict was not stopped: $(cat "$T/out")"
[ -z "$(git -C "$T/work/.git/lung-land/wt" status --porcelain)" ] && ran_case || fail "the lander worktree is left dirty"
# g fails Tier 1: stops, nothing merged
run 7; [ "$rc" = 13 ] && [ "$(jf result)" = tier1 ] && grep -q "Tier 1 fails" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a failing Tier 1 was not stopped: $(cat "$T/out")"
# land-time checks: each stops with its own message, main untouched, nothing merged
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls")
for c in "60 Conventional" "61 Task-ID" "62 none recorded" "63 150"; do run ${c%% *}; [ "$rc" = 1 ] && grep -q "${c#* }" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "land-time check '$c' did not stop: $(cat "$T/out")"; done
grep -q "160 production lines" "$T/out" && ran_case || fail "the budget check did not print the number: $(cat "$T/out")"
[ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ] && ran_case || fail "a land-time check failed but a merge was attempted"
run 64; [ "$rc" = 0 ] && ran_case || fail "s (over budget WITH a Diff-Budget waiver) did not land: $(cat "$T/out")"
grep -q "160 production lines" "$T/out" && [ "$(cat "$T/merge.64.subject")" = "feat(test): pr 64 (#64)" ] && ran_case || fail "s: no budget line or wrong squash subject: $(cat "$T/out")"
for k in "Task-ID: t34" "Agent-Run: journal-64" "Diff-Budget: split into l1" "Feature-Flag: LUNG_X"; do grep -qF "$k" "$T/merge.64.body" && ran_case || fail "s: trailer '$k' not carried into the squash message: $(cat "$T/merge.64.body")"; done
run 65; [ "$rc" = 0 ] && ran_case || fail "t (generated and docs lines only) was held to the budget: $(cat "$T/out")"
# a second concurrent lander waits on the mutex: the two Tier 1 runs never overlap, both land
# (the first Tier 1 holds until released, so the second lander meets the mutex held: no clock decides who is first or who waits)
rm -f "$T/ser.log" "$T/release"; export TIER1_CMD="echo s >> $T/ser.log; for _ in \$(seq 1200); do [ -e $T/release ] && break; sleep 0.05; done; echo e >> $T/ser.log"
waitfor() { for _ in $(seq 1200); do eval "$1" && return 0; sleep 0.05; done; return 1; }   # waitfor CONDITION: bounded wait on a condition, never a fixed sleep
"$land" 5 >"$T/o5" 2>&1 & p5=$!; waitfor '[ -s "$T/ser.log" ]' && ran_case || fail "the first lander never reached Tier 1"
"$land" 6 >"$T/o6" 2>&1 & p6=$!; waitfor 'grep -q waiting "$T/o6"' && ran_case || fail "the second lander did not wait on the mutex: $(cat "$T/o6")"
touch "$T/release"
wait $p5 && wait $p6 && ran_case || fail "concurrent landers did not both land: $(cat "$T/o5" "$T/o6")"
[ "$(tr -d '\n' < "$T/ser.log")" = "sese" ] && grep -q "waiting" "$T/o6" && ran_case || fail "the second lander did not wait on the mutex: $(tr -d '\n' < "$T/ser.log"); $(cat "$T/o6")"
[ "$(showf e.txt)" = e ] && [ "$(showf f.txt)" = f ] && ran_case || fail "e and f did not both land"
# generated maps (scripts/regen-maps.sh): two PRs that each regenerated the map correctly can merge WITHOUT a textual conflict and still disagree: mx changes what
# every "ref" test depends on (ref.txt, line of t_a), my adds a "ref" test (line t_zz, regenerated against the old ref.txt). Merged, t_zz's line is stale: the
# land-time regeneration makes the second land clean, and without it the (stand-in) Tier 1 drift check stops it.
mapgen() { for f in t_*.txt; do echo "$f: $([ "$(cat "$f")" = ref ] && cat ref.txt || true)"; done > map.txt; }
export TIER1_CMD='test ! -e BAD && [ "$(for f in t_*.txt; do echo "$f: $([ "$(cat "$f")" = ref ] && cat ref.txt || true)"; done)" = "$(cat map.txt)" ] && echo "closure gate: spec 4 | refined 0 | handler 9 | boundary 0 | unverified 1 | total 14 | deciding 5 (1 defs, 35.71% of executed) | specified share 25.28% (floor 25.00%)" && echo "trust ledger: 23 entries (stub)"'
export GEN_CMD='for f in t_*.txt; do echo "$f: $([ "$(cat "$f")" = ref ] && cat ref.txt || true)"; done > map.txt'
git fetch -q origin; git checkout -q -b mapsetup origin/main; echo ref > t_a.txt; echo none > t_z.txt; echo r1 > ref.txt; mapgen; echo map.txt >> scripts/generated-paths.txt; commit mapsetup; git push -q origin mapsetup:main; git checkout -q --detach origin/main
branch mx; echo r2 > ref.txt; mapgen; commit mx; push mx
branch my; echo ref > t_zz.txt; mapgen; commit my; push my
printf '31 mx\n32 my\n' >> "$T/prs"
run 31; [ "$rc" = 0 ] && [ "$(showf map.txt)" = "$(printf 't_a.txt: r2\nt_z.txt: \n')" ] && ran_case || fail "mx did not land: $(cat "$T/out")"
m1=$(main); GEN_CMD=true run 32; [ "$rc" = 13 ] && [ "$(jf result)" = tier1 ] && [ "$(main)" = "$m1" ] && ran_case || fail "without the land-time regeneration the drifted map was not stopped: $(cat "$T/out")"
run 32; [ "$rc" = 0 ] && [ "$(showf map.txt)" = "$(printf 't_a.txt: r2\nt_z.txt: \nt_zz.txt: r2')" ] && ran_case || fail "my did not land with a regenerated map: $(cat "$T/out"); $(showf map.txt)"
echo "land: two PRs that each regenerated a generated map land one after the other: the land-time regeneration makes the second clean, and without it Tier 1 stops it: ok"
echo "land: two PRs rewriting the same baseline land one after the other with zero manual steps; a worsening baseline, a code conflict and a failing Tier 1 stop; a second lander waits on the mutex: ok"
# main is red => stop. ONE definition of red for landing: the Tier 1 job of main's latest push run failed. A Tier 2 failure alone lands; it makes the watchdog freeze (marker lung-tier2-freeze
# in the git common dir): then only a fix/revert PR lands, and the marker clears when it lands or when Tier 2 is green again. In progress does not block; an unreachable gh stops (fail closed).
export TIER1_CMD='test ! -e BAD && echo "trust ledger: 23 entries (stub)"'; fz=$T/work/.git/lung-tier2-freeze; m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls")
printf '77\tabc123def\tfeat: the red one\n' > "$T/run"; jobs() { printf 'tier1\t%s\ntier2\t%s\n' "$1" "$2" > "$T/jobs"; }
nomerge() { [ "$(main)" = "$m0" ] && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ]; }
jobs failure failure; run 8
[ "$rc" = 10 ] && [ "$(jf result)" = blocked-red ] && grep -q "main is red" "$T/out" && grep -q "feat: the red one" "$T/out" && nomerge && ran_case || fail "a red Tier 1 did not stop a normal PR: $(cat "$T/out")"
LAND_FIX_FOR_RED=1 run 8; [ "$rc" = 0 ] && [ "$(showf h.txt)" = h ] && ran_case || fail "the fix PR (LAND_FIX_FOR_RED=1) did not land on a red main: $(cat "$T/out")"
run 11; [ "$rc" = 0 ] && [ "$(showf k.txt)" = k ] && ran_case || fail "a fix(ci): titled PR did not land on a red main: $(cat "$T/out")"
jobs success success; run 9; [ "$rc" = 0 ] && [ "$(showf i.txt)" = i ] && ran_case || fail "a green main did not land: $(cat "$T/out")"
jobs '' ''; run 10; [ "$rc" = 0 ] && [ "$(showf j.txt)" = j ] && ran_case || fail "a Tier 1 in progress blocked a landing: $(cat "$T/out")"
jobs success failure; touch "$T/ghdown"; m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); run 12
[ "$rc" = 10 ] && grep -q "cannot tell" "$T/out" && nomerge && ran_case || fail "an unreachable gh did not stop the lander: $(cat "$T/out")"
rm -f "$T/ghdown"; run 12; [ "$rc" = 14 ] && [ "$(jf result)" = held ] && [ -e "$fz" ] && nomerge && ran_case || fail "a red Tier 2 (Tier 1 green) did not set the freeze marker and hold a normal PR: $(cat "$T/out")"
jobs success success; run 12; [ "$rc" = 0 ] && [ "$(showf l.txt)" = l ] && [ ! -e "$fz" ] && ran_case || fail "a green Tier 2 did not clear the freeze marker and land: $(cat "$T/out")"
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); jobs success success; export TIER1_CMD="printf 'tier1\tfailure\ntier2\tfailure\n' > $T/jobs"; run 13
[ "$rc" = 10 ] && grep -q "main is red" "$T/out" && nomerge && ran_case || fail "main going red during Tier 1 did not stop the merge: $(cat "$T/out")"
export TIER1_CMD='test ! -e BAD && echo "trust ledger: 23 entries (stub)"'; jobs success failure; touch "$fz"; run 13
[ "$rc" = 14 ] && grep -q "main is frozen" "$T/out" && [ -e "$fz" ] && nomerge && ran_case || fail "a freeze marker did not stop a normal PR: $(cat "$T/out")"
run 14; [ "$rc" = 0 ] && [ "$(showf n.txt)" = n ] && [ ! -e "$fz" ] && ran_case || fail "a revert PR did not land under the freeze (or the marker stayed): $(cat "$T/out")"
touch "$fz"; jobs success success; run 13; [ "$rc" = 0 ] && [ "$(showf m.txt)" = m ] && [ ! -e "$fz" ] && ran_case || fail "a green Tier 2 did not clear the freeze marker: $(cat "$T/out")"
echo "land: a red Tier 1 on main stops a normal PR (at the start and again before the merge); the fix PR (env var, fix(ci): or revert title), a green main, a Tier 1 in progress lands; a red Tier 2 sets the freeze marker, which stops all but a fix/revert PR and clears when it lands or Tier 2 is green; an unreachable gh stops (exit 10, 14 for a hold): ok"
# scripts/red-check is the ONE definition of red (land and the Action call it): exit 0 fine, 10 red or unknowable, 14 frozen. It reads the latest COMPLETED push run of main, sets the
# freeze marker when its Tier 2 failed and clears it when that Tier 2 is green. Called here directly with its own marker.
rcheck=$(dirname "$land")/red-check; fz2=$T/rc.freeze; rm -f "$fz" "$fz2"
rc_() { RED_FREEZE=$fz2 "$rcheck" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
jobs success success; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: a green main was not fine ($rc): $(cat "$T/out")"
grep -q -- 'run list .*--workflow ci.yml .*--status completed' "$T/gh.calls" && grep -q 'workflow_dispatch' "$T/gh.calls" && ran_case || fail "red-check did not ask for the latest completed push-or-dispatch run of ci.yml (the active Action's merge triggers no push run): $(grep 'run list' "$T/gh.calls" | tail -1)"
jobs failure skipped; rc_; [ "$rc" = 10 ] && grep -q "Tier 1 of its latest push failed" "$T/out" && [ ! -e "$fz2" ] && ran_case || fail "red-check: a red Tier 1 was not 10 ($rc): $(cat "$T/out")"
jobs failure skipped; rc_ --title "fix(ci): repair main"; [ "$rc" = 0 ] && grep -q "is the fix" "$T/out" && ran_case || fail "red-check: a fix title did not pass a red main ($rc): $(cat "$T/out")"
jobs timed_out skipped; rc_ --title "revert: x"; [ "$rc" = 0 ] && ran_case || fail "red-check: a revert title did not pass a timed-out Tier 1 ($rc)"
jobs timed_out skipped; LAND_FIX_FOR_RED=1 rc_; [ "$rc" = 0 ] && ran_case || fail "red-check: LAND_FIX_FOR_RED=1 did not pass ($rc)"
jobs success cancelled; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: a cancelled Tier 2 must not freeze ($rc)"
jobs success failure; rc_; [ "$rc" = 14 ] && [ -e "$fz2" ] && grep -q "main is frozen" "$T/out" && ran_case || fail "red-check: a red Tier 2 did not set the marker and hold ($rc): $(cat "$T/out")"
# an INFRA failure (log patterns, the watchdog's classifier) does not freeze; a code failure does
for pat in "wt (Worktrunk) is not installed; fleet-ops installs it" "fatal: shallow update not allowed" "Permission denied (publickey)." "The requested URL returned error: 502" "HTTP/2 503" "remote: Internal Server Error" "Could not resolve host: github.com"; do
  rm -f "$fz2"; jobs success failure; printf 'tier2\tRun\t2026-11-04T14:48:25Z noise\ntier2\tRun\t2026-11-04T14:48:26Z %s\n' "$pat" > "$T/faillog"
  rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && grep -q "tier2 red is infrastructure: not freezing" "$T/out" && ran_case || fail "red-check: an infra failure ($pat) froze landing or was not reported ($rc): $(cat "$T/out")"
done
rm -f "$fz2"; jobs success failure; printf 'tier2\tRun\t2026-11-04T14:48:26Z tier2: FAILED step=e2e\nerror: unsolved goal\n' > "$T/faillog"
rc_; [ "$rc" = 14 ] && [ -e "$fz2" ] && ! grep -q "infrastructure" "$T/out" && ran_case || fail "red-check: a code failure did not freeze ($rc): $(cat "$T/out")"
: > "$T/faillog"; rm -f "$fz2"; jobs success failure; rc_; [ "$rc" = 14 ] && [ -e "$fz2" ] && ran_case || fail "red-check: an empty failed log did not freeze (fail closed) ($rc)"
rm -f "$fz2"; printf 'tier2\tRun\tfatal: shallow update not allowed\n' > "$T/faillog"; jobs success failure; : > "$fz2"; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: an infra red did not lift an empty marker ($rc)"
printf 'abc123def456\n' > "$fz2"; rc_; [ "$rc" = 14 ] && [ -s "$fz2" ] && ran_case || fail "red-check: an infra red lifted a sha marker written by the revert tooling ($rc)"
: > "$T/faillog"; rm -f "$fz2"; jobs success failure; rc_; [ "$rc" = 14 ] && [ -e "$fz2" ] && ran_case || fail "red-check: setup"
jobs '' ''; rc_; [ "$rc" = 14 ] && ran_case || fail "red-check: the marker did not keep holding while the next run is in progress ($rc)"
jobs '' ''; rc_ --title "fix(ci): x"; [ "$rc" = 0 ] && [ -e "$fz2" ] && ran_case || fail "red-check: a fix did not pass a frozen main (or cleared the marker early) ($rc)"
jobs success success; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: a green Tier 2 did not clear the marker ($rc)"
: > "$T/run"; rc_; [ "$rc" = 0 ] && ran_case || fail "red-check: a main with no completed push run was not fine ($rc)"; printf '77\tabc123def\tfeat: the red one\n' > "$T/run"
touch "$T/ghdown"; rc_; [ "$rc" = 10 ] && grep -q "cannot tell" "$T/out" && ran_case || fail "red-check: an unreachable gh did not fail closed ($rc)"; rm -f "$T/ghdown"
rc_ --bogus; [ "$rc" = 2 ] && ran_case || fail "red-check: a bad option was not 2 ($rc)"
# Tier 1 of main's LATEST push run decides, even while that run is in progress (Tier 2 keeps it open ~8 min after Tier 1 is done); the freeze still reads the latest COMPLETED run.
rm -f "$fz2" "$T/sleeps" "$T/latest" "$T/jobs".* "$T/seq".*; printf '77\tabc123def\tfeat: old\n' > "$T/run"; jobs success success; printf '88\tfff000aaa\tfeat: new\n' > "$T/latest"
jobs88() { printf 'tier1\t%s\ntier2\t\n' "$1" > "$T/jobs.88"; }
jobs88 success; rc_; [ "$rc" = 0 ] && [ ! -e "$T/sleeps" ] && ran_case || fail "red-check: an in-progress run with Tier 1 success was not green without waiting ($rc): $(cat "$T/out")"
: > "$T/faillog"; jobs success failure; jobs88 success; rc_; [ "$rc" = 14 ] && ran_case || fail "red-check: the freeze must still read the latest COMPLETED run's Tier 2 ($rc)"; rm -f "$fz2"; jobs success success
jobs88 failure; rc_; [ "$rc" = 10 ] && grep -q "fff000aaa" "$T/out" && grep -q "Tier 1 of its latest push failed" "$T/out" && ran_case || fail "red-check: an in-progress run with Tier 1 failure was not red ($rc): $(cat "$T/out")"
jobs88 timed_out; rc_; [ "$rc" = 10 ] && ran_case || fail "red-check: an in-progress run with Tier 1 timed_out was not red ($rc)"
jobs88 failure; rc_ --title "fix(ci): x"; [ "$rc" = 0 ] && ran_case || fail "red-check: a fix did not pass a red in-progress Tier 1 ($rc)"
printf '%s\n' '' '' success > "$T/seq.88"   # Tier 1 still running at the first two looks, then success
RED_TIER1_WAIT=60 rc_; [ "$rc" = 0 ] && [ "$(wc -l < "$T/sleeps")" = 2 ] && [ ! -s "$T/seq.88" ] && ran_case || fail "red-check: a pending Tier 1 that turned green was not waited for ($rc, sleeps $(wc -l < "$T/sleeps" 2>/dev/null)): $(cat "$T/out")"
rm -f "$T/sleeps"; printf '%s\n' '' failure > "$T/seq.88"; RED_TIER1_WAIT=60 rc_; [ "$rc" = 10 ] && [ "$(wc -l < "$T/sleeps")" = 1 ] && ran_case || fail "red-check: a pending Tier 1 that turned red was not red after waiting ($rc)"
rm -f "$T/sleeps" "$T/seq.88"; jobs88 ''; RED_TIER1_WAIT=60 rc_; [ "$rc" = 0 ] && [ "$(wc -l < "$T/sleeps")" = 6 ] && [ "$(awk '{s+=$1} END {print s}' "$T/sleeps")" = 60 ] && grep -q "has no finished tier1 job after 60s" "$T/out" && ran_case || fail "red-check: a Tier 1 that never finishes did not wait 60 s then proceed ($rc): $(cat "$T/out")"
rm -f "$T/sleeps" "$T/jobs.88"; printf 'tier2\t\n' > "$T/jobs.88"; RED_TIER1_WAIT=60 rc_; [ "$rc" = 0 ] && [ "$(wc -l < "$T/sleeps")" = 6 ] && ran_case || fail "red-check: a run with no tier1 job did not wait then proceed ($rc)"
rm -f "$T/sleeps" "$T/latest" "$T/jobs.88"; : > "$T/run"; RED_TIER1_WAIT=60 rc_; [ "$rc" = 0 ] && ran_case || fail "red-check: no run at all did not proceed ($rc)"; rm -f "$T/sleeps"
# the watchdog switch: Tier 2 gates landing ONLY while LUNG_WATCHDOG=on; off (unset, empty, anything else) a failed Tier 2 is just a red on CI, and a leftover marker is ignored and deleted. Tier 1 decides regardless.
rm -f "$fz2" "$T/faillog" "$T/jobs.88" "$T/latest"; printf '77\tabc123def\tfeat: the red one\n' > "$T/run"
jobs success failure; rm -f "$T/watchdog"; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: tier2 failed + watchdog unset did not land ($rc): $(cat "$T/out")"
echo off > "$T/watchdog"; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: tier2 failed + watchdog off did not land ($rc): $(cat "$T/out")"
echo on > "$T/watchdog"; rc_; [ "$rc" = 14 ] && [ -e "$fz2" ] && ran_case || fail "red-check: tier2 failed + watchdog on (non-infra) was not frozen ($rc): $(cat "$T/out")"
printf 'tier2\tRun\tfatal: shallow update not allowed\n' > "$T/faillog"; rm -f "$fz2"; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: tier2 infra failure + watchdog on froze ($rc)"; : > "$T/faillog"
: > "$fz2"; echo off > "$T/watchdog"; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: a leftover marker with the watchdog off was not ignored and removed ($rc)"
printf 'abc123def456\n' > "$fz2"; rc_; [ "$rc" = 0 ] && [ ! -e "$fz2" ] && ran_case || fail "red-check: a leftover sha marker with the watchdog off blocked ($rc)"
jobs failure failure; rc_; [ "$rc" = 10 ] && ran_case || fail "red-check: tier1 failed + watchdog off was not red ($rc)"; echo on > "$T/watchdog"; rc_; [ "$rc" = 10 ] && ran_case || fail "red-check: tier1 failed + watchdog on was not red ($rc)"
rm -f "$T/watchdog" "$fz2"; : > "$T/run"; echo on > "$T/watchdog"; printf '77\tabc123def\tfeat: the red one\n' > "$T/run"; jobs success success
echo "red-check: the Tier 2 freeze exists only while LUNG_WATCHDOG=on (off: a failed Tier 2 lands, a leftover marker is deleted); Tier 1 is red either way: ok"
echo "red-check: one definition of red: green and in-progress pass, a red Tier 1 is 10 unless the PR is the fix, a red Tier 2 sets the freeze marker (14) and a green one clears it, an unreachable gh is 10, Tier 1 of the latest push run decides even in progress (a pending one is waited for 60 s, then proceeds), the freeze reads the latest completed run: ok"
# The landing is not finished at the push: GitHub's PR head lags the branch, and --match-head-commit against the old head is refused. After pushing the rebased branch the lander polls
# the PR head until it is the pushed sha (LAND_SYNC_INTERVAL, LAND_SYNC_TIMEOUT), THEN merges; GitHub's Tier 1 on the new head is not a condition. A head that never syncs: close and
# recreate the PR from the same branch, and land that one. (Branches off the old base commit, so main has moved and the lander pushes a rebased head.)
branch_old() { git checkout -q -b "$1" "$base0"; }
for x in o p q r s t u; do branch_old $x; echo $x > $x.txt; commit $x; push $x; done
printf '15 o\n16 p\n17 q\n18 r\n19 s\n20 t\n21 u\n' >> "$T/prs"; jobs success success; rm -f "$fz"
# NO CLOCK DECIDES an outcome here (the flake of main's push 8252118: under the runner's load two slow polls used up a 2 s timeout and the lander recreated a PR that was about to sync):
# a generous timeout where the head must sync (the shim also slows every head poll, so a poll that costs a second still lands: a clock-bound lander fails this), and TIMEOUT=0 where it must
# never sync (the first stale poll gives up at once, however fast or slow the box).
export LAND_SYNC_INTERVAL=0.1 LAND_SYNC_TIMEOUT=120
touch "$T/slowhead"; echo 2 > "$T/stale_n"; : > "$T/gh.calls"; run 15; rm -f "$T/slowhead"
[ "$rc" = 0 ] && [ "$(showf o.txt)" = o ] && [ ! -s "$T/stale_n" -o "$(cat "$T/stale_n")" = 0 ] && [ "$(grep -c 'headRefOid' "$T/gh.calls")" -ge 3 ] && ! grep -q 'pr close\|pr create' "$T/gh.calls" && ran_case || fail "a stale PR head that then synced did not land (after polling, no recreate): $(cat "$T/out"); $(cat "$T/gh.calls")"
[ "$(grep -n 'headRefOid' "$T/gh.calls" | tail -1 | cut -d: -f1)" -lt "$(grep -n 'pr merge' "$T/gh.calls" | cut -d: -f1)" ] && ran_case || fail "o: the merge was not after the head sync"
echo 16 > "$T/neversync"; : > "$T/gh.calls"; LAND_SYNC_TIMEOUT=0 run 16
[ "$rc" = 0 ] && [ "$(showf p.txt)" = p ] && grep -q "^pr close 16" "$T/gh.calls" && grep -q "^pr create .*--head p" "$T/gh.calls" && grep -q "^pr merge 100 " "$T/gh.calls" && grep -q "recreat" "$T/out" && [ "$(jf pr)" = 100 ] && [ "$(jf result)" = landed ] && ran_case || fail "a PR head that never synced was not closed, recreated and landed: $(cat "$T/out"); $(cat "$T/gh.calls")"
grep -q "never synced\|did not sync" "$T/out" && ran_case || fail "p: no plain message about the head that never synced: $(cat "$T/out")"
echo 17 > "$T/neversync"; touch "$T/nocreate"; m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); LAND_SYNC_TIMEOUT=0 run 17
[ "$rc" = 1 ] && [ "$(main)" = "$m0" ] && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ] && grep -q "could not recreate" "$T/out" && ran_case || fail "a failed recreate did not stop without merging: $(cat "$T/out")"
rm -f "$T/neversync" "$T/nocreate"
echo "land: after the push it waits for GitHub's PR head to be the pushed sha (stale then synced lands, merge after the poll); a head that never syncs is closed and recreated from the branch and lands; a failed recreate stops: ok"
# The engine contract for a non-interactive caller (the Action): LAND_NONINTERACTIVE=1 waits for the mutex at most LAND_LOCK_WAIT_MINUTES (LAND_LOCK_WAIT_SECONDS for the test) then exits 15.
LAND_NONINTERACTIVE=1 run 18; [ "$rc" = 0 ] && [ "$(showf r.txt)" = r ] && [ "$(jf result)" = landed ] && ran_case || fail "a non-interactive lander with a free mutex did not land: $(cat "$T/out")"
rm -f "$T/ser.log" "$T/release"; export TIER1_CMD="echo s >> $T/ser.log; for _ in \$(seq 1200); do [ -e $T/release ] && break; sleep 0.05; done; echo e >> $T/ser.log"
"$land" 19 >"$T/o19" 2>&1 & p19=$!; waitfor '[ -s "$T/ser.log" ]' && ran_case || fail "the holder never reached Tier 1"
m0=$(main); LAND_NONINTERACTIVE=1 LAND_LOCK_WAIT_SECONDS=1 run 20
[ "$rc" = 15 ] && [ "$(jf result)" = busy ] && grep -q "lander busy" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a non-interactive lander did not give up on a held mutex with exit 15: $rc $(cat "$T/out")"
touch "$T/release"; wait $p19 && ran_case || fail "the holder did not land: $(cat "$T/o19")"
export TIER1_CMD='test ! -e BAD && echo "trust ledger: 23 entries (stub)"'; LAND_NONINTERACTIVE=1 run 20; [ "$rc" = 0 ] && [ "$(showf t.txt)" = t ] && ran_case || fail "the lander that was busy did not land on the next call: $(cat "$T/out")"
run 99; [ "$rc" = 2 ] && [ "$(jf result)" = error ] && ran_case || fail "an unknown PR was not exit 2 with a JSON last line ($rc): $(cat "$T/out")"
echo "land: the engine contract: exit 0 landed, 10 blocked-red, 11 conflict, 12 gate-diff, 13 tier1, 14 held, 15 busy (LAND_NONINTERACTIVE gives up on the mutex), 2 bad input; the last line is JSON (pr, sha, tier1_seconds, handler_mass, specified_share, result): ok"
# a freeze healed by a revert (no fix lands): the next lander sees main green again; the log says red, then reverted
git fetch -q origin; git checkout -q --detach origin/main; branch v; echo v > v.txt; commit v; push v; printf '22 v\n' >> "$T/prs"
jobs success failure; : > "$T/faillog"; run 22; [ "$rc" = 14 ] && grep -q "main is frozen" "$T/out" && ran_case || fail "a freeze did not stop PR 22: $(cat "$T/out")"
jobs success success; run 22; [ "$rc" = 0 ] && [ "$(showf v.txt)" = v ] && ran_case || fail "PR 22 did not land once the freeze was healed: $(cat "$T/out")"
# the conformance: the decisions the real script logged (every scenario above) are the spec's (LungSpec.Lander.step); a mutated log is not
[ -x "$check" ] && ran_case || fail "lung-check is not built"
"$check" --replay-land "$LAND_LOG" >"$T/replay" 2>&1 && ran_case || fail "the real log does not conform to the spec: $(cat "$T/replay")"
for k in refuse:frozen refuse:busy refuse:tier1Failed '"event":"main_ci"' '"event":"revert_done"' '"fix":true'; do grep -qF "$k" "$LAND_LOG" && ran_case || fail "the log lacks a decision class ($k): $(cat "$LAND_LOG")"; done
mut() { sed "$1" "$LAND_LOG" > "$T/mutated"; if "$check" --replay-land "$T/mutated" >/dev/null 2>&1; then fail "a mutated log was accepted ($2)"; fi; }
mut 's/"action":"refuse:frozen"/"action":"acquire"/' "a frozen refusal turned into a grant"
mut 's/"action":"refuse:tier1Failed"/"action":"land"/' "a failed Tier 1 turned into a landing"
mut 's/"action":"refuse:busy"/"action":"acquire"/' "a busy refusal turned into a second writer"
mut '/"event":"main_ci"/d' "the red verdicts deleted: a refusal with no cause"
mut '0,/"event":"tier1","id":"1"/{/"event":"tier1","id":"1"/d}' "a landing with its verdict deleted"
echo "land: the real script's decision log replays through LungSpec.Lander.step ($(wc -l < "$LAND_LOG") lines: busy, tier1 failure, red main, freeze, fix, revert), five mutated logs are rejected: ok"

# --- base certificates and the delta evaluator (scripts/certify.py): a PR whose head carries a certificate lands WITHOUT Tier 1 when main has not moved, or moved only
# in Lean modules on no import path of the submission's; the stand-in Tier 1 now FAILS (and records that it ran), so landing without it proves it did not run.
certify=$(cd "$(dirname "$land")" && pwd)/certify.py; printf 'ok   scripts/stub.sh (0 s)\n' > "$T/suitelog"
export TIER1_CMD="touch $T/t1ran; exit 9"
cert() { git fetch -q origin; python3 "$certify" emit --log "$T/suitelog" --seconds 1 --id "$1" >/dev/null 2>&1; }   # on the checked-out branch
mvmain() { git fetch -q origin; git checkout -q -b mv2 origin/main; "$@"; commit mv2; git push -q origin mv2:main; git checkout -q --detach origin/main; git branch -q -D mv2; git fetch -q origin; }
mkdir -p impl/Lung; git checkout -q --detach origin/main
mvmain sh -c 'printf "p1\np2\np3\n" > impl/Lung/P.lean; printf "import Lung.R\n" > impl/Lung/Q.lean; echo r > impl/Lung/R.lean; echo s > impl/Lung/S.lean'
certbranch() { branch "$1"; sh -c "$2"; commit "$1"; cert "$3"; push "$1"; }
certbranch ch 'echo 1 > impl/Lung/H.lean' pr41
certbranch ci 'echo 1 > impl/Lung/I.lean' pr42; hi=$(git rev-parse refs/remotes/origin/ci); fi=.git/certificates/$hi.json; jq '.diff_hash=("0"*64)' "$fi" > "$T/t" && mv "$T/t" "$fi"
certbranch cj 'echo 1 > impl/Lung/J.lean' pr43; hj=$(git rev-parse refs/remotes/origin/cj); fj=.git/certificates/$hj.json; jq --arg b "$(git rev-parse refs/remotes/origin/g)" '.base_sha=$b' "$fj" > "$T/t" && mv "$T/t" "$fj"
printf "41 ch\n42 ci\n43 cj\n44 ck\n45 cl\n46 cm\n" >> "$T/prs"
m0=$(main); run 42; [ "$rc" = 1 ] && grep -q "tampered" "$T/out" && [ "$(main)" = "$m0" ] && [ ! -e "$T/t1ran" ] && ran_case || fail "a tampered certificate (diff_hash) was not refused: $(cat "$T/out")"
run 43; [ "$rc" = 1 ] && grep -q "another base" "$T/out" && [ "$(main)" = "$m0" ] && [ ! -e "$T/t1ran" ] && ran_case || fail "a certificate for another base was not refused: $(cat "$T/out")"
# 8: main has not moved since the base: lands, Tier 1 never ran, the trailer names the certificate
run 41; [ "$rc" = 0 ] && grep -q "delta empty: certificate valid" "$T/out" && grep -q "merged" "$T/out" && [ ! -e "$T/t1ran" ] && [ "$(showf impl/Lung/H.lean)" = 1 ] && ran_case || fail "an empty delta did not land without Tier 1: $(cat "$T/out")"
h8=$(sha256sum .git/certificates/$(git rev-parse refs/remotes/origin/ch).json | cut -d' ' -f1); grep -q "pr merge.*Base-Certificate: $h8" "$T/gh.calls" && ran_case || fail "the squash commit lacks Base-Certificate: $h8"
# k edits P.lean, l edits Q.lean (imports R), m edits S.lean (alone); then main moves: P.lean (other lines) and R.lean
certbranch ck 'sed -i 3s/p3/k3/ impl/Lung/P.lean' pr44; certbranch cl 'echo l >> impl/Lung/Q.lean' pr45; certbranch cm 'echo m >> impl/Lung/S.lean' pr46
mvmain sh -c 'sed -i 1s/p1/mv1/ impl/Lung/P.lean; echo r2 >> impl/Lung/R.lean'; m1=$(main)
run 44; [ "$rc" = 13 ] && grep -q "overlap" "$T/out" && grep -q "Tier 1 fails" "$T/out" && [ -e "$T/t1ran" ] && [ "$(main)" = "$m1" ] && ran_case || fail "a stale certificate whose delta overlaps (same file) was fast-forwarded: $(cat "$T/out")"
rm -f "$T/t1ran"; run 45; [ "$rc" = 13 ] && grep -q "overlap" "$T/out" && [ -e "$T/t1ran" ] && [ "$(main)" = "$m1" ] && ran_case || fail "a stale certificate whose delta overlaps (import path) was fast-forwarded: $(cat "$T/out")"
rm -f "$T/t1ran"; run 46; [ "$rc" = 0 ] && grep -q "delta empty: certificate valid" "$T/out" && [ ! -e "$T/t1ran" ] && [ "$(showf impl/Lung/S.lean)" = "$(printf 's\nm')" ] && ran_case || fail "a stale certificate with a disjoint delta did not land without Tier 1: $(cat "$T/out")"
echo "land: a certified PR lands without Tier 1 when the delta is empty or disjoint (the trailer names the certificate); a tampered certificate, another base and an overlapping delta (same file, import path) are refused or run the full Tier 1"
# HOLD (PRs 71-73; the red-main state is reset first):
jobs success success; rm -f "$fz"
# HOLD: a hold set mid-landing (from Tier 1) stops the merge; a release lets it land; another PR's hold does not stop this one; a global hold stops all
branch h1; echo h1 > h1.txt; commit h1; push h1; branch h2; echo h2 > h2.txt; commit h2; push h2; branch h3; echo h3 > h3.txt; commit h3; push h3
printf '71 h1\n72 h2\n73 h3\n' >> "$T/prs"; hold="$T/work/.git/lung-land-hold"
export TIER1_CMD="$land --hold 71 'steer: stop' >/dev/null"
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); run 71
[ "$rc" = 1 ] && grep -q "HOLD in force.*steer: stop" "$T/out" && [ "$(main)" = "$m0" ] && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ] && ran_case || fail "a hold set mid-landing did not stop the merge: $(cat "$T/out")"
export TIER1_CMD=true; run 71; [ "$rc" = 1 ] && grep -q "HOLD in force" "$T/out" && ran_case || fail "a held PR was not stopped at the start: $(cat "$T/out")"
"$land" --release 71 >/dev/null; run 71; [ "$rc" = 0 ] && [ "$(showf h1.txt)" = h1 ] && ran_case || fail "a released PR did not land: $(cat "$T/out")"
"$land" --hold 99 "other" >/dev/null; run 72; [ "$rc" = 0 ] && [ "$(showf h2.txt)" = h2 ] && ran_case || fail "a hold for another PR stopped this one: $(cat "$T/out")"
"$land" --release 99 >/dev/null; "$land" --hold "all stop" >/dev/null; m0=$(main); run 73
[ "$rc" = 1 ] && grep -q "all stop" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a global hold did not stop: $(cat "$T/out")"
"$land" --release >/dev/null; [ ! -e "$hold" ] && ran_case || fail "release left the marker"; run 73; [ "$rc" = 0 ] && ran_case || fail "land after global release: $(cat "$T/out")"
echo "land: a hold (even set mid-landing) stops the merge; a release lets it land; another PR's hold is ignored; a global hold stops all: ok"
# The Action lander's switch (docs/ci/README.md): while the repo variable LUNG_LANDER is `action`, an interactive scripts/land refuses (exit 1, nothing merged) unless --fallback; the Action's own call
# (LAND_NONINTERACTIVE=1) is the lander; the env var overrides the variable; an unreadable variable counts as observe. LAND_EXPECT_HEAD pins the head the Action evaluated.
# --dry-run (observe mode) runs everything up to the merge and exits: 0 + result would-land is the decision to land, any other exit is the decision to stop; it pushes nothing, merges nothing, and the switch never refuses it.
git fetch -q origin; jobs success success; export TIER1_CMD='test ! -e BAD && echo "trust ledger: 23 entries (stub)"'
for x in sa sb sc sd se sf sg; do branch $x; echo $x > $x.txt; commit $x; push $x; done; branch sbad; touch BAD; commit sbad; push sbad
printf '80 sa\n81 sb\n82 sc\n83 sd\n84 se\n85 sf\n86 sg\n87 sbad\n' >> "$T/prs"; echo action > "$T/var"; m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls")
run 80; [ "$rc" = 1 ] && grep -q "LUNG_LANDER is action" "$T/out" && grep -q -- "--fallback 80" "$T/out" && nomerge && ran_case || fail "an interactive lander ran while the Action lander is active: $(cat "$T/out")"
run --fallback 80; [ "$rc" = 0 ] && grep -q "FALLBACK" "$T/out" && [ "$(showf sa.txt)" = sa ] && ran_case || fail "--fallback did not land while the switch is action: $(cat "$T/out")"
LAND_NONINTERACTIVE=1 run 81; [ "$rc" = 0 ] && [ "$(showf sb.txt)" = sb ] && ran_case || fail "the Action's own call (LAND_NONINTERACTIVE=1) was refused: $(cat "$T/out")"
echo observe > "$T/var"; run 82; [ "$rc" = 0 ] && [ "$(showf sc.txt)" = sc ] && ran_case || fail "a variable that is not action refused the interactive lander: $(cat "$T/out")"
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); LUNG_LANDER=action run 83; [ "$rc" = 1 ] && grep -q "LUNG_LANDER is action" "$T/out" && nomerge && ran_case || fail "the env var did not override the variable: $(cat "$T/out")"
echo action > "$T/var"; LUNG_LANDER=observe run 83; [ "$rc" = 0 ] && [ "$(showf sd.txt)" = sd ] && ran_case || fail "LUNG_LANDER=observe in the env did not override an action variable: $(cat "$T/out")"
touch "$T/ghdown"; rm -f "$T/run" "$T/jobs"; run 84; grep -q "cannot read the LUNG_LANDER switch" "$T/out" && ran_case || fail "an unreadable switch was silent: $(cat "$T/out")"; rm -f "$T/ghdown"; printf '77\tabc123def\tfeat: x\n' > "$T/run"; jobs success success
echo action > "$T/var"; m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); se0=$(git ls-remote origin refs/heads/se | cut -f1)
LAND_NONINTERACTIVE=1 run --dry-run 84; [ "$rc" = 0 ] && [ "$(jf result)" = would-land ] && grep -q "dry run: would land" "$T/out" && nomerge && [ "$(git ls-remote origin refs/heads/se | cut -f1)" = "$se0" ] && ran_case || fail "--dry-run did not decide would-land, or did something: $(cat "$T/out")"
run --dry-run 84; [ "$rc" = 0 ] && [ "$(jf result)" = would-land ] && ran_case || fail "the switch refused a --dry-run: $(cat "$T/out")"
run --dry-run 87; [ "$rc" = 13 ] && [ "$(jf result)" = tier1 ] && nomerge && ran_case || fail "--dry-run did not decide stop (exit 13, tier1) for a failing Tier 1: $rc $(cat "$T/out")"
jobs failure failure; run --dry-run 85; [ "$rc" = 10 ] && [ "$(jf result)" = blocked-red ] && nomerge && ran_case || fail "--dry-run did not decide stop on a red main: $rc $(cat "$T/out")"
jobs success success; run 85; [ "$rc" = 1 ] && grep -q "LUNG_LANDER is action" "$T/out" && ran_case || fail "the dry-run exemption leaked to a real run: $(cat "$T/out")"
echo observe > "$T/var"
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); LAND_EXPECT_HEAD=0000000000000000000000000000000000000000 run 85
[ "$rc" = 1 ] && grep -q "that was evaluated" "$T/out" && nomerge && ran_case || fail "a head that is not the one evaluated was landed: $(cat "$T/out")"
LAND_EXPECT_HEAD=$(git ls-remote origin refs/heads/sf | cut -f1) run 85; [ "$rc" = 0 ] && [ "$(showf sf.txt)" = sf ] && ran_case || fail "the evaluated head was refused: $(cat "$T/out")"
# the gate-defining set: a diff that touches none never runs the suite; one that touches it lands only when the suite passes on the proposed tree (exit 12 otherwise: nothing merged)
[ ! -e "$T/rel.calls" ] && ran_case || fail "the relabel-attack suite ran for diffs that touch no gate-defining file: $(cat "$T/rel.calls")"
branch at1; echo at1 > at1.txt; commit at1; push at1; branch at2; echo at2 > at2.txt; commit at2; push at2; branch at3; echo at3 > at3.txt; commit at3; push at3
printf '90 at1\n91 at2\n92 at3\n' >> "$T/prs"; echo "scripts/ClosureGate.lean" > "$T/touched"
m0=$(main); n=$(grep -c 'pr merge' "$T/gh.calls"); echo 1 > "$T/rel.rc"; run 90
[ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && grep -q "relabel-attack suite fails on the proposed gates" "$T/out" && grep -q "gate-defining files touched (scripts/ClosureGate.lean)" "$T/out" && nomerge && grep -qx -- "--tree . --base origin/main" "$T/rel.calls" && ran_case || fail "a diff whose attack suite fails was not stopped (exit 12): $rc $(cat "$T/out")"
echo 0 > "$T/gdi.rc"; echo 1 > "$T/gdi.rc"; rm -f "$T/rel.calls"; run 91
[ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && grep -q "gate-file diff is not acceptable" "$T/out" && nomerge && [ ! -e "$T/rel.calls" ] && ran_case || fail "a gate-file diff that is not acceptable was not stopped before the suite: $rc $(cat "$T/out")"
echo 0 > "$T/gdi.rc"; echo 0 > "$T/rel.rc"; run 92
[ "$rc" = 0 ] && [ "$(jf result)" = landed ] && [ "$(showf at3.txt)" = at3 ] && grep -q "relabel-attack suite: PASS relabel-attacks: stub" "$T/out" && ran_case || fail "a gate-defining diff whose attack suite passes did not land: $rc $(cat "$T/out")"
rm -f "$T/touched"
ran_done test_land
echo "land: the Action switch (--fallback, LAND_NONINTERACTIVE, env override, unreadable = observe), --dry-run (would-land / stop, nothing pushed or merged, never refused) and the pinned head (LAND_EXPECT_HEAD): ok"
