#!/usr/bin/env bash
# Tier 1: scripts/land-queue (the batch cycle of docs/decisions/0012-land-direct.md, measured in 0013-tier1-speed.md) can land a group behind ONE Tier 1 and can eject. Against a local bare remote (denyNonFastForwards, an update hook that
# records every ref update), a gh shim for scripts/red-check, a stand-in Tier 1 (fails when BAD exists, or when X and Y exist together; counts its runs), stand-in regenerators, and the REAL scripts/land-direct:
#  five spooled entries land in arrival order, one Tier 1, linear, each settled with its own commit, only main updated; a conflicting entry is ejected naming the file and the others land; ONE bad entry among eight is bisected out
#  (the runs stay within c*(ceil(log2 n)+1)+1) and the other seven land in order, the culprit never on main; a pair that fails only together ejects the LATER one; three 60-line entries (180 production lines) land together though no
#  single 160-line entry is admitted; a bad subject is refused at enqueue and spooled nowhere; a hold marker and a red main settle entries (a fix(ci): entry passes red); a dry run pushes nothing; no verdict from the lander leaves entries
#  PENDING; two waiting workers race for the lock and both land (leaderless); --stats reports commits per hour, p90 commit-to-main, group size and bisect rate; the script has no force and no daemon.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
unset LUNG_SELECT LUNG_SELECT_BASE LAND_LOCK_HELD
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
lq=$(pwd)/scripts/land-queue; repo=$(pwd)
fail() { echo "tier1: land-queue: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; export T
bad=$(grep -v '^[[:space:]]*#' "$lq" | grep -E -- '--force|--mirror|--delete|push[^|;&]* -f |push[^|;&]* \+|git[^|;&]* push|daemon|nohup|setsid|disown' || true)
[ -z "$bad" ] && ran_case || fail "scripts/land-queue pushes, forces or starts a daemon itself (only land-direct pushes): $bad"
git init -q --bare -b main "$T/remote.git"; git -C "$T/remote.git" config receive.denyNonFastForwards true
printf '#!/bin/sh\necho "$1 $2 $3" >> "$T/updates"\n' > "$T/remote.git/hooks/update"; chmod +x "$T/remote.git/hooks/update"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
printf '# generated\nbase.txt\nmaps.txt\n' > scripts_generated.txt; mkdir -p scripts; mv scripts_generated.txt scripts/generated-paths.txt; : > maps.txt; echo base > base.txt; printf 'line1\nline2\nline3\n' > code.txt
printf 'handler_mass 9\nhandler_mass_target 5\n' > scripts/closure-baseline.txt
git add -A; git commit -qm "feat(test): base" -m "Task-ID: t-base
Agent-Run: j-base"; git push -q origin HEAD:main
for w in 2 3 4 5 6 7 8 9; do git worktree add -q -b w$w "$T/w$w" main; done   # more workers on the SAME git common dir (all lung workers share roger's)
common=$(git rev-parse --path-format=absolute --git-common-dir)
cat > "$T/tier1.sh" <<'SH'
test ! -e BAD || { echo "BAD exists" >&2; exit 1; }
{ test ! -e X || test ! -e Y; } || { echo "X and Y together" >&2; exit 1; }
n=$(cat $T/t1n 2>/dev/null || echo 0); echo $((n + 1)) > $T/t1n
echo "${LAND_LOCK_HELD-unset}" >> $T/lock.seen
echo "ok   scripts/stub.sh (0 s)"; echo "closure gate: spec 4 | refined 0 | handler 9 | boundary 0 | unverified 1 | total 14 | deciding 5 (1 defs, 35.71% of executed) | specified share 25.28% (floor 25.00%)"
SH
printf 'true\n' > "$T/regen.sh"; printf '{ printf "%%s\\n" t_*.txt | grep -v "[*]" || true; } > maps.txt\n' > "$T/gens.sh"
cat > "$T/gh" <<'SH'
#!/bin/bash
case "$1 $2" in
  "variable get") [ -s $T/watchdog ] && cat $T/watchdog || { echo "gh: HTTP 404: Not Found" >&2; exit 1; };;
  "run list") cat $T/latest 2>/dev/null || true;;
  "run view") case "$*" in *--log-failed*) cat $T/faillog 2>/dev/null || true;; *) cat $T/jobs 2>/dev/null || true;; esac;;
esac
SH
chmod +x "$T/gh"; printf '#!/bin/sh\n:\n' > "$T/sleep"; chmod +x "$T/sleep"; printf '#!/bin/sh\necho "PASS relabel-attacks: stub"\n' > "$T/rel"; chmod +x "$T/rel"
printf "# header\n" > "$T/kf.txt"; : > "$T/protected.txt"
export RED_SLEEP="$T/sleep" RED_TIER1_WAIT=0 GH="$T/gh" TIER1_CMD="sh $T/tier1.sh" REGEN_CMD="sh $T/regen.sh" GEN_CMD="sh $T/gens.sh" RELABEL_CMD="$T/rel" KNOWN_FLAKY="$T/kf.txt" PROTECTED_PATHS_FILE="$T/protected.txt"
export LAND_DIRECT_LOG="$T/direct.jsonl" LAND_QUEUE_LOG="$T/queue.jsonl" LAND_LOCK_WAIT_SECONDS=60 LAND_QUEUE_POLL=0.2
trl() { printf 'Task-ID: t-%s\nAgent-Run: journal-%s' "$1" "$1"; }
wdir() { [ "$1" = 1 ] && echo "$T/work" || echo "$T/w$1"; }
# commit NAME [WORKER] [FILE]: in a worker's worktree, a fresh branch off origin/main with one commit adding FILE (default NAME.txt)
commit() { local d; d=$(wdir "${2:-1}"); git -C "$d" fetch -q origin; git -C "$d" checkout -q -B "b-$1" origin/main; echo "$1" > "$d/${3:-$1.txt}"; git -C "$d" add -A; git -C "$d" commit -qm "feat(test): $1" -m "$(trl "$1")"; }
enq() { local d; d=$(wdir "$1"); shift; ( cd "$d" && "$lq" enqueue --no-wait "$@" ) > "$T/enq.out" 2> "$T/enq.err" && enc=0 || enc=$?; eid=$(sed -n 's/.*"id":"\([^"]*\)".*/\1/p' "$T/enq.out"); }
cycle() { "$lq" cycle "$@" > "$T/cyc.out" 2> "$T/cyc.err" && crc=0 || crc=$?; }
res() { sed -n "s/.*\"$2\": *\"\\{0,1\\}\\([^\",}]*\\).*/\\1/p" "$common/land-queue/$1/result.json" | sed -n 1p; }   # res ID FIELD
main() { git ls-remote origin refs/heads/main | cut -f1; }
rgit() { git --git-dir="$T/remote.git" "$@"; }
t1n() { cat "$T/t1n" 2>/dev/null || echo 0; }
subjects() { rgit log --reverse --format=%s "$1..main" | paste -sd,; }
cd "$T/work"
# 1. five spooled entries: one cycle, one Tier 1, arrival order, linear, each with its own commit, only main updated
m0=$(main); : > "$T/updates"; rm -f "$T/t1n"; ids=()
for i in 1 2 3 4 5; do commit "a$i" "$i"; enq "$i"; [ "$enc" = 0 ] && [ -n "$eid" ] && ran_case || fail "enqueue a$i failed (exit $enc): $(cat "$T/enq.err")"; ids+=("$eid"); sleep 0.01; done
[ "$(printf '%s\n' "${ids[@]}" | LC_ALL=C sort | paste -sd,)" = "$(printf '%s\n' "${ids[@]}" | paste -sd,)" ] && ran_case || fail "the ids are not in arrival order"
[ "$(main)" = "$m0" ] && ran_case || fail "enqueue moved main (a spool is not a landing)"
cycle; [ "$crc" = 0 ] && ran_case || fail "cycle 1 failed (exit $crc): $(cat "$T/cyc.err")"
[ "$(subjects "$m0")" = "feat(test): a1,feat(test): a2,feat(test): a3,feat(test): a4,feat(test): a5" ] && ran_case || fail "1: not the five entries in arrival order: $(subjects "$m0")"
[ "$(t1n)" = 1 ] && ran_case || fail "1: five entries cost $(t1n) Tier 1 runs, not one"
[ -z "$(rgit rev-list --merges main)" ] && [ -z "$(awk '$1 != "refs/heads/main"' "$T/updates")" ] && ran_case || fail "1: not linear, or a ref other than main was updated: $(cat "$T/updates")"
for k in 0 1 2 3 4; do [ "$(res "${ids[$k]}" result)" = landed ] && [ "$(res "${ids[$k]}" exit)" = 0 ] && ran_case || fail "1: entry $k not settled landed: $(cat "$common/land-queue/${ids[$k]}/result.json")"
  [ "$(res "${ids[$k]}" sha)" = "$(rgit log --reverse --format=%H "$m0..main" | sed -n "$((k + 1))p")" ] && ran_case || fail "1: entry $k's sha is not its own commit on main"; done
[ -z "$(find "$common/land-queue" -name '.result.tmp' -o -name '.tmp-*' | LC_ALL=C sort)" ] && ran_case || fail "1: a half-written result or spool entry is left behind"
cycle; [ "$crc" = 0 ] && [ "$(t1n)" = 1 ] && ran_case || fail "1: a cycle with nothing pending ran Tier 1 (exit $crc)"
# 2. conflict: the later of two entries editing one line is ejected naming the file; its neighbours land; still one Tier 1
m0=$(main); rm -f "$T/t1n"; commit c1 2 code.txt; d=$T/w2; echo "one" > "$d/code.txt"; git -C "$d" commit -qam "feat(test): c1 edit" -m "$(trl c1e)"; enq 2; id1=$eid
commit c2 3; enq 3; id2=$eid; d=$T/w4; git -C "$d" fetch -q origin; git -C "$d" checkout -q -B b-c3 origin/main; echo "other" > "$d/code.txt"; git -C "$d" commit -qam "feat(test): c3" -m "$(trl c3)"; enq 4; id3=$eid
commit c4 5; enq 5; id4=$eid
cycle; [ "$crc" = 0 ] && ran_case || fail "2: cycle failed: $(cat "$T/cyc.err")"
[ "$(res "$id1" result)" = landed ] && [ "$(res "$id2" result)" = landed ] && [ "$(res "$id4" result)" = landed ] && ran_case || fail "2: the neighbours of a conflict did not land"
[ "$(res "$id3" result)" = conflict ] && [ "$(res "$id3" exit)" = 11 ] && [[ "$(res "$id3" detail)" == *code.txt* ]] && [ "$(res "$id3" sha)" = null ] && ran_case || fail "2: the conflicting entry was not ejected naming code.txt: $(cat "$common/land-queue/$id3/result.json")"
[ "$(t1n)" = 1 ] && [ "$(subjects "$m0")" = "feat(test): c1,feat(test): c1 edit,feat(test): c2,feat(test): c4" ] && ran_case || fail "2: wrong landing: runs $(t1n), $(subjects "$m0")"
# 3. ONE bad entry among eight: bisected out; the seven land in order; the culprit is never on main; the runs stay within c*(ceil(log2 n)+1)+1
m0=$(main); rm -f "$T/t1n"; ids=()
for i in 1 2 3 4 5 6 7 8; do if [ "$i" = 5 ]; then commit "f$i" "$i" BAD; else commit "f$i" "$i"; fi; enq "$i"; ids+=("$eid"); sleep 0.01; done
cycle; [ "$crc" = 0 ] && ran_case || fail "3: cycle failed (exit $crc): $(cat "$T/cyc.err")"
[ "$(res "${ids[4]}" result)" = tier1 ] && [ "$(res "${ids[4]}" exit)" = 13 ] && [ "$(res "${ids[4]}" sha)" = null ] && [ -s "$common/land-queue/${ids[4]}/verify.log" ] && ran_case || fail "3: the culprit was not ejected with tier1 and its log: $(cat "$common/land-queue/${ids[4]}/result.json")"
[ "$(subjects "$m0")" = "feat(test): f1,feat(test): f2,feat(test): f3,feat(test): f4,feat(test): f6,feat(test): f7,feat(test): f8" ] && ran_case || fail "3: not the seven good entries in arrival order: $(subjects "$m0")"
[ -z "$(rgit ls-tree --name-only main | grep -x BAD || true)" ] && ran_case || fail "3: the culprit is on main"
[ "$(t1n)" -le 4 ] && ran_case || fail "3: $(t1n) passing Tier 1 runs; only the landing run passes (the failing ones exit before counting)"
nr=$(sed -n 's/.*"kind":"cycle".*"runs":\([0-9]*\).*/\1/p' "$T/queue.jsonl" | tail -n 1); [ "$nr" -le $((1 * (3 + 1) + 1)) ] && ran_case || fail "3: $nr land-direct runs for one culprit in eight (bound c*(ceil(log2 n)+1)+1 = 5)"
for k in 0 1 2 3 5 6 7; do [ "$(res "${ids[$k]}" result)" = landed ] && ran_case || fail "3: good entry $k not landed"; done
# 4. a pair that fails only together: the LATER one is ejected, the earlier and the third land
m0=$(main); commit p1 2 X; enq 2; i1=$eid; commit p2 3 Y; enq 3; i2=$eid; commit p3 4; enq 4; i3=$eid
cycle; [ "$crc" = 0 ] && [ "$(res "$i1" result)" = landed ] && [ "$(res "$i2" result)" = tier1 ] && [ "$(res "$i3" result)" = landed ] && ran_case || fail "4: the later of a failing pair was not the one ejected (exit $crc): $(cat "$common/land-queue/$i2/result.json")"
[ "$(subjects "$m0")" = "feat(test): p1,feat(test): p3" ] && ran_case || fail "4: $(subjects "$m0")"
git -C "$T/work" fetch -q origin; git -C "$T/work" checkout -q -B resubmit origin/main   # the culprit resubmits on the new main: now it conflicts with nothing and fails alone (X exists on main): proof that main stays green
# 5. the size budget is per ENTRY: 160 production lines in one commit is refused at enqueue, three entries of 60 land together
mkdir -p "$T/w2/impl" "$T/w3/impl" "$T/w4/impl"; q0=$(find "$common/land-queue" -mindepth 1 -maxdepth 1 | LC_ALL=C sort | wc -l)
git -C "$T/w2" fetch -q origin; git -C "$T/w2" checkout -q -B b-big origin/main; mkdir -p "$T/w2/impl"; seq 1 160 > "$T/w2/impl/big.lean"; git -C "$T/w2" add -A; git -C "$T/w2" commit -qm "feat(test): big" -m "$(trl big)"; enq 2
[ "$enc" = 1 ] && grep -q "Diff-Budget" "$T/enq.err" && [ "$(find "$common/land-queue" -mindepth 1 -maxdepth 1 | LC_ALL=C sort | wc -l)" = "$q0" ] && ran_case || fail "5: 160 production lines were admitted or spooled (exit $enc): $(cat "$T/enq.err")"
m0=$(main); ids=(); for i in 2 3 4; do d=$T/w$i; git -C "$d" fetch -q origin; git -C "$d" checkout -q -B b-s$i origin/main; mkdir -p "$d/impl"; seq 1 60 > "$d/impl/s$i.lean"; git -C "$d" add -A; git -C "$d" commit -qm "feat(test): s$i" -m "$(trl s$i)"; enq $i; ids+=("$eid"); done
cycle; [ "$crc" = 0 ] && [ "$(subjects "$m0")" = "feat(test): s2,feat(test): s3,feat(test): s4" ] && ran_case || fail "5: three 60-line entries (180 lines) did not land together (exit $crc): $(cat "$T/cyc.err")"
# 6. a bad subject is refused at enqueue and spooled nowhere
q0=$(find "$common/land-queue" -mindepth 1 -maxdepth 1 | LC_ALL=C sort | wc -l); d=$T/w5; git -C "$d" checkout -q -B b-bad origin/main; echo bad > "$d/bad.txt"; git -C "$d" add -A; git -C "$d" commit -qm "update stuff" -m "$(trl bad)"; enq 5
[ "$enc" = 1 ] && grep -q "Conventional" "$T/enq.err" && [ "$(find "$common/land-queue" -mindepth 1 -maxdepth 1 | LC_ALL=C sort | wc -l)" = "$q0" ] && ran_case || fail "6: a bad subject was spooled (exit $enc)"
# 7. a hold marker settles every entry held (14) and lands nothing; then released, new entries land
m0=$(main); commit h1 2; enq 2; i1=$eid; echo "owner says wait" > "$common/lung-land-hold"; cycle; rm -f "$common/lung-land-hold"
[ "$(res "$i1" result)" = held ] && [ "$(res "$i1" exit)" = 14 ] && [ "$(main)" = "$m0" ] && ran_case || fail "7: a hold did not stop the cycle (exit $crc): $(cat "$common/land-queue/$i1/result.json" 2>/dev/null)"
# 8. a red main blocks a feature entry (10) and lets a fix(ci): entry through
printf '5\tabc123abc123\tfeat: broke it\n' > "$T/latest"; printf 'tier1\tfailure\ntier2\t\n' > "$T/jobs"; m0=$(main)
commit r1 2; enq 2; i1=$eid; d=$T/w3; git -C "$d" fetch -q origin; git -C "$d" checkout -q -B b-fix origin/main; echo fx > "$d/fx.txt"; git -C "$d" add -A; git -C "$d" commit -qm "fix(ci): green again" -m "$(trl fx)"; enq 3; i2=$eid
cycle; [ "$(res "$i1" result)" = blocked-red ] && [ "$(res "$i1" exit)" = 10 ] && [ "$(res "$i2" result)" = landed ] && [ "$(subjects "$m0")" = "fix(ci): green again" ] && ran_case || fail "8: red main: a feature entry was not blocked or the fix was not landed (exit $crc): $(cat "$common/land-queue/$i1/result.json") $(cat "$common/land-queue/$i2/result.json")"
rm -f "$T/latest" "$T/jobs"
# 9. a dry run builds and verifies but pushes nothing
m0=$(main); commit d1 2; enq 2; i1=$eid; cycle --dry-run; [ "$crc" = 0 ] && [ "$(res "$i1" result)" = would-land ] && [ "$(main)" = "$m0" ] && ran_case || fail "9: a dry run did not settle would-land without pushing (exit $crc): $(cat "$T/cyc.err")"
# 10. no verdict from the lander (it cannot push, exit 1): the entry stays PENDING, and the next cycle lands it
m0=$(main); commit n1 2; enq 2; i1=$eid; printf '#!/bin/sh\necho "land-direct: the push was refused three times" >&2; exit 1\n' > "$T/ld-stub"; chmod +x "$T/ld-stub"
LAND_DIRECT="$T/ld-stub" cycle; [ "$crc" = 1 ] && [ ! -e "$common/land-queue/$i1/result.json" ] && [ "$(main)" = "$m0" ] && ran_case || fail "10: no verdict settled an entry or the cycle did not say so (exit $crc)"
i0=$(ls -1 "$common/land-queue" | grep -c . || true); cycle; [ "$crc" = 0 ] && [ "$(res "$i1" result)" = landed ] && ran_case || fail "10: the pending entry did not land in the next cycle (exit $crc): $(cat "$T/cyc.err")"
# 11. leaderless: two workers wait in `enqueue`; whoever gets the lock runs the cycle for both; no daemon exists
m0=$(main); commit l1 2; commit l2 3; rm -f "$T/t1n"
( cd "$T/w2" && timeout 200 "$lq" enqueue ) > "$T/o1" 2>/dev/null & pa=$!
( cd "$T/w3" && timeout 200 "$lq" enqueue ) > "$T/o2" 2>/dev/null & pb=$!
wait $pa && wait $pb && ran_case || fail "11: a waiting worker did not exit 0: $(cat "$T/o1" "$T/o2")"
[ "$(tail -n 1 "$T/o1" | sed -n 's/.*"result":"\([a-z-]*\)".*/\1/p')" = landed ] && [ "$(tail -n 1 "$T/o2" | sed -n 's/.*"result":"\([a-z-]*\)".*/\1/p')" = landed ] && [ "$(rgit rev-list --count "$m0..main")" = 2 ] && ran_case || fail "11: both waiting workers must land: $(cat "$T/o1" "$T/o2")"
# 11b. the queue's lock word never reaches Tier 1 (a test run inside Tier 1 would see it: test_land_direct's lock test failed under every cycle that selected it)
[ -s "$T/lock.seen" ] && [ "$(sort -u "$T/lock.seen")" = unset ] && ran_case || fail "LAND_LOCK_HELD leaked into Tier 1: $(sort -u "$T/lock.seen")"
# 12. the measures
st=$("$lq" --stats); python3 - "$st" <<'PY' && ran_case || fail "12: --stats: $st"
import json, sys
s = json.loads(sys.argv[1]); assert s["commits_landed"] >= 20 and s["cycles"] >= 6, s
assert s["per_hour"] and s["per_hour"] > 0 and s["p90_commit_to_main_s"] is not None and s["mean_group"] > 1 and 0 < s["bisect_rate"] < 1, s
PY
[ -z "$(awk '$1 != "refs/heads/main"' "$T/updates")" ] && ran_case || fail "a ref other than main was updated: $(cat "$T/updates")"
ran_done test_land_queue
echo "tier1: land-queue: a spooled group lands behind one Tier 1 in arrival order; conflicts and culprits are ejected (bisect within the bound, a failing pair ejects the later), per-entry budget, hold, red main, dry run, no verdict stays pending, leaderless, measures: ok"
