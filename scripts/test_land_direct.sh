#!/usr/bin/env bash
# Tier 1: scripts/land-direct (docs/decisions/0012-land-direct.md) can land and can stop. Against a local bare remote (denyNonFastForwards, and an update hook that records every ref update),
# a gh shim that must never be called (landing reads no CI), a stand-in Tier 1 ("fails when BAD exists", with a per-call hook) and a stand-in regenerator:
#  a commit lands on main as itself (no branch pushed, no PR, linear, trailers kept, one JSON line, one metrics line); several local commits land in order; NO LOCK: two workers racing both run at once, the one whose main moved
#  under it validates again and lands on top, a held or stale land.lock file stops nobody, the old lock's knobs are ignored with one notice; a conflicting rebase aborts naming the file; a baseline conflict regenerates by itself, a worsening one and an F3 rise stop;
#  a failing Tier 1 lands nothing; main moving during Tier 1 re-rebases and re-runs; a lost push race is retried on a bounded loop (exit 17 when main keeps moving) and nothing is ever forced; a hold marker stops it (also one set during Tier 1; --hold needs an owner and an expiry);
#  every step is bounded (a Tier 1 or a gate past its timeout is killed, named, and stops the run);
#  a RED main does not stop landing (no CI is read): a Tier 1 that fails only with failures the bare base has lands as inherited red, a new failure or one with no FAIL line stops it (13); land-time commit checks stop a bad subject, no Task-ID, "Agent-Run: none recorded", >150 production lines without Diff-Budget.
export LC_ALL=C
set -euo pipefail
unset LUNG_SELECT LUNG_SELECT_BASE LAND_LOCK_HELD LAND_LOCK_WAIT_SECONDS LAND_LEASE_STALE_SECONDS   # land-direct runs Tier 1 with LUNG_SELECT=1: a test of what the landers pass on must not inherit the caller's value
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
land=$(pwd)/scripts/land-direct
fail() { echo "tier1: land-direct: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; export T
# the script has no force anywhere: no --force*, no -f, no + refspec, no --delete / :ref push (the remote refuses a non-fast-forward as well, below)
bad=$(grep -v '^[[:space:]]*#' "$land" | grep -E -- '--force|--mirror|--delete|push[^|;&]* -f |push[^|;&]* \+|push[^|;&]* :' || true)
[ -z "$bad" ] && ran_case || fail "scripts/land-direct contains a force/delete push: $bad"
git init -q --bare -b main "$T/remote.git"; git -C "$T/remote.git" config receive.denyNonFastForwards true
cat > "$T/remote.git/hooks/update" <<'SH'
#!/bin/sh
# records every ref update (name old new); refuses the first N pushes to main when $T/reject has N in it (a main that "moved" between the fetch and the push)
echo "$1 $2 $3" >> "$T/updates"
if [ "$1" = refs/heads/main ] && [ "$(cat "$T/reject" 2>/dev/null || echo 0)" -gt 0 ]; then echo $(( $(cat "$T/reject") - 1 )) > "$T/reject"; echo "main moved: refused by the test" >&2; exit 1; fi
SH
chmod +x "$T/remote.git/hooks/update"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
git clone -q "$T/remote.git" "$T/other" 2>/dev/null; git -C "$T/other" config user.email t@t; git -C "$T/other" config user.name t; git -C "$T/other" config core.hooksPath /dev/null
cat > "$T/regen.sh" <<'SH'
for m in m1 m2 m3; do cur=$(cat $m); old=$(awk -v k=$m '$1==k{print $2}' base.txt); [ "$cur" -le "$old" ] || exit 3; done
for m in m1 m2 m3; do echo "$m $(cat $m)"; done > base.txt
SH
cat > "$T/gens.sh" <<'SH'
{ printf '%s\n' t_*.txt | grep -v '[*]' || true; } > maps.txt   # the stand-in for scripts/regen-maps.sh: the list of the t_*.txt files
SH
printf 'scripts/*-baseline.txt\nimpl/gen.txt\nAGENTS.md\n' > "$T/protected.txt"
cat > "$T/tier1.sh" <<'SH'
test ! -e BAD || { echo "BAD exists" >&2; exit 1; }
n=$(cat $T/t1n 2>/dev/null || echo 0); n=$((n + 1)); echo $n > $T/t1n
[ ! -e $T/hook.$n ] || sh $T/hook.$n
echo "${LUNG_SELECT-unset} ${LUNG_SELECT_BASE-unset}" >> $T/sel.seen
echo "${LAND_ATTEMPT-unset} ${LAND_PREV_BASE:-none} ${LAND_BASE_REF-unset} ${LUNG_SELECT_BASE-unset} $(git rev-parse HEAD~0 >/dev/null 2>&1 && git merge-base HEAD origin/main)" >> $T/env.seen
[ ! -s FAILS ] || { cat FAILS; exit 1; }   # the stand-in for failing tests: the lines of the file are the runner's per-test FAIL lines
echo "ok   scripts/stub.sh (0 s)"; echo "closure gate: spec 4 | refined 0 | handler 9 | boundary 0 | unverified 1 | total 14 | deciding 5 (1 defs, 35.71% of executed) | specified share 25.28% (floor 25.00%)"
SH
mkdir -p "$T/ghshim"; printf '#!/bin/sh\necho "$*" >> "$T/gh.calls"; exit 1\n' > "$T/ghshim/gh"; chmod +x "$T/ghshim/gh"   # landing reads no CI: any call of gh is recorded and the test fails
printf '#!/bin/sh\n[ -e "$T/bld.calls" ] || { echo "the suite ran before the scratch tree was built" >&2; exit 7; }\necho "$@" >> "$T/rel.calls"; echo "PASS relabel-attacks: stub"; exit "$(cat "$T/rel.rc" 2>/dev/null || echo 0)"\n' > "$T/rel"; chmod +x "$T/rel"   # the relabel-attack suite, stubbed (scripts/test_relabel_attacks.sh tests the real one)
export RELABEL_CMD="$T/rel"
printf '#!/bin/sh\necho built >> "$T/bld.calls"; exit "$(cat "$T/bld.rc" 2>/dev/null || echo 0)"\n' > "$T/bld"; chmod +x "$T/bld"   # the scratch tree's build, stubbed
export BUILD_CMD="$T/bld"
export PATH="$T/ghshim:$PATH" TIER1_CMD="sh $T/tier1.sh" REGEN_CMD="sh $T/regen.sh" GEN_CMD="sh $T/gens.sh" PROTECTED_PATHS_FILE="$T/protected.txt" LAND_DIRECT_LOG="$T/metrics.jsonl"
trl() { printf 'Task-ID: t-%s\nAgent-Run: journal-%s' "$1" "$1"; }
cm() { git add -A; git commit -qm "${2:-feat(test): $1}" -m "$(trl "$1")"; }
cmo() { git -C "$T/other" add -A; git -C "$T/other" commit -qm "feat(test): $1" -m "$(trl "$1")"; }
printf '10\n' > m1; printf '10\n' > m2; printf '10\n' > m3; printf 'm1 10\nm2 10\nm3 10\n' > base.txt; printf 'line1\nline2\nline3\n' > code.txt
mkdir -p scripts; printf '# generated\nbase.txt\nimpl/gen.txt\nmaps.txt\n' > scripts/generated-paths.txt; : > maps.txt; printf 'handler_mass 9\nhandler_mass_target 5\n' > scripts/closure-baseline.txt
cm base; git push -q origin HEAD:main; git -C "$T/other" pull -q origin main
git worktree add -q -b w2 "$T/w2" main   # more workers on the SAME git common dir (all lung workers share roger's)
git worktree add -q -b w3 "$T/w3" main
common=$(git rev-parse --path-format=absolute --git-common-dir)
sync() { git fetch -q origin; git checkout -q -B "$1" origin/main; }   # a fresh worker branch off the current main
run() { "$land" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
jf() { python3 -c 'import json,sys; print(json.loads(sys.stdin.read().splitlines()[-1])[sys.argv[1]])' "$1" < "$T/out"; }
jfile() { python3 -c 'import json,sys; print(json.loads(open(sys.argv[2]).read().splitlines()[-1])[sys.argv[1]])' "$1" "$2"; }
main() { git ls-remote origin refs/heads/main | cut -f1; }
rgit() { git --git-dir="$T/remote.git" "$@"; }
showf() { rgit show "main:$1"; }
commit_in() { local w=$1 n=$2; echo "$n" > "$w/$n.txt"; git -C "$w" add -A; git -C "$w" commit -qm "feat(test): $n" -m "$(trl "$n")"; }
# 1. a commit lands as itself, direct to main
sync a; echo a > a.txt; cm a; head0=$(git rev-parse HEAD); : > "$T/updates"
run; [ "$rc" = 0 ] && [ "$(jf result)" = landed ] && [ "$(jf sha)" = "$(main)" ] && [ "$(jf commits)" = 1 ] && [ "$(jf handler_mass)" = 9 ] && [ "$(jf specified_share)" = 25.28 ] && [[ "$(jf tier1_seconds)" =~ ^[0-9]+$ ]] && ran_case || fail "a did not land: $(cat "$T/out")"
grep -q "specified share 25.28% (floor 25.00%)" "$T/out" && grep -q "protected set" "$T/out" && ran_case || fail "a: the summary lacks the share or the protected-set line: $(cat "$T/out")"
[ "$(rgit log -1 --format=%s main)" = "feat(test): a" ] && ran_case || fail "a: the commit did not land as itself"
grep -q '^Task-ID: t-a$' <<<"$(rgit log -1 --format=%B main)" && ran_case || fail "a: the trailers were lost"
[ "$(wc -l < "$T/updates")" = 1 ] && grep -q '^refs/heads/main ' "$T/updates" && ran_case || fail "a: the push touched more than main (no branch, no tag): $(cat "$T/updates")"
[ "$(rgit for-each-ref --format='%(refname)')" = refs/heads/main ] && ran_case || fail "a: a ref other than main exists on the remote"
[ "$(git rev-parse HEAD)" = "$head0" ] && [ -z "$(git status --porcelain)" ] && ran_case || fail "a: the worker's own worktree was touched"
[ "$(wc -l < "$T/metrics.jsonl")" = 1 ] && python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read()); assert d["result"]=="landed" and d["commits"]==1 and d["total_s"]>=0 and "wait_s" not in d and "group" not in d' "$T/metrics.jsonl" && ran_case || fail "a: no sane metrics line: $(cat "$T/metrics.jsonl")"
[ -z "$(find "$common/lung-land-direct" -mindepth 1 -maxdepth 1 -name 'run.*' 2>/dev/null | LC_ALL=C sort)" ] && ran_case || fail "a: the run directory outlived a landing: $(ls "$common/lung-land-direct")"
# 1b. a dry run pushes nothing
sync d1; echo d1 > d1.txt; cm d1; m0=$(main); run --dry-run; [ "$rc" = 0 ] && [ "$(jf result)" = would-land ] && [ "$(main)" = "$m0" ] && ran_case || fail "dry run: $(cat "$T/out")"
# 2. several local commits land in order, each as itself, linear history
sync b; echo b1 > b1.txt; cm b1; echo b2 > b2.txt; cm b2; run; [ "$rc" = 0 ] && [ "$(jf commits)" = 2 ] && ran_case || fail "b did not land: $(cat "$T/out")"
[ "$(rgit log -2 --reverse --format=%s main | paste -sd,)" = "feat(test): b1,feat(test): b2" ] && [ -z "$(rgit rev-list --merges main)" ] && ran_case || fail "b: not two linear commits in order"
# 3. NO LOCK: two workers on one common dir run at once. A is held in its Tier 1; B (another worktree) lands completely in the meantime (it waits for nobody: exit 0, main moved); then A is released:
# main moved during its Tier 1, so it rebases onto B's commit, validates again and lands on top. Linear, both files present, Tier 1 ran three times (A, B, A again).
sync r1; echo r1 > r1.txt; cm r1; git -C "$T/w2" checkout -q -B r2 origin/main; commit_in "$T/w2" r2
rm -f "$T/t1n" "$T/a.started" "$T/a.go"; printf 'touch $T/a.started\nwhile [ ! -e $T/a.go ]; do sleep 0.05; done\n' > "$T/hook.1"; m0=$(main)
timeout 120 "$land" > "$T/outA" 2>&1 & pa=$!
for _ in $(seq 400); do [ -e "$T/a.started" ] && break; sleep 0.05; done; [ -e "$T/a.started" ] && ran_case || fail "race: A never reached its Tier 1"
( cd "$T/w2" && timeout 120 "$land" ) > "$T/outB" 2>&1 && rcB=0 || rcB=$?
[ "$rcB" = 0 ] && [ "$(jfile result "$T/outB")" = landed ] && [ "$(main)" != "$m0" ] && ! grep -qi 'busy\|waiting for the lock' "$T/outB" && ran_case || fail "race: B did not land while A was in its Tier 1 (exit $rcB): $(cat "$T/outB")"
touch "$T/a.go"; wait $pa && ran_case || fail "race: A failed: $(cat "$T/outA")"
[ "$(rgit log -2 --reverse --format=%s main | paste -sd,)" = "feat(test): r2,feat(test): r1" ] && [ "$(rgit rev-list --count "$m0..main")" = 2 ] && [ -z "$(rgit rev-list --merges main)" ] && ran_case || fail "race: not B then A, linear: $(rgit log --format=%s -4 main)"
grep -q "moved during Tier 1" "$T/outA" && [ "$(showf r1.txt)" = r1 ] && [ "$(showf r2.txt)" = r2 ] && [ "$(cat "$T/t1n")" = 3 ] && ran_case || fail "race: A did not validate again on top of B (tier1 x$(cat "$T/t1n")): $(cat "$T/outA")"
rm -f "$T/hook.1"
# 4. a conflicting rebase aborts, naming the file; main untouched; no rebase left in progress in the lander's worktree
sync cf; sed -i 2s/line2/mine/ code.txt; cm cf; git -C "$T/other" pull -q origin main; sed -i 2s/line2/theirs/ "$T/other/code.txt"; cmo mv; git -C "$T/other" push -q origin HEAD:main; m0=$(main)
run; [ "$rc" = 11 ] && [ "$(jf result)" = conflict ] && grep -q "not generated: code.txt" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a code conflict was not stopped (exit $rc): $(cat "$T/out")"
state=$common/lung-land-direct
[ -z "$(git worktree list --porcelain | grep "^worktree $state/")" ] && ran_case || fail "a stopped run left its scratch worktree registered: $(git worktree list)"
[ -z "$(find "$state" -mindepth 2 -maxdepth 2 ! -name '*.log' 2>/dev/null | LC_ALL=C sort)" ] && ran_case || fail "a stopped run kept more than its logs: $(find "$state" -mindepth 2 -maxdepth 2 | LC_ALL=C sort)"
# 5. a baseline both sides rewrote: lands by itself (main's file taken, regenerated); a worsening one stops (12), main untouched
sync g1; echo 8 > m1; printf 'm1 8\nm2 10\nm3 10\n' > base.txt; cm g1
git -C "$T/other" pull -q origin main; echo 7 > "$T/other/m2"; printf 'm1 10\nm2 7\nm3 10\n' > "$T/other/base.txt"; cmo g2; git -C "$T/other" push -q origin HEAD:main
run; [ "$rc" = 0 ] && grep -q "took main's and regenerating" "$T/out" && [ "$(showf base.txt)" = "$(printf 'm1 8\nm2 7\nm3 10')" ] && ran_case || fail "g1: a baseline conflict did not resolve by itself (exit $rc): $(cat "$T/out")"
git fetch -q origin; git checkout -q -B g3 "$(rgit log -1 --format=%H --grep="^feat(test): g2\$" main)"; echo 9 > m2; printf 'm1 10\nm2 9\nm3 10\n' > base.txt; cm g3; m0=$(main)   # g3 starts at the commit before g1 landed: it conflicts with g1 in base.txt
run; [ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && [ "$(main)" = "$m0" ] && ran_case || fail "a worsening baseline was not stopped (exit $rc): $(cat "$T/out")"
# 5b. F3: a ratchet baseline rising with no approval on main stops (12)
sync f3; printf 'handler_mass 10\nhandler_mass_target 5\n' > scripts/closure-baseline.txt; cm f3; m0=$(main)
run; [ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && grep -q "without an approval already on main" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "F3: a handler-mass rise was not stopped (exit $rc): $(cat "$T/out")"
# 5c. the gate-diff check runs when the protected set is touched: the generators' own output (maps.txt, MAPS_OWNED) is not a hand edit and the lander commits it; the same commit with maps.txt not owned stops
sync gd; echo "# rules" > AGENTS.md; echo t > t_1.txt; echo stale > maps.txt; cm gd; m0=$(main)
run; [ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && grep -q "maps.txt" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a protected-set commit with a changed generated file passed the gate-diff check (exit $rc): $(cat "$T/out")"
MAPS_OWNED=maps.txt run; [ "$rc" = 0 ] && grep -q "maps.txt is the generator's own output" "$T/out" && [ "$(showf maps.txt)" = t_1.txt ] && [ "$(rgit rev-list --count "$m0..main")" = 2 ] && [ "$(jf commits)" = 1 ] && ran_case || fail "the generator's own output was not landed (exit $rc): $(cat "$T/out")"
grep -q '^Agent-Run: land-direct$' <<<"$(rgit log -1 --format=%B main)" && grep -q '^Task-ID: t-gd$' <<<"$(rgit log -1 --format=%B main)" && ran_case || fail "the lander's chore commit lacks its trailers"
# 6. a failing Tier 1 lands nothing
sync t; touch BAD; cm t; m0=$(main); run; [ "$rc" = 13 ] && [ "$(jf result)" = tier1 ] && grep -q "nothing lands" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a failing Tier 1 was not stopped (exit $rc): $(cat "$T/out")"
[ "$(ls "$state"/run.*/tier1.log 2>/dev/null | wc -l)" = 1 ] && grep -q "BAD exists" "$state"/run.*/tier1.log && ran_case || fail "the failed run did not keep its Tier 1 log (and only logs): $(ls "$state")"
rm -rf "$state"/run.*
# 7. main moves during Tier 1 (someone else pushed): re-rebased, Tier 1 runs again on the new combination, then it lands on top of the newcomer
sync mv1; echo mv1 > mv1.txt; cm mv1; rm -f "$T/t1n" "$T/env.seen"; git -C "$T/other" pull -q origin main
printf 'git -C %s/other pull -q origin main && echo late > %s/other/late.txt && git -C %s/other add -A && git -C %s/other commit -qm "feat(test): late" && git -C %s/other push -q origin HEAD:main\n' "$T" "$T" "$T" "$T" "$T" > "$T/hook.1"
run; [ "$rc" = 0 ] && grep -q "moved during Tier 1" "$T/out" && [ "$(cat "$T/t1n")" = 2 ] && [ "$(showf late.txt)" = late ] && [ "$(showf mv1.txt)" = mv1 ] && ran_case || fail "main moving during Tier 1 was not handled (exit $rc, tier1 x$(cat "$T/t1n")): $(cat "$T/out")"
[ "$(rgit log -2 --format=%s main | paste -sd,)" = "feat(test): mv1,feat(test): late" ] && ran_case || fail "mv1 is not on top of late"
# the base of each attempt is a pinned commit handed to Tier 1 as LAND_BASE_REF (and LUNG_SELECT_BASE: a sha, never the ref other landers move); attempt 2 gets the base attempt 1 validated against as LAND_PREV_BASE
a1=$(sed -n 1p "$T/env.seen" | cut -d' ' -f1-5); a2=$(sed -n 2p "$T/env.seen")
read -r n1 p1_ b1 sb1 mb1 <<<"$a1"; read -r n2 p2_ b2 sb2 mb2 <<<"$a2"
[ "$n1" = 1 ] && [ "$p1_" = none ] && [ "$n2" = 2 ] && [ "$p2_" = "$b1" ] && [ "$b1" != "$b2" ] && [ "$sb1" = "$b1" ] && [ "$sb2" = "$b2" ] && [ "$mb2" = "$b2" ] && [[ "$b2" =~ ^[0-9a-f]{40}$ ]] && ran_case || fail "Tier 1 was not handed each attempt's pinned base (LAND_BASE_REF, LAND_ATTEMPT, LAND_PREV_BASE): $(cat "$T/env.seen")"
rm -f "$T/hook.1"; git -C "$T/other" pull -q origin main
# 8. LOSING THE PUSH RACE: a shim runs another worker's landing right before the lander's real push, so the real push is refused as a non-fast-forward (main moved between the fetch and the push): the lander
# rebases, validates again and lands on top (the metrics line says attempts 2 and carries the tip's commit id); losing every time ends with exit 17 (moved) and nothing pushed (LAND_ATTEMPTS, LAND_DEADLINE);
# a refusal while main has NOT moved is final (exit 1, not retried); a push whose report was lost (it went through, the lander was told it failed) is found out by asking the remote: landed once, never twice
mkdir -p "$T/shim"; realgit=$(command -v git)
cat > "$T/shim/git" <<SH
#!/bin/sh
case " \$* " in
  *" fetch "*) echo "\$*" >> "\$T/fetch.calls"; n=\$(cat "\$T/fetchfail" 2>/dev/null || echo 0); if [ "\$n" -gt 0 ]; then echo \$((n - 1)) > "\$T/fetchfail"; cat "\$T/fetchmsg" >&2; exit 1; fi;;
  *" push "*) echo "\$*" >> "\$T/push.calls"; n=\$(cat "\$T/pushmove" 2>/dev/null || echo 0)
     if [ "\$n" -gt 0 ]; then echo \$((n - 1)) > "\$T/pushmove"; $realgit -C "\$T/other" pull -q origin main; f=mv_\$(date +%s%N).txt; echo x > "\$T/other/\$f"; $realgit -C "\$T/other" add -A; $realgit -C "\$T/other" commit -qm "feat(test): \$f" -m "Task-ID: t-mv"; $realgit -C "\$T/other" push -q origin HEAD:main; fi
     if [ -e "\$T/pushlost" ]; then $realgit "\$@"; exit 1; fi;;
esac
exec $realgit "\$@"
SH
chmod +x "$T/shim/git"; echo 0 > "$T/pushmove"
sync p1; echo p1 > p1.txt; cm p1; tip=$(git rev-parse HEAD); m0=$(main); echo 1 > "$T/pushmove"; rm -f "$T/t1n" "$T/push.calls"; PATH="$T/shim:$PATH" run
[ "$rc" = 0 ] && grep -q "lost the race for main" "$T/out" && [ "$(showf p1.txt)" = p1 ] && [ "$(cat "$T/t1n")" = 2 ] && [ "$(wc -l < "$T/push.calls")" = 2 ] && ran_case || fail "a lost push race was not retried (exit $rc): $(cat "$T/out")"
[ "$(rgit rev-list --count "$m0..main")" = 2 ] && [ "$(rgit log -1 --format=%s main)" = "feat(test): p1" ] && ran_case || fail "p1 is not on top of the commit that won the race"
python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); assert d["attempts"]==2 and d["commit"]==sys.argv[2] and d["result"]=="landed", d' "$T/metrics.jsonl" "$tip" && ran_case || fail "the metrics line lacks the commit id or the attempts: $(tail -1 "$T/metrics.jsonl")"
sync p2; echo p2 > p2.txt; cm p2; echo 100 > "$T/pushmove"; rm -f "$T/t1n"; LAND_ATTEMPTS=3 PATH="$T/shim:$PATH" run; echo 0 > "$T/pushmove"
[ "$rc" = 17 ] && [ "$(jf result)" = moved ] && grep -q "3 attempt(s)" "$T/out" && grep -q "nothing landed" "$T/out" && [ "$(cat "$T/t1n")" = 3 ] && ! rgit cat-file -e main:p2.txt 2>/dev/null && ran_case || fail "a main that kept moving did not end with exit 17 and nothing pushed (exit $rc, tier1 x$(cat "$T/t1n")): $(cat "$T/out")"
python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); assert d["attempts"]==3 and d["result"]=="moved", d' "$T/metrics.jsonl" && ran_case || fail "the metrics line of a moved run: $(tail -1 "$T/metrics.jsonl")"
sync p2b; echo p2b > p2b.txt; cm p2b; echo 100 > "$T/pushmove"; rm -f "$T/t1n"; LAND_DEADLINE=0 PATH="$T/shim:$PATH" run; echo 0 > "$T/pushmove"
[ "$rc" = 17 ] && grep -q "1 attempt(s)" "$T/out" && [ "$(cat "$T/t1n")" = 1 ] && ran_case || fail "an attempt was started past the deadline (exit $rc, tier1 x$(cat "$T/t1n")): $(cat "$T/out")"
sync p3; echo p3 > p3.txt; cm p3; m0=$(main); echo 1 > "$T/reject"; run; echo 0 > "$T/reject"
[ "$rc" = 1 ] && grep -q "has not moved: not retrying" "$T/out" && grep -q "main moved: refused by the test" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a refusal while main had not moved was retried or not reported (exit $rc): $(cat "$T/out")"
sync p4; echo p4 > p4.txt; cm p4; m0=$(main); : > "$T/pushlost"; PATH="$T/shim:$PATH" run; rm -f "$T/pushlost"
[ "$rc" = 0 ] && grep -q "push reported a failure but" "$T/out" && [ "$(showf p4.txt)" = p4 ] && [ "$(rgit rev-list --count "$m0..main")" = 1 ] && ran_case || fail "a push whose report was lost was not recognised as landed once (exit $rc): $(cat "$T/out")"
# a rerun after a crash that followed an accepted push: the worker's pre-rebase commits are not in main, their rebased copies are: exit 0, "already landed", nothing rebuilt, tested or pushed twice
sync p5; echo p5 > p5.txt; cm p5; git -C "$T/other" pull -q origin main; echo o5 > "$T/other/o5.txt"; cmo o5; git -C "$T/other" push -q origin HEAD:main; run; [ "$rc" = 0 ] && ran_case || fail "p5 did not land: $(cat "$T/out")"
m0=$(main); rm -f "$T/t1n"; run; [ "$rc" = 0 ] && [ "$(jf result)" = landed ] && grep -q "already landed" "$T/out" && [ "$(main)" = "$m0" ] && [ ! -e "$T/t1n" ] && ran_case || fail "a rerun after an accepted push was not 'already landed' (exit $rc): $(cat "$T/out")"
rm -f "$T/push.calls"
# 9. the hold marker: stops it at the start; one set during Tier 1 stops it right before the push; released, it lands
sync h; echo h > h.txt; cm h; m0=$(main); echo "owner says wait" > "$common/lung-land-hold"
run; [ "$rc" = 14 ] && [ "$(jf result)" = held ] && grep -q "owner says wait" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a hold marker did not stop it (exit $rc): $(cat "$T/out")"
rm -f "$common/lung-land-hold"; rm -f "$T/t1n"; printf 'echo mid-flight > %s\n' "$common/lung-land-hold" > "$T/hook.1"
run; [ "$rc" = 14 ] && [ "$(main)" = "$m0" ] && ran_case || fail "a hold set during Tier 1 did not stop the push (exit $rc): $(cat "$T/out")"
rm -f "$common/lung-land-hold" "$T/hook.1"; run; [ "$rc" = 0 ] && [ "$(showf h.txt)" = h ] && ran_case || fail "after release the commit did not land: $(cat "$T/out")"
# 9b. the owner's hold from the command line (the two runs below write one metrics line each, the operations none): --hold REASON --owner NAME --for DURATION (refused without an owner or an expiry), --status, --release; an operation is no landing (no JSON line, no metrics line, no run directory);
# a hold stops a landing (14) with its reason and owner; an expired one is not in force and is removed; a marker with no readable expiry (the legacy one, above) stays in force
sync h2; echo h2 > h2.txt; cm h2; m0=$(main); ml=$(wc -l < "$T/metrics.jsonl"); hm_=$common/lung-land-hold; rm -f "$hm_"; rd0=$(find "$state" -mindepth 1 -maxdepth 1 -name 'run.*' 2>/dev/null | LC_ALL=C sort | wc -l)
for bad in '--hold wait' '--hold wait --owner dt' '--hold wait --for 1h' '--hold wait --owner dt --for 5' '--hold wait --owner dt --for 1x' '--hold wait --owner bad/owner --for 1h'; do
  # shellcheck disable=SC2086
  "$land" $bad >"$T/out" 2>&1 && rc=0 || rc=$?; [ "$rc" = 2 ] && [ ! -e "$hm_" ] || fail "land-direct $bad was not refused with exit 2 and no marker (exit $rc): $(cat "$T/out")"
done; ran_case
"$land" --hold "quiet window" --owner dt --for 6h >"$T/out" 2>&1 && rc=0 || rc=$?; since=$(sed -n 's/^since=//p' "$hm_"); exp=$(sed -n 's/^expires=//p' "$hm_")
[ "$rc" = 0 ] && [ "$(sed -n 1p "$hm_")" = "quiet window" ] && grep -qx 'owner=dt' "$hm_" && [ "$((exp - since))" = 21600 ] && grep -q 'HOLD set until' "$T/out" && ran_case || fail "--hold did not write the marker (exit $rc): $(cat "$T/out") / $(cat "$hm_")"
"$land" --status >"$T/out" 2>&1; grep -q 'hold: quiet window (owner dt, expires ' "$T/out" && ran_case || fail "--status does not show the hold: $(cat "$T/out")"
run; [ "$rc" = 14 ] && [ "$(jf result)" = held ] && grep -q 'quiet window' "$T/out" && grep -q 'owner dt' "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a hold set with --hold did not stop the landing (exit $rc): $(cat "$T/out")"
sed -i "s/^expires=.*/expires=$(( $(date +%s) - 5 ))/" "$hm_"; run
[ "$rc" = 0 ] && [ ! -e "$hm_" ] && [ "$(showf h2.txt)" = h2 ] && ran_case || fail "an expired hold stopped the landing or stayed (exit $rc): $(cat "$T/out")"
"$land" --hold "again" --owner dt --for 1h >/dev/null 2>&1; "$land" --release >"$T/out" 2>&1 && rc=0 || rc=$?; "$land" --status >>"$T/out" 2>&1
[ "$rc" = 0 ] && [ ! -e "$hm_" ] && grep -qx 'hold: none' "$T/out" && ran_case || fail "--release did not lift the hold: $(cat "$T/out")"
[ "$(wc -l < "$T/metrics.jsonl")" = "$((ml + 2))" ] && [ "$(find "$state" -mindepth 1 -maxdepth 1 -name 'run.*' 2>/dev/null | LC_ALL=C sort | wc -l)" = "$rd0" ] && ran_case || fail "an operator operation wrote a metrics line or left a run directory"
# 10. A RED MAIN DOES NOT STOP LANDING and no CI is read (a gh shim records any call; there is none). INHERITED RED: main carries a failing test (the stand-in FAILS file); a change that fails only with that failure lands, flagged in the metrics
# line (one extra Tier 1, of the whole suite, on the bare base); a change that adds a failure, or one whose Tier 1 prints no FAIL line (a gate), stops (13); the timings after the failure's name are not compared
git -C "$T/other" pull -q origin main; printf 'FAIL scripts/test_old.sh: exit 1 after 3 s (re-run alone: exit 1)\n' > "$T/other/FAILS"; cmo old-red; git -C "$T/other" push -q origin HEAD:main
sync ir1; echo ir1 > ir1.txt; cm ir1; rm -f "$T/t1n"; : > "$T/sel.seen"; run
[ "$rc" = 0 ] && [ "$(jf result)" = landed ] && grep -q "inherited red" "$T/out" && [ "$(showf ir1.txt)" = ir1 ] && [ "$(cat "$T/t1n")" = 2 ] && [ "$(tail -1 "$T/sel.seen")" = "0 unset" ] && ran_case || fail "a change failing only with main's own failure did not land as inherited red (exit $rc, tier1 x$(cat "$T/t1n" 2>/dev/null)): $(cat "$T/out")"
python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); assert d["inherited_red"] is True and d["result"]=="landed", d' "$T/metrics.jsonl" && ran_case || fail "the metrics line does not flag inherited red: $(tail -1 "$T/metrics.jsonl")"
[ -z "$(find "$state" -mindepth 2 -maxdepth 2 -name base 2>/dev/null | LC_ALL=C sort)" ] && [ -z "$(git worktree list --porcelain | grep "^worktree $state/")" ] && ran_case || fail "the base worktree of the inherited-red run was left behind"
sync ir2; printf 'FAIL scripts/test_old.sh: exit 1 after 9 s (re-run alone: exit 1)\nFAIL scripts/test_new.sh: exit 1 after 1 s (re-run alone: exit 1)\n' > FAILS; cm ir2; m0=$(main); run
[ "$rc" = 13 ] && [ "$(jf result)" = tier1 ] && grep -q "a failure main does not have: FAIL scripts/test_new.sh" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a change that adds a failure was not stopped (exit $rc): $(cat "$T/out")"
sync ir3; printf 'FAIL scripts/test_old.sh: exit 1 after 27 s (re-run alone: exit 1)\n' > FAILS; cm ir3; run
[ "$rc" = 0 ] && grep -q "inherited red" "$T/out" && ran_case || fail "the same failure with other timings was not inherited (exit $rc): $(cat "$T/out")"
sync ir4; touch BAD; cm ir4; m0=$(main); rm -f "$T/t1n"; run
[ "$rc" = 13 ] && ! grep -q "inherited" "$T/out" && [ ! -e "$T/t1n" ] && [ "$(main)" = "$m0" ] && ran_case || fail "a failure with no FAIL line was inherited (exit $rc): $(cat "$T/out")"
sync ir5; echo ir5 > ir5.txt; cm ir5; LUNG_SELECT=1 LAND_FAIL_PATTERN='^NOMATCH' run; [ "$rc" = 13 ] && ran_case || fail "a pattern that matches nothing still inherited (exit $rc)"
git -C "$T/other" pull -q origin main; git -C "$T/other" rm -q FAILS; cmo fix-red; git -C "$T/other" push -q origin HEAD:main   # main is green again
sync fx; echo fx > fx.txt; cm fx; LAND_FIX_FOR_RED=1 run; [ "$rc" = 0 ] && grep -q 'note: LAND_FIX_FOR_RED ignored' "$T/out" && ran_case || fail "LAND_FIX_FOR_RED was not ignored with a notice (exit $rc): $(cat "$T/out")"
[ ! -e "$T/gh.calls" ] && ran_case || fail "landing called gh: $(cat "$T/gh.calls")"
: > "$T/sel.seen"   # the base runs above were whole-suite runs (LUNG_SELECT=0): the default-selection check further down judges the landings after this point
# 11. land-time commit checks: each stops with its own message, main untouched
seqf() { seq 1 "$1" | sed "s/^/$2/"; }
sync k1; echo o > o.txt; cm k1 "update stuff"; m0=$(main); run; [ "$rc" = 1 ] && grep -q "Conventional" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a bad subject did not stop: $(cat "$T/out")"
sync k2; echo p > p.txt; git add -A; git commit -qm "feat(test): k2"; run; [ "$rc" = 1 ] && grep -q "Task-ID" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "no Task-ID did not stop: $(cat "$T/out")"
sync k3; echo q > q.txt; git add -A; git commit -qm "feat(test): k3" -m "$(printf 'Task-ID: t3\nAgent-Run: none recorded')"; run; [ "$rc" = 1 ] && grep -q "none recorded" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "'Agent-Run: none recorded' did not stop: $(cat "$T/out")"
sync k4; mkdir -p impl; seqf 160 r > impl/k4.lean; cm k4; run; [ "$rc" = 1 ] && grep -q "160 production lines" "$T/out" && grep -q "Diff-Budget" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "160 production lines without a waiver did not stop: $(cat "$T/out")"
sync k5; mkdir -p impl; seqf 160 s > impl/k5.lean; git add -A; git commit -qm "feat(test): k5" -m "$(printf 'Task-ID: t5\nAgent-Run: j5\nDiff-Budget: split into two next; one table\nFeature-Flag: LUNG_X')"; run
grep -q '^Feature-Flag: LUNG_X$' <<<"$(rgit log -1 --format=%B main)" && [ "$rc" = 0 ] && grep -q "waived: split into two next" "$T/out" && ran_case || fail "k5 (waived budget) did not land with its trailers (exit $rc): $(cat "$T/out")"
sync k6; mkdir -p docs; seqf 160 t > docs/k6.md; cm k6; run; [ "$rc" = 0 ] && ran_case || fail "160 lines under docs/ were held to the production budget: $(cat "$T/out")"
# --check judges the commits (the land-time checks) and stops before any rebase and Tier 1
sync b1c; echo b1c > b1c.txt; cm b1c; m0=$(main); n0=$(cat "$T/t1n" 2>/dev/null || echo 0); run --check
[ "$rc" = 0 ] && [ "$(jf result)" = checked ] && [ "$(main)" = "$m0" ] && [ "$(cat "$T/t1n" 2>/dev/null || echo 0)" = "$n0" ] && ran_case || fail "--check on a good commit did not just check (exit $rc): $(cat "$T/out")"
sync b2c; echo b2c > b2c.txt; cm b2c "update stuff"; run --check; [ "$rc" = 1 ] && grep -q "Conventional" "$T/out" && ran_case || fail "--check passed a bad subject (exit $rc)"
sync b3c; mkdir -p impl; seqf 160 w > impl/b3c.lean; cm b3c; run --check; [ "$rc" = 1 ] && grep -q "Diff-Budget" "$T/out" && ran_case || fail "--check passed 160 production lines without a waiver (exit $rc)"
run --group; [ "$rc" = 2 ] && ran_case || fail "--group (the queue's flag, removed with it) was accepted (exit $rc)"
# THERE IS NO LOCK: a lock file held by a live process (what an old lander or scripts/land holds), a leftover lease and the old knobs stop nobody (exit 15 does not exist); the knobs are named ONCE as ignored
sync b5c; echo b5c > b5c.txt; cm b5c; m0=$(main); rm -f "$T/held" "$T/release"
( flock 8; touch "$T/held"; while [ ! -e "$T/release" ]; do sleep 0.05; done ) 8>"$common/land.lock" & hl=$!
for _ in $(seq 400); do [ -e "$T/held" ] && break; sleep 0.05; done; [ -e "$T/held" ] && ran_case || fail "the lock holder never started"
printf 'pid=%s start=1 task=old at=1\n' "$hl" > "$common/land.lease"; : > "$common/land.lease.hb"; touch -d '2 hours ago' "$common/land.lease" "$common/land.lease.hb"
LAND_LOCK_WAIT_SECONDS=1 LAND_LEASE_STALE_SECONDS=1 LAND_LOCK_HELD=1 run; touch "$T/release"; wait "$hl"
[ "$rc" = 0 ] && [ "$(main)" != "$m0" ] && [ "$(grep -c 'ignored: there is no lock any more' "$T/out")" = 1 ] && grep -q 'note: LAND_LOCK_WAIT_SECONDS LAND_LEASE_STALE_SECONDS LAND_LOCK_HELD ignored' "$T/out" && ran_case || fail "a held lock or the old knobs stopped the landing, or the notice is wrong (exit $rc): $(cat "$T/out")"
kill -0 "$hl" 2>/dev/null && fail "the lock holder is still alive"; [ -e "$common/land.lease" ] && ran_case || fail "the lander touched the old lease file (it must ignore it)"
rm -f "$common/land.lease" "$common/land.lease.hb" "$common/land.lock"
sync b6c; echo b6c > b6c.txt; cm b6c; run; ! grep -q 'ignored: there is no lock' "$T/out" && [ "$rc" = 0 ] && ran_case || fail "the legacy notice is printed with no legacy knob set (exit $rc): $(cat "$T/out")"
# the script holds no lock: no flock but the one that only reads the old lock for the old layout's worktree, no exit 15, no waiting loop
code=$(grep -v '^[[:space:]]*#' "$land"); [ "$(grep -c 'flock' <<<"$code")" = 1 ] && grep -q 'flock -n "$common/land.lock" git' <<<"$code" && ! grep -qE 'exit 15|stop 15|lease_acquire|lease_break|land\.lease|wait_s' <<<"$code" && ran_case || fail "scripts/land-direct still holds a lock or has a busy path: $(grep -nE 'flock|15|lease' <<<"$code")"
# a generated file edited by hand is refused by the gate-diff check (exit 12), main untouched
sync k7; mkdir -p impl; seqf 20 u > impl/gen.txt; cm k7; m0=$(main); run; [ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && grep -q "hand edit" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "a hand-edited generated file was not stopped (exit $rc): $(cat "$T/out")"
# 11b. the standing grant (docs/decisions/0017-standing-grant.md): only a fleet member's landing (LUNG_DEPTH set) is judged by scripts/standing-grant gate, on the rebased diff, with the worker's branch; refused = exit 16 and nothing lands
printf '#!/bin/sh\necho "$STANDING_BRANCH $*" >> "$T/sg.calls"; exit "$(cat "$T/sg.rc" 2>/dev/null || echo 0)"\n' > "$T/sg"; chmod +x "$T/sg"; rm -f "$T/sg.calls" "$T/sg.rc"
sync sg1; echo sg1 > sg1.txt; cm sg1; STANDING_GRANT_CMD="$T/sg" run; [ "$rc" = 0 ] && [ ! -e "$T/sg.calls" ] && ran_case || fail "a landing that is not a fleet member's was judged by the standing grant (exit $rc): $(cat "$T/out")"
sync sg2; echo sg2 > sg2.txt; cm sg2; m0=$(main); echo 16 > "$T/sg.rc"; LUNG_DEPTH=1 STANDING_GRANT_CMD="$T/sg" run
[ "$rc" = 16 ] && [ "$(jf result)" = standing-refused ] && [ "$(main)" = "$m0" ] && grep -qx "sg2 gate $m0 HEAD" "$T/sg.calls" && ran_case || fail "a fleet member's landing the grant refuses was not stopped with exit 16 (exit $rc): $(cat "$T/out") $(cat "$T/sg.calls" 2>/dev/null)"
echo 0 > "$T/sg.rc"; LUNG_DEPTH=1 STANDING_GRANT_CMD="$T/sg" run; [ "$rc" = 0 ] && [ "$(showf sg2.txt)" = sg2 ] && ran_case || fail "a fleet member's landing the grant allows did not land (exit $rc): $(cat "$T/out")"
# 11c. PER-RUN SCRATCH DIRECTORIES: everything one run writes is in its own run.<pid>.<random> directory (LAND_RUN_DIR reaches Tier 1; the worktree is inside it); a run that died leaves only itself behind
# and the next run sweeps it after a day; a symlink, a live pid's directory and a recent one are never swept; the shared worktree of the old layout goes while the old lock is free
sync rd1; echo rd1 > rd1.txt; cm rd1; rm -f "$T/t1n"; printf 'echo "$LAND_RUN_DIR" > %s/rundir.seen; ls -d "$LAND_RUN_DIR/wt/.git" >> %s/rundir.seen; pwd -P > %s/rundir.cwd\n' "$T" "$T" "$T" > "$T/hook.1"
run; rm -f "$T/hook.1"; rd=$(sed -n 1p "$T/rundir.seen")
[ "$rc" = 0 ] && [[ "$rd" == "$state"/run.*.* ]] && [ "$(sed -n 2p "$T/rundir.seen")" = "$rd/wt/.git" ] && [ "$(cat "$T/rundir.cwd")" = "$(realpath -m "$rd/wt")" ] && [ ! -e "$rd" ] && ran_case || fail "Tier 1 did not run in this run's own scratch worktree (exit $rc, $rd): $(cat "$T/out")"
mkdir -p "$T/elsewhere"; echo keep > "$T/elsewhere/f"; dead=999999
while [ -d "/proc/$dead" ]; do dead=$((dead + 1)); done
mkdir -p "$state/run.$dead.old" "$state/run.$dead.recent" "$state/run.$$.live" "$state/run.notapid.x"; echo x > "$state/run.$dead.old/f"; ln -s "$T/elsewhere" "$state/run.$dead.link"
git worktree add -q --detach "$state/run.$dead.old/wt" origin/main
touch -d '3 days ago' "$state/run.$dead.old" "$state/run.$dead.link" "$state/run.$$.live" "$state/run.notapid.x"; touch -h -d '3 days ago' "$state/run.$dead.link"
sync rd2; echo rd2 > rd2.txt; cm rd2; run
[ "$rc" = 0 ] && [ ! -e "$state/run.$dead.old" ] && [ -z "$(git worktree list --porcelain | grep "run.$dead.old")" ] && [ -d "$state/run.$dead.recent" ] && [ -d "$state/run.$$.live" ] && [ -d "$state/run.notapid.x" ] && ran_case || fail "the sweep of dead runs removed the wrong things or missed the dead one (exit $rc): $(ls -la "$state")"
[ -e "$T/elsewhere/f" ] && ran_case || fail "the sweep followed a symlink and removed what it points to"
rm -rf "$state/run.$dead.recent" "$state/run.$$.live" "$state/run.notapid.x" "$state/run.$dead.link"
git worktree add -q --detach "$state/wt" origin/main; sync rd3; echo rd3 > rd3.txt; cm rd3; rm -f "$T/held" "$T/release"
( flock 8; touch "$T/held"; while [ ! -e "$T/release" ]; do sleep 0.05; done ) 8>"$common/land.lock" & hl=$!
for _ in $(seq 400); do [ -e "$T/held" ] && break; sleep 0.05; done; run; touch "$T/release"; wait "$hl"
[ "$rc" = 0 ] && [ -d "$state/wt" ] && ran_case || fail "the old layout's worktree was removed while an old lander held the lock (exit $rc): $(cat "$T/out")"
sync rd4; echo rd4 > rd4.txt; cm rd4; run
[ "$rc" = 0 ] && [ ! -e "$state/wt" ] && ran_case || fail "the shared scratch worktree of the old layout was not removed (exit $rc): $(cat "$T/out")"
# 11d. landers of one clone fetch into the SAME remote-tracking ref and git refuses the loser ("cannot lock ref"): that transient refusal is retried, any other fetch failure stops at once
sync fr1; echo fr1 > fr1.txt; cm fr1; echo 3 > "$T/fetchfail"; echo "error: cannot lock ref 'refs/remotes/origin/main': is at aaa but expected bbb" > "$T/fetchmsg"; rm -f "$T/fetch.calls"
PATH="$T/shim:$PATH" run; [ "$rc" = 0 ] && [ "$(showf fr1.txt)" = fr1 ] && [ "$(wc -l < "$T/fetch.calls")" -ge 4 ] && ran_case || fail "a fetch refused for the ref lock was not retried (exit $rc): $(cat "$T/out")"
sync fr2; echo fr2 > fr2.txt; cm fr2; m0=$(main); echo 5 > "$T/fetchfail"; echo "fatal: unable to access 'https://x/': Could not resolve host" > "$T/fetchmsg"; rm -f "$T/fetch.calls"
PATH="$T/shim:$PATH" run; [ "$rc" = 1 ] && [ "$(wc -l < "$T/fetch.calls")" = 1 ] && grep -q "Could not resolve host" "$T/out" && grep -q "cannot fetch origin main" "$T/out" && [ "$(main)" = "$m0" ] && ran_case || fail "another fetch failure was retried or not reported (exit $rc, $(wc -l < "$T/fetch.calls") fetches): $(cat "$T/out")"
echo 0 > "$T/fetchfail"
# 12. bad input: nothing to land (exit 2), an unknown flag (2), a merge commit in the range (2)
sync n; run; [ "$rc" = 2 ] && grep -q "nothing to land" "$T/out" && ran_case || fail "an empty range was not refused (exit $rc): $(cat "$T/out")"
run --nonsense; [ "$rc" = 2 ] && ran_case || fail "an unknown flag was accepted"
sync mg; echo mg > mg.txt; cm mg; git checkout -q -b side HEAD~1; echo s > s.txt; cm s; git checkout -q mg; git merge -q --no-ff side -m "feat(test): merge" 2>/dev/null; run; [ "$rc" = 2 ] && grep -q "merge commits" "$T/out" && ran_case || fail "a merge commit was not refused (exit $rc): $(cat "$T/out")"
# the gate-defining set: a commit touching none never runs the relabel-attack suite; one touching a gate source lands only when the suite passes on the proposed tree (exit 12, main untouched, otherwise)
[ ! -e "$T/rel.calls" ] && ran_case || fail "the relabel-attack suite ran for commits that touch no gate-defining file: $(cat "$T/rel.calls")"
[ ! -e "$T/bld.calls" ] && ran_case || fail "the scratch tree was built for commits that touch no gate-defining file"
sync at1; echo '# x' >> scripts/cgate.py; cm at1; m0=$(main); echo 1 > "$T/rel.rc"; run
[ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && grep -q "relabel-attack suite fails on the proposed gates" "$T/out" && grep -q "gate-defining files touched (scripts/cgate.py)" "$T/out" && [ "$(main)" = "$m0" ] && grep -qx -- "--tree . --base $m0" "$T/rel.calls" && ran_case || fail "a gate change whose attack suite fails was not stopped (exit $rc): $(cat "$T/out")"
# a scratch tree that does not build stops the landing before the suite (exit 13), and the suite never sees a stale build
rm -f "$T/bld.calls" "$T/rel.calls"; echo 1 > "$T/bld.rc"; run
[ "$rc" = 13 ] && [ "$(main)" = "$m0" ] && [ ! -e "$T/rel.calls" ] && grep -q "does not build" "$T/out" && ran_case || fail "a scratch tree that does not build did not stop the landing before the suite (exit $rc): $(cat "$T/out")"
rm -f "$T/bld.rc"; echo 0 > "$T/rel.rc"; run
[ "$rc" = 0 ] && [ -e "$T/bld.calls" ] && grep -q "relabel-attack suite: PASS relabel-attacks: stub" "$T/out" && [ "$(main)" != "$m0" ] && ran_case || fail "a gate change whose attack suite passes did not land (exit $rc): $(cat "$T/out")"
# delta selection (docs/decisions/0013-tier1-speed.md): land-direct runs Tier 1 with LUNG_SELECT=1 and the base it rebased onto BY DEFAULT; LUNG_SELECT=0 in the caller's environment turns it off (every test); Tier 2 never selects
[ -s "$T/sel.seen" ] && ! grep -qvE '^1 [0-9a-f]{40}$' "$T/sel.seen" && ran_case || fail "land-direct did not run Tier 1 with LUNG_SELECT=1 and LUNG_SELECT_BASE=the pinned base sha by default: $(sort -u "$T/sel.seen")"
: > "$T/sel.seen"; sync sel0; echo sel0 > sel0.txt; cm sel0; m0=$(main); LUNG_SELECT=0 run; [ "$rc" = 0 ] && [ "$(sort -u "$T/sel.seen")" = "0 $m0" ] && ran_case || fail "LUNG_SELECT=0 did not reach Tier 1 (exit $rc): $(sort -u "$T/sel.seen")"
repo=${land%/scripts/land-direct}; sets=$(grep -v "^[[:space:]]*#" "$repo/scripts/tier2.sh" "$repo/.github/workflows/ci.yml" | grep LUNG_SELECT || true)
[ -z "$sets" ] && grep -q "LUNG_SELECT:-0" "$repo/scripts/tier1.sh" && ran_case || fail "Tier 2 (the full suite after the merge) must never select: tier1.sh defaults to 0 and neither tier2.sh nor the workflow sets LUNG_SELECT"
# BOUNDED steps: a Tier 1 (and a hung gate) that runs over its bound is killed with a plain line, the run stops as that step's failure (exit 13 / 12), nothing lands (the next run lands)
sync to1; echo to1 > to1.txt; cm to1; m0=$(main)
LAND_TIER1_TIMEOUT=2 TIER1_CMD="sleep 100" run; [ "$rc" = 13 ] && [ "$(main)" = "$m0" ] && grep -q "TIMED OUT: Tier 1 ran past 2s" "$T/out" && ran_case || fail "a Tier 1 past its bound was not killed and named (exit $rc): $(cat "$T/out")"
printf '#!/bin/sh\nexec sleep 100\n' > "$T/hang"; chmod +x "$T/hang"
GATE_DIFF_CMD="$T/hang" LAND_STEP_TIMEOUT=2 run; [ "$rc" = 12 ] && [ "$(main)" = "$m0" ] && grep -q "TIMED OUT: gate-diff-improving --touched ran past 2s" "$T/out" && ran_case || fail "a gate-diff past its bound was not killed and named (exit $rc): $(cat "$T/out")"
run; [ "$rc" = 0 ] && [ "$(main)" != "$m0" ] && ran_case || fail "the run after a timed-out one did not land (exit $rc): $(cat "$T/out")"
# THE PROTECTED-SET APPROVAL RULE (scripts/protected-approvals.sh, docs/decisions/0019-protected-approvals.md; its own self-test is scripts/test_protected_approvals.sh): it is OFF while scripts/protected-approvals.txt is not on main (the landing that
# adds the file turns it on); from then on a landing that touches a protected path needs a one-time record of its exact diff already on main (exit 12, main untouched), the pair lands, and the check runs again after Tier 1 regenerated files.
pa=${land%/land-direct}/protected-approvals.sh
sync pa0; mkdir -p scripts; printf 'spec/\nimpl/gen.txt\n' > scripts/protected-paths.txt; printf '# approvals\n' > scripts/protected-approvals.txt; cm pa0; run; [ "$rc" = 0 ] && ran_case || fail "pa0: the landing that turns the rule on was refused (exit $rc): $(cat "$T/out")"
sync pa1; mkdir -p spec; echo 1 > spec/z.txt; cm pa1; m0=$(main); run
[ "$rc" = 12 ] && [ "$(jf result)" = gate-diff ] && [ "$(main)" = "$m0" ] && grep -q "no approval for exactly that set" "$T/out" && ran_case || fail "a protected change with no approval on main landed or was refused for the wrong reason (exit $rc): $(cat "$T/out")"
k=$("$pa" --touched origin/main HEAD | paste -sd,); h=$("$pa" --print-hash @protected origin/main HEAD 2>/dev/null); [ "$k" = spec/z.txt ] && [ -n "$h" ] && ran_case || fail "pa: the set or hash of the change is not what the judge reads ($k, $h)"
sync pa2; printf '%s | %s | the pair test | %s\n' "$k" "$h" "$(date -u +%F)" >> scripts/protected-approvals.txt; cm pa2a; run
[ "$rc" = 0 ] && grep -q "APPROVAL COMMIT" "$T/out" && grep -q "$h" <<<"$(showf scripts/protected-approvals.txt)" && ran_case || fail "an approval landing alone did not land (exit $rc): $(cat "$T/out")"
sync pa3; mkdir -p spec; echo 1 > spec/z.txt; sed -i "/ | $h | /d" scripts/protected-approvals.txt; cm pa3; run
[ "$rc" = 0 ] && grep -q "protected set APPROVED" "$T/out" && [ "$(showf spec/z.txt)" = 1 ] && ! grep -q "$h" <<<"$(showf scripts/protected-approvals.txt)" && ran_case || fail "the approved change (the record deleted by the landing that uses it) did not land (exit $rc): $(cat "$T/out")"
sync pa4; echo 1 > spec/z2.txt; cm pa4; m0=$(main); run; [ "$rc" = 12 ] && [ "$(main)" = "$m0" ] && ran_case || fail "a used record approved another protected change (exit $rc): $(cat "$T/out")"
# after Tier 1 regenerated a PROTECTED generated path (impl/gen.txt is protected and generated here): the verdict is judged again, the lander's chore commit is refused
sync pa5; echo pa5 > pa5.txt; cm pa5; m0=$(main); rm -f "$T/t1n"; printf 'mkdir -p impl; echo regen > impl/gen.txt\n' > "$T/hook.1"; run; rm -f "$T/hook.1"
[ "$rc" = 12 ] && [ "$(main)" = "$m0" ] && grep -q "after-regeneration" "$T/out" && ran_case || fail "a protected generated path rewritten after the verdict landed or was refused for the wrong reason (exit $rc): $(cat "$T/out")"
# every update of the whole run was to main, and a fast-forward (denyNonFastForwards would have refused anything else)
[ -z "$(awk '$1 != "refs/heads/main"' "$T/updates")" ] && ran_case || fail "a ref other than main was updated: $(cat "$T/updates")"
ran_done test_land_direct
echo "tier1: land-direct: lands direct to main (no branch, no PR, no force), one coordinator: race, conflict, baselines, F3, tier1 failure, main moving, refused push, hold, red/frozen main, commit checks: ok"
