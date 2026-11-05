#!/usr/bin/env bash
# Tier 1: scripts/tier2-revert.sh can fail and can act. Against a local bare remote (no network, no gh: a recording shim) with a stand-in Tier 2
# ("fails when BAD exists"): a passing commit opens nothing; --dry-run opens nothing; a failing commit gets a revert branch pushed (main untouched)
# and a PR command; a re-run proposes nothing twice; a failure that main's tip no longer shows (a later commit fixed it) is NOT reverted (exit 4); with --good the first bad commit
# of several is bisected and that one is reverted; a freeze (the file marker, or the label on the issue) refuses non-fix PRs in scripts/land and lifts when the revert or a green commit covers it; tier2 runs are serial; a failure halts merging (a ref the merger checks) until cleared and later commits are not judged meanwhile; a conflicting revert and an off-main sha are refused; an already-reverted commit is skipped.
export LC_ALL=C   # collation and order are the locale's unless pinned (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
script=$(pwd)/scripts/tier2-revert.sh
fail() { echo "tier1: tier2-revert: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
printf '#!/bin/sh\necho "$@" >> %s/gh.calls\n' "$T" > "$T/gh"; chmod +x "$T/gh"
export GH="$T/gh" TIER2_CMD='test ! -e BAD' TIER2_HALT=1     # halting is opt-in (Tier 2 is not a gate); the default is checked below
export RED_TIER1_WAIT=0   # red-check waits up to 60 s for an unfinished Tier 1 of main: this shim has no tier1 job
commit() { git add -A; git commit -qm "$1"; git rev-parse HEAD; }
echo 1 > f; c1=$(commit good); echo bad > BAD; c2=$(commit "bad change"); echo 2 > g; c3=$(commit later); git push -q origin HEAD:main
run() { "$script" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
remote_branches() { git ls-remote --heads origin 'revert/*' | wc -l; }
clean() { [ "$(git worktree list | wc -l)" = 1 ] && ran_case || fail "$1: scratch worktrees left behind"; [ -z "$(git branch --list 'revert/*')" ] && ran_case || fail "$1: local revert branch left behind"; }
main_before=$(git ls-remote origin refs/heads/main)
run "$c1"; [ "$rc" = 0 ] && [ ! -e "$T/gh.calls" ] && [ "$(remote_branches)" = 0 ] && ran_case || fail "a passing commit opened a revert"; clean pass
# serial: two overlapping runs never overlap their tier2 (a lock)
( TIER2_CMD='echo s >> '"$T"'/ser.log; sleep 1; echo e >> '"$T"'/ser.log'; "$script" "$c1" >/dev/null 2>&1 & "$script" "$c1" >/dev/null 2>&1 & wait )
[ "$(tr -d '\n' < "$T/ser.log")" = "sese" ] && ran_case || fail "tier2 runs overlapped: $(tr -d '\n' < "$T/ser.log")"
"$script" --halted >/dev/null && ran_case || fail "halted before any failure"
run --dry-run "$c2"; [ "$rc" = 0 ] && grep -q "dry run: would push" "$T/out" && [ ! -e "$T/gh.calls" ] && [ "$(remote_branches)" = 0 ] && ran_case || fail "dry run pushed or called gh: $(cat "$T/out")"; clean dry; "$script" --halted >/dev/null && ran_case || fail "a dry run wrote the halt"
run "$c2"; [ "$rc" = 0 ] && ran_case || fail "failing commit: revert not proposed: $(cat "$T/out")"
[ "$(remote_branches)" = 1 ] && grep -q -- "--base main --head revert/tier2-${c2:0:12}" "$T/gh.calls" && ran_case || fail "no revert branch / PR command"
[ "$(git ls-remote origin refs/heads/main)" = "$main_before" ] && ran_case || fail "main was touched"
git fetch -q origin; git show "origin/revert/tier2-${c2:0:12}:g" >/dev/null && ran_case || fail "the revert dropped later work"; ! git cat-file -e "origin/revert/tier2-${c2:0:12}:BAD" 2>/dev/null && ran_case || fail "the revert kept BAD"
"$script" --halted >"$T/out" && fail "no halt after a tier2 failure"; grep -q "${c2:0:12}" "$T/out" && ran_case || fail "halt does not name the failing merge"
run "$c3"; [ "$rc" = 3 ] && grep -q "not judged" "$T/out" && ran_case || fail "a later commit was judged while halted (rc=$rc)"
git log -1 --format=%s "origin/revert/tier2-${c2:0:12}" | grep '^Revert' >/dev/null && ran_case || fail "not a git revert commit"; clean real
n=$(wc -l < "$T/gh.calls"); run "$c2"; [ "$rc" = 0 ] && grep -q "already proposed" "$T/out" && [ "$(wc -l < "$T/gh.calls")" = "$n" ] && ran_case || fail "a re-run proposed a second revert: $(cat "$T/out")"; clean rerun
run deadbeef; [ "$rc" = 2 ] && ran_case || fail "an unknown sha was accepted"
git checkout -q -b side "$c1"; echo s > s; s1=$(commit side); git checkout -q -; run "$s1"; [ "$rc" = 2 ] && ran_case || fail "a sha off main was accepted"
# a revert that conflicts with later work is refused, no branch is pushed
echo changed > BAD; git add -A; git commit -qm "edit BAD later"; git push -q origin HEAD:main
git push -q origin --delete "revert/tier2-${c2:0:12}"; "$script" --clear >/dev/null; "$script" --halted >/dev/null && ran_case || fail "--clear did not clear the halt"
run "$c2"; [ "$rc" = 1 ] && [ "$(remote_branches)" = 0 ] && grep -q conflicts "$T/out" && ran_case || fail "a conflicting revert was not refused: $(cat "$T/out")"; clean conflict
"$script" --halted >/dev/null && fail "a failure whose revert conflicts did not halt merging"; "$script" --clear >/dev/null
# by default a failure does NOT halt merging (Tier 2 is not a gate): the conflicting revert is still refused, but no halt ref is written
( unset TIER2_HALT; run "$c2"; [ "$rc" = 1 ] && grep -q conflicts "$T/out" && "$script" --halted >/dev/null ) && ran_case || fail "a failure halted merging without TIER2_HALT=1"
# an already-reverted commit is skipped
git revert --no-edit "$c3" >/dev/null; git push -q origin HEAD:main
run "$c3"; [ "$rc" = 0 ] && grep -q "already reverted" "$T/out" && ran_case || fail "an already-reverted commit was not skipped: $(cat "$T/out")"
# ---- the decision before reverting: is the failing commit still the cause at HEAD? which commit is the first bad one? (a fresh repo per case)
mkrepo() { cd "$T"; rm -rf "$T/r$1.git" "$T/w$1"; git init -q --bare -b main "$T/r$1.git"; git clone -q "$T/r$1.git" "$T/w$1" 2>/dev/null; cd "$T/w$1"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null; rm -f "$T/gh.calls"; }
unset TIER2_HALT; export TIER2_CMD='echo "step=${TIER2_STEP:-}" >> '"$T"'/steps.log; test ! -e BADX && test ! -e BADY'
# fixed at HEAD: b broke main, f (later) repaired it: tier2 failed on b, but b is not the cause at HEAD: no branch, no PR, exit 4, names the tip
mkrepo 3; echo 1 > f; g0=$(commit good); echo bad > BADY; b=$(commit "bad change"); git rm -q BADY; f=$(commit "fix the bad change"); git push -q origin HEAD:main; : > "$T/steps.log"
run --failed --step e2e "$b"; [ "$rc" = 4 ] && grep -q "^fixed-by $f" "$T/out" && grep -q "not the cause at HEAD" "$T/out" && [ ! -e "$T/gh.calls" ] && [ "$(remote_branches)" = 0 ] && ran_case || fail "a failure already fixed at HEAD was reverted or not recognised (rc=$rc): $(cat "$T/out")"
[ "$(sort -u "$T/steps.log")" = "step=e2e" ] && [ "$(wc -l < "$T/steps.log")" = 1 ] && ran_case || fail "the failing step was not the one re-run on HEAD (once; --failed skips the known-failing sha): $(cat "$T/steps.log")"; clean fixed
[ ! -e "$(git rev-parse --git-common-dir)/lung-tier2-freeze" ] && ran_case || fail "a fixed failure froze landing"
# without --failed the sha is checked too (passing there: exit 0, nothing); and the same sha still failing at HEAD is reverted (tip == sha: one run)
run --step e2e "$g0"; [ "$rc" = 0 ] && grep -q "nothing to revert" "$T/out" && ran_case || fail "a passing sha was judged: $(cat "$T/out")"
# still failing at HEAD, two commits between the last green main and the failing sha: the first bad one (x) is reverted, not the sha (y) and not the tip
mkrepo 4; echo 1 > f; g0=$(commit good); echo m > m; m1=$(commit "innocent"); echo bad > BADX; x=$(commit "the culprit"); echo 2 > g; y=$(commit "victim"); git push -q origin HEAD:main; : > "$T/steps.log"
run --failed --step e2e --good "$g0" "$y"; [ "$rc" = 0 ] && grep -q "^culprit $x" "$T/out" && grep -q "first bad commit is ${x:0:12}" "$T/out" && ran_case || fail "the culprit was not bisected (rc=$rc): $(cat "$T/out")"
[ "$(remote_branches)" = 1 ] && grep -q -- "--head revert/tier2-${x:0:12}" "$T/gh.calls" && ! grep -q "revert/tier2-${y:0:12}\|revert/tier2-${m1:0:12}" "$T/gh.calls" && ran_case || fail "the wrong commit was reverted: $(cat "$T/gh.calls")"
git fetch -q origin; ! git cat-file -e "origin/revert/tier2-${x:0:12}:BADX" 2>/dev/null && ran_case || fail "the revert of x kept BADX"; git show "origin/revert/tier2-${x:0:12}:g" >/dev/null && ran_case || fail "the revert of x dropped the later work"
[ "$(grep -c . "$T/steps.log")" -lt 4 ] && ran_case || fail "bisect ran the step too often: $(wc -l < "$T/steps.log")"; clean bisect
n=$(wc -l < "$T/gh.calls"); run --failed --step e2e --good "$g0" "$y"; [ "$rc" = 0 ] && [ "$(wc -l < "$T/gh.calls")" = "$n" ] && [ "$(remote_branches)" = 1 ] && ran_case || fail "a re-run opened a second revert PR: $(cat "$T/out")"
# the freeze: set by the failure that is still the cause (file in the git common dir), reported by --frozen, not lifted by a green commit that does not contain it,
# lifted by a green commit that does (the sha, or its fix) and by a revert on main; --thaw alone lifts everything
ff=$(git rev-parse --path-format=absolute --git-common-dir)/lung-tier2-freeze
grep -q "^$x" "$ff" && ran_case || fail "no freeze marker after a failure that is still the cause"
run --frozen; [ "$rc" = 1 ] && grep -q "FROZEN by ${x:0:12}" "$T/out" && ran_case || fail "not frozen: $(cat "$T/out")"
run --thaw "$g0"; run --frozen; [ "$rc" = 1 ] && ran_case || fail "a green commit before the culprit lifted the freeze"
run --thaw "$y"; [ ! -e "$ff" ] && { run --frozen; [ "$rc" = 0 ]; } && ran_case || fail "a green commit containing the culprit did not lift the freeze"
"$script" --freeze "$x" >/dev/null; run --frozen; [ "$rc" = 1 ] && ran_case || fail "--freeze did not freeze"
git checkout -q main 2>/dev/null || true; git fetch -q origin; git checkout -q --detach origin/main; git revert --no-edit "$x" >/dev/null; git push -q origin HEAD:main
run --frozen; [ "$rc" = 0 ] && [ ! -e "$ff" ] && ran_case || fail "the revert landing on main did not lift the freeze: $(cat "$T/out")"
"$script" --freeze "$y" >/dev/null; run --frozen; [ "$rc" = 1 ] && ran_case || fail "second freeze"; run --thaw; [ ! -e "$ff" ] && ran_case || fail "--thaw did not clear all"
# a dry run freezes nothing
mkrepo 5; echo 1 > f; g0=$(commit good); echo bad > BADX; x=$(commit culprit); git push -q origin HEAD:main
run --dry-run --failed "$x"; [ "$rc" = 0 ] && [ ! -e "$(git rev-parse --git-common-dir)/lung-tier2-freeze" ] && ran_case || fail "a dry run froze landing"
# the lander honours the freeze set by the watchdog on a CI runner (an open issue labelled tier2-freeze: no file reaches the lander): a non-fix PR is refused (names the sha),
# the fix / the revert get past it, and it lands again once the label is lifted. (The marker FILE is scripts/land's own, tested in scripts/test_land.sh.)
mkrepo 6; echo 1 > f; commit good >/dev/null; git push -q origin HEAD:main; git checkout -q -b feat; echo a > a; commit "feat: a" >/dev/null; git push -q origin feat; git checkout -q main
git checkout -q -b fixb; echo b > b; commit "fix(ci): b" >/dev/null; git push -q origin fixb; git checkout -q main
git checkout -q -b revert/tier2-abc; echo c > c; commit "revert: x" >/dev/null; git push -q origin revert/tier2-abc; git checkout -q main
sha=$(git rev-parse HEAD); echo "$sha" > "$T/labelled"
cat > "$T/gh" <<SH
#!/bin/bash
echo "\$@" >> $T/gh.calls
case "\$1 \$2" in
  "pr view") case "\$3" in 1) tt=feat; ti="feat: a";; 2) tt=fixb; ti="fix(ci): b";; 3) tt=revert/tier2-abc; ti="revert: tier2 fails on abc";; *) exit 1;; esac
     case "\$*" in *"--json body"*) printf "Task-ID: t\$3\\nAgent-Run: journal-\$3\\n";; *"--jq .title"*) echo "\$ti";; *) printf '%s\t%s\tmain\tOPEN\t%s\n' "\$3" "\$tt" "\$ti";; esac;;
  "variable get") echo on;;   # the revert watchdog is ON (red-check honours the freeze label only then)
  "issue list") [ ! -e $T/labelled ] || printf '9\t%s\n' "\$(cut -c1-12 $T/labelled)";;
  "issue edit") rm -f $T/labelled;;
esac
SH
export GH="$T/gh" TIER1_CMD=false GEN_CMD=true; unset TIER2_CMD
lrun() { "$(dirname "$script")/land" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
lrun 1; [ "$rc" = 14 ] && grep -q "FROZEN" "$T/out" && grep -q "${sha:0:12}" "$T/out" && ! grep -q "Tier 1" "$T/out" && ran_case || fail "a non-fix PR was not refused while frozen: $(cat "$T/out")"
lrun 2; grep -q "Tier 1 fails" "$T/out" && ran_case || fail "the fix PR was refused by the freeze: $(cat "$T/out")"
lrun 3; grep -q "Tier 1 fails" "$T/out" && ran_case || fail "the revert PR was refused by the freeze: $(cat "$T/out")"
LAND_FIX_FOR_RED=1 lrun 1; grep -q "Tier 1 fails" "$T/out" && ran_case || fail "LAND_FIX_FOR_RED=1 did not pass the freeze: $(cat "$T/out")"
"$script" --thaw "$sha" >/dev/null; [ ! -e "$T/labelled" ] && ran_case || fail "thaw did not lift the label"; lrun 1; grep -q "Tier 1 fails" "$T/out" && ! grep -q FROZEN "$T/out" && ran_case || fail "the lander stayed frozen after the thaw: $(cat "$T/out")"
ran_done test_tier2_revert
echo "tier2-revert: passing commit: nothing; dry run: nothing pushed; failing commit: halt ref + revert branch + PR, main untouched; later commit not judged while halted; runs serial; re-run idempotent; conflict and off-main sha refused; fixed at HEAD: not reverted (exit 4); culprit bisected; freeze set, honoured by the lander, lifted by revert/green/thaw: ok"
