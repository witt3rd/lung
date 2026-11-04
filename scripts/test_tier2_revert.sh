#!/usr/bin/env bash
# Tier 1: scripts/tier2-revert.sh can fail and can act. Against a local bare remote (no network, no gh: a recording shim) with a stand-in Tier 2
# ("fails when BAD exists"): a passing commit opens nothing; --dry-run opens nothing; a failing commit gets a revert branch pushed (main untouched)
# and a PR command; a re-run proposes nothing twice; tier2 runs are serial; a failure halts merging (a ref the merger checks) until cleared and later commits are not judged meanwhile; a conflicting revert and an off-main sha are refused; an already-reverted commit is skipped.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
script=$(pwd)/scripts/tier2-revert.sh
fail() { echo "tier1: tier2-revert: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
printf '#!/bin/sh\necho "$@" >> %s/gh.calls\n' "$T" > "$T/gh"; chmod +x "$T/gh"
export GH="$T/gh" TIER2_CMD='test ! -e BAD' TIER2_HALT=1     # halting is opt-in (Tier 2 is not a gate); the default is checked below
commit() { git add -A; git commit -qm "$1"; git rev-parse HEAD; }
echo 1 > f; c1=$(commit good); echo bad > BAD; c2=$(commit "bad change"); echo 2 > g; c3=$(commit later); git push -q origin HEAD:main
run() { "$script" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
remote_branches() { git ls-remote --heads origin 'revert/*' | wc -l; }
clean() { [ "$(git worktree list | wc -l)" = 1 ] || fail "$1: scratch worktrees left behind"; [ -z "$(git branch --list 'revert/*')" ] || fail "$1: local revert branch left behind"; }
main_before=$(git ls-remote origin refs/heads/main)
run "$c1"; [ "$rc" = 0 ] && [ ! -e "$T/gh.calls" ] && [ "$(remote_branches)" = 0 ] || fail "a passing commit opened a revert"; clean pass
# serial: two overlapping runs never overlap their tier2 (a lock)
( TIER2_CMD='echo s >> '"$T"'/ser.log; sleep 1; echo e >> '"$T"'/ser.log'; "$script" "$c1" >/dev/null 2>&1 & "$script" "$c1" >/dev/null 2>&1 & wait )
[ "$(tr -d '\n' < "$T/ser.log")" = "sese" ] || fail "tier2 runs overlapped: $(tr -d '\n' < "$T/ser.log")"
"$script" --halted >/dev/null || fail "halted before any failure"
run --dry-run "$c2"; [ "$rc" = 0 ] && grep -q "dry run: would push" "$T/out" && [ ! -e "$T/gh.calls" ] && [ "$(remote_branches)" = 0 ] || fail "dry run pushed or called gh: $(cat "$T/out")"; clean dry; "$script" --halted >/dev/null || fail "a dry run wrote the halt"
run "$c2"; [ "$rc" = 0 ] || fail "failing commit: revert not proposed: $(cat "$T/out")"
[ "$(remote_branches)" = 1 ] && grep -q -- "--base main --head revert/tier2-${c2:0:12}" "$T/gh.calls" || fail "no revert branch / PR command"
[ "$(git ls-remote origin refs/heads/main)" = "$main_before" ] || fail "main was touched"
git fetch -q origin; git show "origin/revert/tier2-${c2:0:12}:g" >/dev/null || fail "the revert dropped later work"; ! git cat-file -e "origin/revert/tier2-${c2:0:12}:BAD" 2>/dev/null || fail "the revert kept BAD"
"$script" --halted >"$T/out" && fail "no halt after a tier2 failure"; grep -q "${c2:0:12}" "$T/out" || fail "halt does not name the failing merge"
run "$c3"; [ "$rc" = 3 ] && grep -q "not judged" "$T/out" || fail "a later commit was judged while halted (rc=$rc)"
git log -1 --format=%s "origin/revert/tier2-${c2:0:12}" | grep '^Revert' >/dev/null || fail "not a git revert commit"; clean real
n=$(wc -l < "$T/gh.calls"); run "$c2"; [ "$rc" = 0 ] && grep -q "already proposed" "$T/out" && [ "$(wc -l < "$T/gh.calls")" = "$n" ] || fail "a re-run proposed a second revert: $(cat "$T/out")"; clean rerun
run deadbeef; [ "$rc" = 2 ] || fail "an unknown sha was accepted"
git checkout -q -b side "$c1"; echo s > s; s1=$(commit side); git checkout -q -; run "$s1"; [ "$rc" = 2 ] || fail "a sha off main was accepted"
# a revert that conflicts with later work is refused, no branch is pushed
echo changed > BAD; git add -A; git commit -qm "edit BAD later"; git push -q origin HEAD:main
git push -q origin --delete "revert/tier2-${c2:0:12}"; "$script" --clear >/dev/null; "$script" --halted >/dev/null || fail "--clear did not clear the halt"
run "$c2"; [ "$rc" = 1 ] && [ "$(remote_branches)" = 0 ] && grep -q conflicts "$T/out" || fail "a conflicting revert was not refused: $(cat "$T/out")"; clean conflict
"$script" --halted >/dev/null && fail "a failure whose revert conflicts did not halt merging"; "$script" --clear >/dev/null
# by default a failure does NOT halt merging (Tier 2 is not a gate): the conflicting revert is still refused, but no halt ref is written
( unset TIER2_HALT; run "$c2"; [ "$rc" = 1 ] && grep -q conflicts "$T/out" && "$script" --halted >/dev/null ) || fail "a failure halted merging without TIER2_HALT=1"
# an already-reverted commit is skipped
git revert --no-edit "$c3" >/dev/null; git push -q origin HEAD:main
run "$c3"; [ "$rc" = 0 ] && grep -q "already reverted" "$T/out" || fail "an already-reverted commit was not skipped: $(cat "$T/out")"
echo "tier2-revert: passing commit: nothing; dry run: nothing pushed; failing commit: halt ref + revert branch + PR, main untouched; later commit not judged while halted; runs serial; re-run idempotent; conflict and off-main sha refused: ok"
