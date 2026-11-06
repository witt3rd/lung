#!/usr/bin/env bash
# Tier 1: scripts/land-revert (docs/decisions/0021-land-revert.md) against scratch worlds: a REAL bare remote (denyNonFastForwards), a real clone with worktrees, the REAL scripts/land-direct and scripts/protected-set.sh
# (no mock of any component of this repository). Only what is too heavy for a self-test is replaced, through the lander's own environment knobs: Tier 1 itself ("fails while a file BAD exists", counts its runs) and the generators.
# (scripts/test_land_direct.sh does the same).
# It finds the first failing commit by BISECTING with Tier 1 and reverts it as a true revert that lands through land-direct on a red main; widens to later commits on the same files (at most 5), takes main's side of a
# conflict in generated files; alerts (exit 3) instead of guessing: a failure that does not reproduce is not reverted, an infra failure, a revert of a revert, a second culprit (the revert must be green by itself: no inherited
# red), a held repository (no Tier 1 is run), a culprit that touches the lander's own files (an alert: the owner lands that revert by hand). It never pushes by itself.
export LC_ALL=C
set -euo pipefail
unset LUNG_SELECT LUNG_SELECT_BASE LAND_LOCK_HELD LAND_FAIL_PATTERN LAND_ATTEMPTS LAND_DEADLINE LUNG_DEPTH
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
R=$(pwd)/scripts/land-revert; L=$(pwd)/scripts/land-direct;
fail() { echo "tier1: land-revert: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; export T
printf '#!/bin/sh\necho x >> "$T/t1.count"\nif [ -e BAD ]; then echo "FAIL scripts/test_bad.sh: exit 1 after 0 s (re-run alone: exit 1)"; exit 1; fi\nif [ -e INFRA ]; then echo "fatal: RPC failed; curl 56"; exit 1; fi\necho "ok   stub"\n' > "$T/tier1.sh"
printf '#!/bin/sh\nexit 0\n' > "$T/ok"; chmod +x "$T/ok"
export TIER1_CMD="sh $T/tier1.sh" GEN_CMD="$T/ok" LAND_DIRECT_LOG="$T/metrics.jsonl"
n_world=0
world() {   # world: a fresh bare remote (main = one base commit), a seed clone to make commits on the remote, and a worker clone $T/w$n with the common dir the lander and land-revert share
  n_world=$((n_world + 1)); W=$T/w$n_world; mkdir -p "$W"; git init -q --bare -b main "$W/remote.git"; git -C "$W/remote.git" config receive.denyNonFastForwards true
  git clone -q "$W/remote.git" "$W/seed" 2>/dev/null; git -C "$W/seed" config core.hooksPath /dev/null
  mkdir -p "$W/seed/scripts"; printf '# generated\nmaps.txt\n' > "$W/seed/scripts/generated-paths.txt"; printf 'handler_mass 9\nhandler_mass_target 5\n' > "$W/seed/scripts/closure-baseline.txt"; echo base > "$W/seed/maps.txt"
  printf 'scripts/land-own.sh\nscripts/protected-paths.txt\n' > "$W/seed/scripts/protected-paths.txt"; echo own > "$W/seed/scripts/land-own.sh"; mkdir -p "$W/seed/spec"; echo s0 > "$W/seed/spec/s.txt"
  git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "chore(test): base" -m "Task-ID: seed"; git -C "$W/seed" push -q origin HEAD:main; good=$(git -C "$W/remote.git" rev-parse main)
  git clone -q "$W/remote.git" "$W/r" 2>/dev/null; git -C "$W/r" config core.hooksPath /dev/null; : > "$T/t1.count"
}
wr() { local f=$1 c=$2 s=${3:-feat: $1}; shift 3 || true; mkdir -p "$(dirname "$W/seed/$f")"; git -C "$W/seed" pull -q origin main; printf '%s\n' "$c" > "$W/seed/$f"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "$s" -m "Task-ID: t-$f"; git -C "$W/seed" push -q origin HEAD:main; }
head_() { git -C "$W/remote.git" rev-parse main; }
has() { git -C "$W/remote.git" cat-file -e "main:$1" 2>/dev/null; }
show() { git -C "$W/remote.git" show "main:$1"; }
rv() { ( cd "$W/r" && "$R" "$@" ) >"$T/out" 2>&1 && rc=0 || rc=$?; }
jf() { python3 -c 'import json,sys; print(json.loads(sys.stdin.read().splitlines()[-1])[sys.argv[1]])' "$1" < "$T/out"; }
t1n() { wc -l < "$T/t1.count" | tr -d ' '; }

# 1. BISECT: the first failing of sixteen commits is found with few Tier 1 runs, reverted and landed (through the real land-direct) on a red main, as a true revert naming the culprit and carrying its Task-ID
world; for i in $(seq 1 10); do wr "f$i.txt" "$i"; done; wr BAD x "feat: c11 breaks it"; culprit=$(head_); for i in $(seq 12 16); do wr "f$i.txt" "$i"; done; bad=$(head_); before=$(git -C "$W/remote.git" rev-list --count main)
: > "$T/t1.count"; rv --bad "$bad" --good "$good"
[ "$rc" = 0 ] && [ "$(jf result)" = reverted ] && [ "$(jf culprit)" = "$culprit" ] && [ "$(jf reverted)" = 1 ] && grep -q "the culprit is ${culprit:0:12}" "$T/out" && ran_case || fail "the bisect did not revert the first failing commit (exit $rc): $(cat "$T/out")"
only_gone() { ! has BAD && for i in $(seq 1 10) $(seq 12 16); do has "f$i.txt" || return 1; done; }
only_gone && ran_case || fail "main still has BAD, or lost another commit's file"
msg=$(git -C "$W/remote.git" log -1 --format=%B main)
[ "$(git -C "$W/remote.git" rev-list --count main)" = "$((before + 1))" ] && [[ "$msg" == "revert: feat: c11 breaks it"* && "$msg" == *"This reverts commit $culprit"* && "$msg" == *"Task-ID: t-BAD"* && "$msg" == *"Agent-Run: land-revert"* ]] && [ -z "$(git -C "$W/remote.git" rev-list --merges main)" ] && ran_case || fail "not one linear true revert carrying the culprit's Task-ID: $msg"
[ "$(t1n)" -le 8 ] && ran_case || fail "not a bisect: $(t1n) Tier 1 runs for 16 commits"
h1=$(head_); rv --bad "$bad" --good "$good"; [ "$rc" = 0 ] && [ "$(jf result)" = already-reverted ] && [ "$(head_)" = "$h1" ] && ran_case || fail "a second run for the same red pushed again (exit $rc): $(cat "$T/out")"
# 2. nothing it cannot reproduce, no guessing, bad input
world; for i in 1 2 3; do wr "f$i.txt" "$i"; done; bad=$(head_); b0=$(head_)
rv --bad "$bad" --good "$good"; [ "$rc" = 0 ] && [ "$(jf result)" = green ] && grep -q "does not reproduce" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "a Tier 1 that is green on --bad was reverted or not named (exit $rc): $(cat "$T/out")"
rv --bad "$good" --good "$bad"; [ "$rc" = 2 ] && ran_case || fail "--good that is not an ancestor of --bad was accepted (exit $rc)"
rv --bad "$bad"; [ "$rc" = 2 ] && ran_case || fail "--good is required (exit $rc)"
rv --bad "$bad" --good "$good" --culprit "$bad"; [ "$rc" = 2 ] && ran_case || fail "--culprit with --bad/--good was accepted"
rv --nonsense; [ "$rc" = 2 ] && ran_case || fail "an unknown flag was accepted"
# 3. --dry-run names the culprit and pushes nothing, runs Tier 1 only to find it
world; wr a.txt 1 "feat: ok"; wr BAD x "feat: breaks"; culprit=$(head_); wr b.txt 2 "feat: after"; bad=$(head_); b0=$(head_)
rv --dry-run --bad "$bad" --good "$good"; [ "$rc" = 0 ] && [ "$(jf result)" = dry-run ] && grep -q "the culprit is ${culprit:0:12}" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "dry run (exit $rc): $(cat "$T/out")"
# 4. the revert conflicts with a later commit on the same file: the later commits on the same files go too, newest first; the unrelated commit stays
world; git -C "$W/seed" pull -q origin main; echo 1 > "$W/seed/f.txt"; : > "$W/seed/BAD"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "feat: c1 breaks it and writes f" -m "Task-ID: t-c1"; git -C "$W/seed" push -q origin HEAD:main; culprit=$(head_)
wr f.txt 2 "feat: c2 edits f"; wr other.txt o "feat: c3 elsewhere"; bad=$(head_); rv --bad "$bad" --good "$good"
[ "$rc" = 0 ] && [ "$(jf reverted)" = 2 ] && ! has BAD && ! has f.txt && has other.txt && ran_case || fail "a conflicting revert did not widen to the dependent and land (exit $rc): $(cat "$T/out")"
# 5. more than five dependents: an alert, nothing reverted or pushed
world; git -C "$W/seed" pull -q origin main; echo 1 > "$W/seed/f.txt"; : > "$W/seed/BAD"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "feat: c1 breaks it and writes f" -m "Task-ID: t-c1"; git -C "$W/seed" push -q origin HEAD:main
for i in 2 3 4 5 6 7; do wr f.txt "$i" "feat: c$i edits f"; done; bad=$(head_); b0=$(head_); rv --bad "$bad" --good "$good"
[ "$rc" = 3 ] && [ "$(jf result)" = alert ] && grep -q "more than 5" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "more than five dependents were not an alert (exit $rc): $(cat "$T/out")"
# 6. a conflict ONLY in a generated file (scripts/generated-paths.txt: maps.txt) takes main's side; the real lander regenerates and lands it
world; git -C "$W/seed" pull -q origin main; echo culprit > "$W/seed/maps.txt"; : > "$W/seed/BAD"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "feat: c1 breaks it and edits maps" -m "Task-ID: t-c1"; git -C "$W/seed" push -q origin HEAD:main; culprit=$(head_)
wr maps.txt later "chore: regenerate maps"; wr x.txt 1 "feat: x"; bad=$(head_); rv --bad "$bad" --good "$good"
[ "$rc" = 0 ] && [ "$(jf reverted)" = 1 ] && ! has BAD && [ "$(show maps.txt)" = later ] && has x.txt && ran_case || fail "a conflict only in a generated file was not resolved with main's side (exit $rc): $(cat "$T/out")"
# 7. a failure that does not name a commit: an INFRA failure (scripts/infra-re.sh) is never reverted; a revert of a revert is an alert; Watchdog-Skip is respected
world; wr a.txt 1 "feat: ok"; wr INFRA x "feat: lucky"; bad=$(head_); b0=$(head_); rv --bad "$bad" --good "$good"
[ "$rc" = 3 ] && grep -q "INFRA failure" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "an infra failure was reverted or not an alert (exit $rc): $(cat "$T/out")"
world; wr a.txt 1 "feat: ok"; git -C "$W/seed" pull -q origin main; : > "$W/seed/BAD"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm 'revert: feat: something' -m "Task-ID: t-r"; git -C "$W/seed" push -q origin HEAD:main; bad=$(head_); b0=$(head_)
rv --bad "$bad" --good "$good"; [ "$rc" = 3 ] && grep -q "itself a revert" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "a revert that broke main was reverted again (exit $rc): $(cat "$T/out")"
world; git -C "$W/seed" pull -q origin main; : > "$W/seed/BAD"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm 'feat: skip me' -m "$(printf 'Task-ID: t-s\nWatchdog-Skip: a person decides')"; git -C "$W/seed" push -q origin HEAD:main; bad=$(head_); b0=$(head_)
rv --bad "$bad" --good "$good"; [ "$rc" = 3 ] && grep -q "Watchdog-Skip" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "Watchdog-Skip was not respected (exit $rc): $(cat "$T/out")"
# 8. TWO CULPRITS: the revert of the first must be green by ITSELF (the lander takes no inherited red from land-revert): the red is not cured, so it is an alert and nothing lands
world; wr a.txt 1 "feat: ok"; wr BAD x "feat: first culprit"; culprit=$(head_); wr b.txt 2 "feat: fine"; wr BAD2 y "feat: second culprit"; printf '#!/bin/sh\necho x >> "$T/t1.count"\nif [ -e BAD ] || [ -e BAD2 ]; then echo "FAIL scripts/test_x.sh: exit 1 after 1 s"; exit 1; fi\n' > "$T/tier1.two"
bad=$(head_); b0=$(head_); TIER1_CMD="sh $T/tier1.two" rv --bad "$bad" --good "$good"
[ "$rc" = 3 ] && grep -q "does not pass Tier 1 by itself" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "a revert that does not cure the red (a second culprit) landed or was not an alert (exit $rc): $(cat "$T/out")"
# 9. THE HOLD is the only manual stop: a held repository costs NO Tier 1 run (also an expired hold is not in force)
world; wr BAD x "feat: breaks"; bad=$(head_); b0=$(head_); ( cd "$W/r" && "$L" --hold "operator says wait" --owner dt --for 1h ) >/dev/null 2>&1; : > "$T/t1.count"
rv --bad "$bad" --good "$good"; [ "$rc" = 3 ] && grep -q "HOLD in force" "$T/out" && [ "$(t1n)" = 0 ] && [ "$(head_)" = "$b0" ] && ran_case || fail "a hold did not stop land-revert before any Tier 1 (exit $rc, $(t1n) runs): $(cat "$T/out")"
hm=$(git -C "$W/r" rev-parse --path-format=absolute --git-common-dir)/lung-land-hold; sed -i "s/^expires=.*/expires=$(( $(date +%s) - 5 ))/" "$hm"; rv --bad "$bad" --good "$good"
[ "$rc" = 0 ] && ! has BAD && ran_case || fail "an expired hold stopped land-revert (exit $rc): $(cat "$T/out")"
world; wr BAD x "feat: breaks"; culprit=$(head_); b0=$(head_); ( cd "$W/r" && "$L" --hold "mid" --owner dt --for 1h ) >/dev/null 2>&1
rv --culprit "$culprit"; [ "$rc" = 3 ] && grep -q "HOLD in force" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "--culprit ignored the hold (exit $rc): $(cat "$T/out")"
# 10. A change that LOOKS protected (spec/) is reverted with no ask (nothing is protected but the lander's own files); a culprit that touches a lander-own file (scripts/land-own.sh, listed in the world's
# scripts/protected-paths.txt) is refused by the lander (12) and is an alert: the owner lands that revert by hand
world; git -C "$W/seed" pull -q origin main; echo s1 > "$W/seed/spec/s.txt"; : > "$W/seed/BAD"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "feat: spec change that breaks main" -m "Task-ID: t-p"; git -C "$W/seed" push -q origin HEAD:main; culprit=$(head_)
wr z.txt 1 "feat: z"; bad=$(head_); rv --bad "$bad" --good "$good"
[ "$rc" = 0 ] && [ "$(jf result)" = reverted ] && ! has BAD && [ "$(show spec/s.txt)" = s0 ] && has z.txt && ran_case || fail "a revert of a spec change did not land with no ask (exit $rc): $(cat "$T/out")"
world; git -C "$W/seed" pull -q origin main; echo changed > "$W/seed/scripts/land-own.sh"; : > "$W/seed/BAD"; git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "feat: lander-own change that breaks main" -m "Task-ID: t-o"; git -C "$W/seed" push -q origin HEAD:main; culprit=$(head_)
wr z.txt 1 "feat: z"; bad=$(head_); b0=$(head_); rv --bad "$bad" --good "$good"
[ "$rc" = 3 ] && grep -q "touches the lander's own files" "$T/out" && [ "$(head_)" = "$b0" ] && ran_case || fail "a revert of a lander-own file landed or was not an alert (exit $rc): $(cat "$T/out")"
# 11. --culprit: no reproduction, no bisection, exactly this commit; bad input
world; wr a.txt 1 "feat: a"; wr b.txt 2 "feat: b"; target=$(head_); wr c.txt 3 "feat: c"; : > "$T/t1.count"; rv --culprit "$target"
[ "$rc" = 0 ] && ! has b.txt && has a.txt && has c.txt && grep -q "^revert: feat: b" <<<"$(git -C "$W/remote.git" log -1 --format=%s main)" && ran_case || fail "--culprit did not revert exactly that commit (exit $rc): $(cat "$T/out")"
rv --culprit 0000000000000000000000000000000000000000; [ "$rc" = 2 ] && ran_case || fail "an unknown --culprit was accepted"
rv --culprit "$(git -C "$W/remote.git" rev-list --max-parents=0 main)"; [ "$rc" = 2 ] && ran_case || fail "--culprit on the root commit (no parent) was accepted (exit $rc)"
# 12. it never pushes by itself and never forces: the revert lands through land-direct (a hostile culprit message cannot make it do more)
code=$(grep -v '^[[:space:]]*#' "$R"); [[ "$code" != *"git push"* && "$code" != *"--force"* && "$code" != *"push "* ]] && [[ "$code" == *'land-direct"'* ]] && ran_case || fail "land-revert pushes by itself or does not land through land-direct"
# a run leaves no run directory or worktree behind
[ -z "$(git -C "$W/r" worktree list --porcelain | grep 'lung-land-direct/run\.' || true)" ] && ran_case || fail "a land-revert run left a worktree registered in its scratch clone"
# 13. the workflow (never run on a runner by any test; structural cases): off unless the variable says on, only after a FAILED push run of ci, one watchdog at a time, never a pull-request trigger or a fork's code, calls land-revert
wf=.github/workflows/land-revert.yml; w=$(cat "$wf")
[[ "$w" == *"vars.LUNG_REVERT == 'on'"* && "$w" == *"workflow_run.conclusion == 'failure'"* && "$w" == *"workflow_run.event == 'push'"* ]] && ran_case || fail "the workflow is not off by default or not limited to a failed push run"
[[ "$w" == *"group: land-revert"* && "$w" == *"cancel-in-progress: false"* ]] && ran_case || fail "the workflow is not a single writer"
[[ "$w" != *pull_request* && "$w" != *"ref: \${{"* && "$w" == *"ref: main"* && "$w" == *"scripts/land-revert --bad"* ]] && ran_case || fail "the workflow runs a pull request's code or does not call land-revert on main"
ran_done test_land_revert
echo "tier1: land-revert: bisects to the first failing commit and lands a true revert through land-direct on a red main; widens to dependents, takes main's side of a generated-file conflict; alerts (never guesses) for a flake, infra, a revert of a revert, a second culprit, a hold, a culprit in the lander's own files; ok"
