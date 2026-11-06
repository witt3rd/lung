#!/usr/bin/env bash
# SOAK of the lock-free lander (docs/decisions/0020-lander-without-lock.md). Run by hand on a machine with room (chef or x), NEVER from Tier 1: scripts/soak-land-direct.sh [N]   (default 20)
# In a scratch world (a bare remote with denyNonFastForwards, ONE clone with many worktrees: the way agents share a clone) N worktrees each land one commit through the REAL scripts/land-direct, all at the same instant,
# with a stub Tier 1 of 10-20 s (a repeat attempt re-checks for 1 s: what a delta selection does with LAND_ATTEMPT), plus 4 landing the same hot file and one lander that is killed (kill -9) in the middle of its
# validation. PASS = N exit 0, none busy, the remote's history is base + N + 1 linear, every file present (no lost update), exactly
# one of the hot four landed and the others got exit 11, the killed lander disturbed nobody and no lock or lease file exists anywhere,  The model is mocked: no model is called. Knobs: SOAK_T1_MIN, SOAK_T1_MAX (seconds), SOAK_FULL_RERUN=1 (every attempt pays the full stub Tier 1), SOAK_ATTEMPTS (LAND_ATTEMPTS; default: the tool's).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh
N=${1:-20}; T1MIN=${SOAK_T1_MIN:-10}; T1MAX=${SOAK_T1_MAX:-20}; HOT=4; land=$(pwd)/scripts/land-direct; 
[[ "$N" =~ ^[0-9]+$ ]] && [ "$N" -ge 1 ] || { echo "usage: soak-land-direct.sh [N]" >&2; exit 2; }
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-soak.XXXXXX"); [ -n "${SOAK_KEEP:-}" ] || trap 'rm -rf "$T"' EXIT; export T
fails=0; v() { echo "soak: $*"; }
check() { local what=$1; shift; if "$@" >/dev/null 2>&1; then echo "  ok    $what"; else echo "  FAIL  $what"; fails=$((fails + 1)); fi; }
rc_of() { RC=0; wait "$1" || RC=$?; }   # not in a $( ): only this shell can wait for its children
cat > "$T/tier1.sh" <<SH
if [ "\${LAND_ATTEMPT:-1}" = 1 ] || [ -n "\${SOAK_FULL_RERUN:-}" ]; then sleep \$(( $T1MIN + RANDOM % ($T1MAX - $T1MIN + 1) )); else sleep 1; fi
echo "ok   stub"
SH
printf '#!/bin/sh\nexit 0\n' > "$T/ok"; chmod +x "$T/ok"
export TIER1_CMD="sh $T/tier1.sh" REGEN_CMD="$T/ok" GEN_CMD="$T/ok" RELABEL_CMD="$T/ok" BUILD_CMD="$T/ok" SOAK_FULL_RERUN="${SOAK_FULL_RERUN:-}"
export LAND_DIRECT_LOG="$T/metrics.jsonl"; [ -z "${SOAK_ATTEMPTS:-}" ] || export LAND_ATTEMPTS=$SOAK_ATTEMPTS
trl() { printf 'Task-ID: soak-%s\nAgent-Run: soak' "$1"; }
# world NAME: a bare remote with one clone; the base has the files the lander's own checks read
world() {
  W=$T/$1; mkdir -p "$W"; git init -q --bare -b main "$W/remote.git"; git -C "$W/remote.git" config receive.denyNonFastForwards true
  git clone -q "$W/remote.git" "$W/seed" 2>/dev/null; git -C "$W/seed" config core.hooksPath /dev/null
  mkdir -p "$W/seed/scripts"; printf '# generated\nmaps.txt\n' > "$W/seed/scripts/generated-paths.txt"; printf 'handler_mass 9\nhandler_mass_target 5\n' > "$W/seed/scripts/closure-baseline.txt"; : > "$W/seed/maps.txt"
  printf 'spec/\n' > "$W/seed/scripts/protected-paths.txt"
  echo base > "$W/seed/base.txt"
  git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "chore(test): base" -m "$(trl base)"; git -C "$W/seed" push -q origin HEAD:main
  git clone -q "$W/remote.git" "$W/clone" 2>/dev/null; git -C "$W/clone" config core.hooksPath /dev/null
}
wt() { git -C "$W/clone" worktree add -q "$W/$1" -b "$1" origin/main; git -C "$W/$1" config core.hooksPath /dev/null; }
commit_file() { echo "${3:-$2}" > "$W/$1/$2"; git -C "$W/$1" add -A; git -C "$W/$1" commit -qm "${4:-feat(test): $2}" -m "$(trl "$2")"; }
remote_has() { git -C "$W/remote.git" cat-file -e "main:$1" 2>/dev/null; }
declare -A pid
go() { ( cd "$W/$1" && exec "$land" >"$W/$1.out" 2>&1 ) & pid[$1]=$!; }

world flood
for i in $(seq 1 "$N"); do wt "w$i"; commit_file "w$i" "f$i.txt"; done
for k in $(seq 1 "$HOT"); do wt "hot$k"; commit_file "hot$k" hot.txt "hot $k" "feat(test): hot $k"; done
wt victim; commit_file victim victim.txt
base=$(git -C "$W/remote.git" rev-list --count main); t0=$(date +%s)
for i in $(seq 1 "$N"); do go "w$i"; done; for k in $(seq 1 "$HOT"); do go "hot$k"; done; go victim
sleep $(( T1MIN / 2 > 0 ? T1MIN / 2 : 1 )); kill -9 "${pid[victim]}"; wait "${pid[victim]}" 2>/dev/null || true; v "killed one lander (kill -9) mid-validation; $((N + HOT)) others running"
ok=0; busy=0; bad=0
for i in $(seq 1 "$N"); do rc_of "${pid[w$i]}"; if [ "$RC" = 0 ]; then ok=$((ok + 1)); else bad=$((bad + 1)); echo "w$i exit $RC" >&2; tail -4 "$W/w$i.out" >&2; fi; ! grep -qi 'busy' "$W/w$i.out" || busy=$((busy + 1)); done
hot0=0; hot11=0; hotwin=; for k in $(seq 1 "$HOT"); do rc_of "${pid[hot$k]}"; [ "$RC" != 0 ] || { hot0=$((hot0 + 1)); hotwin=$k; }; [ "$RC" != 11 ] || hot11=$((hot11 + 1)); done
v "$N landers: $ok exit 0, $bad not; hot file: $hot0 landed, $hot11 conflicted (11); wall $(( $(date +%s) - t0 ))s"
files_ok() { local i; for i in $(seq 1 "$N"); do remote_has "f$i.txt" || return 1; done; }
rshow() { git -C "$W/remote.git" show "main:$1"; }   # a file on the remote's main (never `| grep -q`: the pipefail lint refuses it)
rcount() { git -C "$W/remote.git" rev-list --count main; }
linear() { local m; m=$(git -C "$W/remote.git" rev-list --merges main); [ -z "$m" ]; }
history_ok() { [ "$(rcount)" = "$1" ] && linear; }
hot_is() { [ "$(rshow hot.txt)" = "hot $1" ]; }
no_file() { ! git -C "$W/remote.git" cat-file -e "main:$1" 2>/dev/null; }
no_lock() { local f; f=$(find "$W/clone/.git" \( -name 'land.lock' -o -name 'land.lease*' -o -name '*.lock' \) 2>/dev/null | LC_ALL=C sort); [ -z "$f" ]; }
check "all $N landers exit 0" test "$ok" = "$N"
check "none of them was told 'busy'" test "$busy" = 0
check "every one of the $N files is on main (no lost update)" files_ok
check "the remote history is base + $N + 1 (the one hot winner), linear, no merge commit" history_ok $((base + N + 1))
check "exactly one of the four on the hot file landed and the other three got exit 11" test "$hot0" = 1 -a "$hot11" = $((HOT - 1))
check "the hot file on main is the winner's, nothing of the losers" hot_is "$hotwin"
check "the killed lander's change is not on main and it disturbed nobody" no_file victim.txt
check "no lock or lease file anywhere in the clone" no_lock
v "attempts per landing (metrics): $(python3 -c 'import json,sys; a=[json.loads(l)["attempts"] for l in open(sys.argv[1]) if l.strip() and json.loads(l)["result"]=="landed"]; print({"n": len(a), "max": max(a), "mean": round(sum(a)/len(a), 1)})' "$LAND_DIRECT_LOG")"

[ "$fails" = 0 ] && { echo "SOAK PASSED"; exit 0; } || { echo "SOAK FAILED: $fails check(s)" >&2; exit 1; }
