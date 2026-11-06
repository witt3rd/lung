#!/usr/bin/env bash
# SOAK of the lock-free lander (docs/decisions/0020-lander-without-lock.md). Run by hand on a machine with room (chef or x), NEVER from Tier 1: scripts/soak-land-direct.sh [N]   (default 20)
# In a scratch world (a bare remote with denyNonFastForwards, ONE clone with many worktrees: the way agents share a clone) N worktrees each land one commit through the REAL scripts/land-direct, all at the same instant,
# with a stub Tier 1 of 10-20 s (a repeat attempt re-checks for 1 s: what a delta selection does with LAND_ATTEMPT), plus 4 landing the same hot file and one lander that is killed (kill -9) in the middle of its
# validation. Then, apart, a race for one real approval (the real scripts/protected-approvals.sh). PASS = N exit 0, none busy, the remote's history is base + N + 1 linear, every file present (no lost update), exactly
# one of the hot four landed and the others got exit 11, the killed lander disturbed nobody and no lock or lease file exists anywhere, and the approval race landed the approved edit exactly once while an unapproved
# edit was refused (12). The model is mocked: no model is called. Knobs: SOAK_T1_MIN, SOAK_T1_MAX (seconds), SOAK_FULL_RERUN=1 (every attempt pays the full stub Tier 1), SOAK_ATTEMPTS (LAND_ATTEMPTS; default: the tool's).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh
N=${1:-20}; T1MIN=${SOAK_T1_MIN:-10}; T1MAX=${SOAK_T1_MAX:-20}; HOT=4; land=$(pwd)/scripts/land-direct; pa=$(pwd)/scripts/protected-approvals.sh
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
cp "$T/ok" "$T/gh"   # red-check reads CI through gh: this one finds nothing (no run, not red)
export TIER1_CMD="sh $T/tier1.sh" REGEN_CMD="$T/ok" GEN_CMD="$T/ok" RELABEL_CMD="$T/ok" BUILD_CMD="$T/ok" GH="$T/gh" RED_TIER1_WAIT=0 RED_SLEEP="$T/ok" SOAK_FULL_RERUN="${SOAK_FULL_RERUN:-}"
export LAND_DIRECT_LOG="$T/metrics.jsonl"; [ -z "${SOAK_ATTEMPTS:-}" ] || export LAND_ATTEMPTS=$SOAK_ATTEMPTS
trl() { printf 'Task-ID: soak-%s\nAgent-Run: soak' "$1"; }
# world NAME: a bare remote with one clone; the base has the files the lander's own checks read
world() {
  W=$T/$1; mkdir -p "$W"; git init -q --bare -b main "$W/remote.git"; git -C "$W/remote.git" config receive.denyNonFastForwards true
  git clone -q "$W/remote.git" "$W/seed" 2>/dev/null; git -C "$W/seed" config core.hooksPath /dev/null
  mkdir -p "$W/seed/scripts"; printf '# generated\nmaps.txt\n' > "$W/seed/scripts/generated-paths.txt"; printf 'handler_mass 9\nhandler_mass_target 5\n' > "$W/seed/scripts/closure-baseline.txt"; : > "$W/seed/maps.txt"
  printf 'spec/\n' > "$W/seed/scripts/protected-paths.txt"
  [ "$1" != approval ] || { mkdir -p "$W/seed/spec"; printf 'a\nb\nc\nd\ne\n' > "$W/seed/spec/gate.txt"; }
  printf '# approvals\n' > "$W/seed/scripts/protected-approvals.txt"; echo base > "$W/seed/base.txt"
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
gate_is() { local c; c=$(rshow spec/gate.txt); c=${c//$'\n'/ }; [ "$c" = "$1" ]; }
consumed() { local c; c=$(rshow scripts/protected-approvals.txt); [[ "$c" != *"the one approval"* ]]; }
check "all $N landers exit 0" test "$ok" = "$N"
check "none of them was told 'busy'" test "$busy" = 0
check "every one of the $N files is on main (no lost update)" files_ok
check "the remote history is base + $N + 1 (the one hot winner), linear, no merge commit" history_ok $((base + N + 1))
check "exactly one of the four on the hot file landed and the other three got exit 11" test "$hot0" = 1 -a "$hot11" = $((HOT - 1))
check "the hot file on main is the winner's, nothing of the losers" hot_is "$hotwin"
check "the killed lander's change is not on main and it disturbed nobody" no_file victim.txt
check "no lock or lease file anywhere in the clone" no_lock
v "attempts per landing (metrics): $(python3 -c 'import json,sys; a=[json.loads(l)["attempts"] for l in open(sys.argv[1]) if l.strip() and json.loads(l)["result"]=="landed"]; print({"n": len(a), "max": max(a), "mean": round(sum(a)/len(a), 1)})' "$LAND_DIRECT_LOG")"

# ---- a race for one real approval: base holds ONE approval record for one edit of a protected file (the real scripts/protected-approvals.sh judges it)
world approval; export TIER1_CMD="sleep 3"
drop() { sed -i "$2" "$W/$1/spec/gate.txt"; [ "${3:-}" != consume ] || sed -i '/ | the one approval | /d' "$W/$1/scripts/protected-approvals.txt"; git -C "$W/$1" add -A; git -C "$W/$1" commit -qm "feat(test): drop a line ($1)" -m "$(trl "$1")"; }
wt hh; drop hh 2d; h=$(cd "$W/hh" && "$pa" --print-hash @protected origin/main HEAD 2>/dev/null)
git -C "$W/seed" pull -q origin main; printf 'spec/gate.txt | %s | the one approval | %s\n' "$h" "$(date -u +%F)" >> "$W/seed/scripts/protected-approvals.txt"
git -C "$W/seed" add -A; git -C "$W/seed" commit -qm "chore(approvals): the one approval" -m "$(trl approval)"; git -C "$W/seed" push -q origin HEAD:main; git -C "$W/clone" fetch -q origin
wt a1; drop a1 2d consume; commit_file a1 x1.txt; wt a2; drop a2 2d consume; commit_file a2 x2.txt
wt un; drop un 5d; go a1; go a2; go un; rc_of "${pid[a1]}"; ra1=$RC; rc_of "${pid[a2]}"; ra2=$RC; rc_of "${pid[un]}"; run=$RC
v "approval race: two landers of the approved edit exit $ra1 and $ra2, the unapproved edit exits $run"
check "both landers of the approved edit end with exit 0 (the first consumed the approval; the second no longer carries a protected edit once rebased)" test "$ra1" = 0 -a "$ra2" = 0
check "the approved edit is on main exactly once (a c d e) and the record is consumed" gate_is "a c d e "
check "the record is consumed" consumed
check "the unapproved edit was refused (12)" test "$run" = 12
check "and nothing of it reached main (line e is still there)" gate_is "a c d e "
[ "$fails" = 0 ] && { echo "SOAK PASSED"; exit 0; } || { echo "SOAK FAILED: $fails check(s)" >&2; exit 1; }
