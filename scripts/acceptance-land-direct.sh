#!/usr/bin/env bash
# ACCEPTANCE of the lock-free lander on the REAL tree (docs/decisions/0020-lander-without-lock.md; docs/gate-mechanism-acceptance.md): ONE REAL APPROVAL END TO END, then a race for it. Run by hand on chef or x (it runs the real
# Tier 1 several times), NEVER from Tier 1: scripts/acceptance-land-direct.sh [REV]   (REV default HEAD; needs a built .lake in this checkout, which is copied to the scratch worktrees as the lander does)
# A scratch world: a bare remote whose main is ONE root commit with REV's tree, one clone, worktrees. The change is a comment line appended to CODEOWNERS (a real protected path that is not gate-defining). Steps, all through the
# REAL scripts/land-direct with the REAL Tier 1 (delta selection), the real gates and the real scripts/protected-approvals.sh (only GH is a stub: no CI is read):
#   1. the change with no approval on main: refused (12), nothing lands;  2. the approval record alone (its own commit, the exact diff hash the real script prints): lands;
#   3. then two landers of the approved change at the same instant (the second carries one extra file) and a lander of a DIFFERENT protected edit with no record: the approved change lands exactly once and consumes its record,
#      both approved landers exit 0, the other edit is refused (12), nothing of it reaches main.
# PASS prints ACCEPTANCE PASSED. The model is mocked: no model is called.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh
root=$(pwd); rev=${1:-HEAD}; land=$root/scripts/land-direct
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-accept.XXXXXX"); [ -n "${ACCEPT_KEEP:-}" ] || trap 'rm -rf "$T"' EXIT
fails=0; v() { echo "acceptance: $*"; }
check() { local what=$1; shift; if "$@" >/dev/null 2>&1; then echo "  ok    $what"; else echo "  FAIL  $what"; fails=$((fails + 1)); fi; }
printf '#!/bin/sh\nexit 0\n' > "$T/gh"; chmod +x "$T/gh"; export GH="$T/gh" RED_TIER1_WAIT=0 RED_SLEEP="$T/gh" LAND_DIRECT_LOG="$T/metrics.jsonl"
git_snapshot_repo "$rev" "$T/remote.git"; git -C "$T/remote.git" config receive.denyNonFastForwards true
git clone -q "$T/remote.git" "$T/clone" 2>/dev/null; git -C "$T/clone" config core.hooksPath /dev/null
[ ! -d "$root/.lake" ] || cp -a --reflink=auto "$root/.lake" "$T/clone/.lake"
wt() { git -C "$T/clone" worktree add -q "$T/$1" -b "$1" origin/main; git -C "$T/$1" config core.hooksPath /dev/null; }
trl() { printf 'Task-ID: acceptance-%s\nAgent-Run: acceptance' "$1"; }
edit() { printf '# %s\n' "$2" >> "$T/$1/CODEOWNERS"; [ "${3:-}" != consume ] || sed -i '/ | acceptance: the one real approval | /d' "$T/$1/scripts/protected-approvals.txt"; git -C "$T/$1" add -A; git -C "$T/$1" commit -qm "chore(acceptance): $2 ($1)" -m "$(trl "$1")"; }
land_in() { ( cd "$T/$1" && "$land" ) >"$T/$1.out" 2>&1 && return 0 || return $?; }
declare -A pid
go() { ( cd "$T/$1" && exec "$land" >"$T/$1.out" 2>&1 ) & pid[$1]=$!; }
rc_of() { RC=0; wait "$1" || RC=$?; }
wt hh; edit hh "land-direct acceptance"; h=$(cd "$T/hh" && scripts/protected-approvals.sh --print-hash @protected origin/main HEAD 2>/dev/null)
[[ "$h" =~ ^[0-9a-f]{64}$ ]] || { echo "acceptance: no hash for the change" >&2; exit 1; }
rshow() { git -C "$T/remote.git" show "main:$1"; }   # a file on the remote's main (never `| grep -q`: the pipefail lint refuses it)
has() { local c; c=$(rshow "$1"); [[ "$c" == *"$2"* ]]; }
nothas() { ! has "$@"; }
count_of() { local c; c=$(rshow "$1"); c=${c//"$2"/@}; c=${c//[^@]/}; echo "${#c}"; }
exists() { git -C "$T/remote.git" cat-file -e "main:$1"; }
linear() { local m; m=$(git -C "$T/remote.git" rev-list --merges main); [ -z "$m" ]; }
rc=0; land_in hh || rc=$?; v "1. the change without an approval: exit $rc"
check "the change with no approval on main was refused (12)" test "$rc" = 12
check "and nothing of it reached main" nothas CODEOWNERS "land-direct acceptance"
wt ap; printf 'CODEOWNERS | %s | acceptance: the one real approval | %s\n' "$h" "$(date -u +%F)" >> "$T/ap/scripts/protected-approvals.txt"; git -C "$T/ap" add -A; git -C "$T/ap" commit -qm "chore(approvals): acceptance approval" -m "$(trl ap)"
rc=0; land_in ap || rc=$?; v "2. the approval record alone: exit $rc"
check "the approval record landed alone (exit 0)" test "$rc" = 0
check "the approval record is on main" has scripts/protected-approvals.txt "acceptance: the one real approval"
git -C "$T/clone" fetch -q origin
wt a1; edit a1 "land-direct acceptance" consume; wt a2; edit a2 "land-direct acceptance" consume; echo 2 > "$T/a2/acceptance-x2.txt"; git -C "$T/a2" add -A; git -C "$T/a2" commit -qm "chore(acceptance): x2" -m "$(trl x2)"
wt un; printf '# a different protected edit\n' >> "$T/un/CODEOWNERS"; git -C "$T/un" add -A; git -C "$T/un" commit -qm "chore(acceptance): unapproved" -m "$(trl un)"
t0=$(date +%s); go a1; go a2; go un; rc_of "${pid[a1]}"; ra1=$RC; rc_of "${pid[a2]}"; ra2=$RC; rc_of "${pid[un]}"; run=$RC
v "3. two landers of the approved change exit $ra1 and $ra2, the other protected edit exits $run (wall $(( $(date +%s) - t0 ))s)"
check "both landers of the approved change end with exit 0" test "$ra1" = 0 -a "$ra2" = 0
check "the approved edit is on main exactly once" test "$(count_of CODEOWNERS 'land-direct acceptance')" = 1
check "the record is consumed" nothas scripts/protected-approvals.txt "the one real approval"
check "a2's extra file landed" exists acceptance-x2.txt
check "the other protected edit was refused (12)" test "$run" = 12
check "and nothing of it reached main" nothas CODEOWNERS "a different protected edit"
check "the remote history is linear" linear
[ "$fails" = 0 ] && { echo "ACCEPTANCE PASSED"; exit 0; } || { echo "ACCEPTANCE FAILED: $fails check(s)" >&2; for f in hh ap a1 a2 un; do echo "--- $f"; tail -6 "$T/$f.out" 2>/dev/null; done >&2; exit 1; }
