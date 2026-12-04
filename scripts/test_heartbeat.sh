#!/usr/bin/env bash
# Offline test (mock model, no spend) of liveness by heartbeat (decision 0010, slice 0a): "not seen" is never "idle".
# A member is alive only with a fresh beat AND its journal lock held. We kill a worker (a simulated crash, a real SIGKILL of a pid this test
# started, a SIGSTOP that leaves the lock held but silences the beat) and require `ls` to report it dead inside the bound and NEVER idle,
# to exit non-zero while it is not retired, and to report a member with no (or an unreadable) beat as unknown (dead), not idle.
# The gate can fail: the same assertion is run against two blind observers and must reject both.
# BIN overrides the binary (to run this test against an older build and watch it fail).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
A=${BIN:-.lake/build/bin/lung-agent}
T=$(mktemp -d); trap 'kill $srv ${ag:-} 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_LOG="$T/mock.log" mock_serve '{"delay_ms":4000,"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1)"}}]},"done"]}' 2>/dev/null
export LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state"
export LUNG_BEAT_MS=200 LUNG_DEAD_MS=1500                             # the bounds, scaled down for the test (defaults: 10 s / 30 s)
fail() { echo "tier1: heartbeat: $1" >&2; cat "$T/out" "$T/ls" 2>/dev/null >&2; exit 1; }
# No verdict here depends on the wall clock: "fresh" is judged with a dead bound far beyond any load (LUNG_DEAD_MS=$BIG on the observer), and "too old" by
# ageing the frozen beat of a killed/stopped process an hour into the past. The processes, the lock and SIGKILL/SIGSTOP stay real; only the beat's age is set.
BIG=3600000
age() { local f="$T/j$1.beat"; awk -v d=$BIG '{$2=$2-d; print}' "$f" > "$f.x" && mv "$f.x" "$f"; }
beatf() { awk -v n="$2" '{print $n}' "$T/j$1.beat"; }       # field 2 = beat time (ms), 4 = progress time
# run $LS_CMD (default: the real ls): the dead member must be noticed: non-zero exit, a dead/unknown row, never alive/idle/ok
noticed() { set +e; "$@" ls > "$T/ls" 2>&1; local rc=$?; set -e
  [ $rc -ne 0 ] && grep -qE $'\t(dead|unknown)\t' "$T/ls" && ! grep -qE $'\t(alive|stalled)\t|\t(idle|ok)\t' "$T/ls"; }
newhome() { export LUNG_HOME="$T/home$1" LUNG_JOURNAL="$T/j$1"; }

# 0. the gate can fail: an observer that reads silence as idle, and one that exits 0 whatever it sees, are both rejected
printf '#!/bin/sh\necho "x-1\trunning\talive\t0s\t0s\tidle\tj"\n' > "$T/blind1"; printf '#!/bin/sh\necho "x-1\tstopped\tdead\t99s\t99s\tALARM\tj"\nexit 0\n' > "$T/blind2"; chmod +x "$T/blind1" "$T/blind2"
! noticed "$T/blind1" && ran_case || fail "the assertion accepted an observer that calls a dead member idle (it cannot fail)"
! noticed "$T/blind2" && ran_case || fail "the assertion accepted an observer that exits 0 for a dead member (it cannot fail)"

# A. a long model call does not silence the beat (sidecar); a real SIGKILL is noticed inside the bound, never idle
newhome A
$A "Compute." > "$T/out" 2>&1 & ag=$!
for _ in $(seq 1 50); do LUNG_DEAD_MS=$BIG $A ls > "$T/ls" 2>&1 && grep -qE $'\talive\t' "$T/ls" && break; sleep 0.1; done
grep -qE $'\talive\t' "$T/ls" && ran_case || fail "A: a running agent never showed as alive"
b0=$(beatf A 2); sleep 3          # the model call (4 s) is in flight: the loop is blocked, the beat must not be
b1=$(beatf A 2); [ "$b1" -gt "$b0" ] && ran_case || fail "A: a long model call silenced the beat (the beat time did not advance)"
LUNG_DEAD_MS=$BIG $A ls > "$T/ls" 2>&1 && ran_case || fail "A: a healthy agent inside a long model call must exit 0"
grep -qE $'\talive\t' "$T/ls" && ran_case || fail "A: a long model call silenced the beat"
kill -9 $ag; wait $ag 2>/dev/null || true; ag=
LUNG_DEAD_MS=$BIG noticed $A && ran_case || fail "A: a killed agent was not reported dead (even with a fresh beat: the lock is gone)"
echo "heartbeat: SIGKILL noticed as dead with a fresh beat (lock released), never idle"

# B. a simulated crash (--test-crash-after) and a member with no beat file and one with an unreadable beat
newhome B
timeout 60 $A --test-crash-after 2 "Compute." > "$T/out" 2>&1 && fail "B: the simulated crash did not happen"
noticed $A && ran_case || fail "B: a crashed agent was not reported dead (non-zero exit, no idle)"
rm -f "$T/jB.beat"; noticed $A && ran_case || fail "B: a member with no beat file must be unknown (dead), not idle"
grep -qE $'\tunknown\t' "$T/ls" && ran_case || fail "B: a member with no beat must be reported unknown"
echo "garbage" > "$T/jB.beat"; noticed $A && ran_case || fail "B: an unreadable beat must be unknown (dead), not idle"
id=$($A ls | awk '{print $1}' || true); $A retire "$id" > /dev/null; $A ls > "$T/ls" && ran_case || fail "B: a retired member must not alarm"
grep -q "retired" "$T/ls" && ran_case || fail "B: the retired member is not shown as retired"
! $A retire nope 2>/dev/null && ran_case || fail "B: retiring an unknown id must be refused"

# C. a wedged process (SIGSTOP: lock held, beat silent) is dead by the stale beat, not alive because the lock is held
newhome C
$A "Compute." > "$T/out" 2>&1 & ag=$!
for _ in $(seq 1 50); do LUNG_DEAD_MS=$BIG $A ls 2>&1 | grep -E $'\talive\t' >/dev/null && break; sleep 0.1; done
kill -STOP $ag       # stopped: the beat file is frozen, the lock stays held
LUNG_DEAD_MS=$BIG $A ls > "$T/ls" 2>&1 || { kill -CONT $ag; fail "C: a fresh beat with the lock held must be alive"; }
grep -qE $'\talive\t' "$T/ls" || { kill -CONT $ag; fail "C: a fresh beat with the lock held must be alive"; }
age C; noticed $A || { kill -CONT $ag; fail "C: a wedged agent (stale beat) was not reported dead"; }
grep -qE $'\trunning\t' "$T/ls" || { kill -CONT $ag; fail "C: expected the lock to still be held (that is the point of the case)"; }
kill -CONT $ag; kill -9 $ag; wait $ag 2>/dev/null || true; ag=
echo "heartbeat: a wedged agent (lock held, no beat) dead by its stale beat though the lock is held"

# D. stalled: a fresh beat with open work and an AgentProgress `.stuck` verdict (confidently low probability);
# unavailable or unsettled judge fails closed to `.wait` (alive, exit 0).
newhome D
$A "Compute." > "$T/out" 2>&1 & ag=$!
for _ in $(seq 1 50); do LUNG_DEAD_MS=$BIG $A ls > "$T/ls" 2>&1 && grep -qE $'\talive\t' "$T/ls" && break; sleep 0.1; done
grep -qE $'\talive\t' "$T/ls" && ran_case || fail "D: without a judge, a running agent must fail closed to alive"
dpf=$(mktemp "$T/dpf.XXXXXX")
python3 scripts/mock-decisions.py 0 '{"answers":[{"attempt_progress":0.05}],"replies":[{}]}' > "$dpf" & dsrv=$!
for _ in $(seq 200); do grep -q '^PORT ' "$dpf" && break; sleep 0.05; done
dport=$(sed -n 's/^PORT //p' "$dpf"); rm -f "$dpf"
[ -n "$dport" ] || fail "D: decisions mock printed no port"
set +e; LUNG_DEAD_MS=$BIG LUNG_JUDGE_URL="http://127.0.0.1:$dport/decisions" OPENROUTER_API_KEY=k $A ls > "$T/ls" 2>&1; rc=$?; set -e
kill $dsrv 2>/dev/null || true; wait $dsrv 2>/dev/null || true
[ $rc -ne 0 ] && grep -qE $'\tstalled\t' "$T/ls" && ran_case || fail "D: an agent judged stuck must be reported stalled (non-zero exit)"
kill -9 $ag; wait $ag 2>/dev/null || true; ag=

# E. a clean finish is retired (exit 0): the final beat says ended, and only the process itself can write it
newhome E
LUNG_BEAT_MS=100 timeout 60 $A "Compute." > "$T/out" 2>&1 && ran_case || fail "E: the run failed"
$A ls > "$T/ls" 2>&1 && ran_case || fail "E: a member that ended cleanly must not alarm"
grep -q "retired" "$T/ls" && ran_case || fail "E: the clean end is not shown as retired"
# F. a run that fails (an uncaught error after the sidecar started) must still exit (the sidecar must not keep it alive) and is dead, not retired
newhome F
LUNG_ROLE=steward LUNG_DEPTH=2 timeout 20 $A "hi" > "$T/out" 2>&1 && fail "F: the depth guard did not refuse"
grep -q "cannot be a steward" "$T/out" && ran_case || fail "F: the failed run did not exit by its own error (a hang, or another failure)"
noticed $A && ran_case || fail "F: a run that failed without a clean end must be reported dead (non-zero), not retired"
ran_done test_heartbeat
echo "heartbeat: dead and unknown are never idle and always non-zero; a clean end is retired; the assertion rejects two blind observers: ok"
