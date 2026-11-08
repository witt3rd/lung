#!/usr/bin/env bash
export LC_ALL=C
# Self-test of scripts/lib-reap.sh and the abort traps built on it (test_native.sh / test_wasm.sh bgj): a script that is aborted (SIGTERM, set -e exit)
# while its background jobs run leaves none of them (nor their children) alive. The aborted script is signalled by the pid started here; nothing is killed by pattern.
# Every wait here is on the condition it needs, with a generous upper bound (WAIT_MAX), never a fixed duration: a loaded host must not make this test flaky.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
fail() { echo "test_reap: $*" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# wait_until CMD...: polls CMD until it holds. 0 it held (it ran within the bound), 1 it never held within WAIT_MAX seconds. The interval between polls is an idle delay, not
# synchronisation: the decision is always the CMD, and the bound only bounds a genuine failure.
WAIT_MAX=${WAIT_MAX:-120}
wait_until() {  # wait_until CMD...
  local end=$((SECONDS + WAIT_MAX))
  while :; do
    if "$@"; then return 0; fi
    [ "$SECONDS" -lt "$end" ] || return 1
    command sleep 0.05
  done
}
alive_any() { local p; for p in "$@"; do kill -0 "$p" 2>/dev/null && return 0; done; return 1; }
# swapdown PID...: 0 when none of these pids is alive any more (the wait is on the pids themselves, which is exactly what the check decides).
swapdown() { local p; for p in "$@"; do case $p in ''|*[!0-9]*) return 0;; esac; done; ! alive_any "$@"; }
# pid_of FILE WHAT: the pid a started process records in FILE, as its FIRST line. Only the *arrival* of the file is waited for (it is written and renamed into place atomically, so a
# half-written file is never read): an empty or broken file is a FAIL, never a silent 0 that would make a wait pass by itself.
pid_of() {  # pid_of FILE WHAT  -> echoes the pid; fails (exit 1) if it is missing or not a pid
  wait_until test -s "$1" || fail "$2: no pid recorded in ${1##*/}"
  local pid; pid=$(head -n 1 "$1")
  case $pid in ''|*[!0-9]*) fail "$2: no pid recorded in ${1##*/} (got '$pid')";; esac
  echo "$pid"
}
# the same construction as test_native.sh / test_wasm.sh: bgj with job control, reapj on EXIT, exit 143 on a signal.
# The job reports its grandchild pid and its own pid, and the job's shell confirms the grandchild is alive before reporting: a recorded pid is a live pid, not a hoped-for one.
# `ready` is written to a temporary file and renamed into place once the job has been recorded, so the reader either sees nothing or the whole signal. `fail` (the seterr case)
# exits right after `ready`: the handshake, not a sleep, is what says the job is up.
cat > "$tmp/victim.sh" <<'V'
set -euo pipefail
cd "$1"; . scripts/lib-reap.sh
sleep() { printf x >&2; command sleep "$@"; }   # tripwire: a bare `sleep` here would be a wait on a duration (stderr would show it); only `command sleep` is allowed
jpids=(); bgj() { set -m; "$@" & jpids+=($!); set +m; }; reapj() { reap_pids "${jpids[@]}"; }
cp_of() { local i=0; while :; do [ -s "$1" ] && break; i=$((i+1)); [ "$i" -lt 2400 ] || exit 90; command sleep 0.05; done; head -n 1 "$1"; }
trap 'reapj' EXIT; trap 'exit 143' INT TERM HUP
bgj bash -c 'command sleep 300 & g=$!; echo $g > "$0.grand"; echo $$ > "$0.child"; kill -0 "$g" || exit 1; wait' "$2/job"
cp_of "$2/job.grand" >/dev/null; cp_of "$2/job.child" >/dev/null   # both pids are recorded and the grandchild is alive
printf 'ready\n' > "$2/ready.tmp"; mv "$2/ready.tmp" "$2/ready"
[ "${3:-}" != fail ] || exit 1
bgj command sleep 300; wait
V
root=$(pwd)
for how in term seterr; do
  rm -f "$tmp"/job.* "$tmp/ready" "$tmp/ready.tmp"
  if [ $how = term ]; then
    bash "$tmp/victim.sh" "$root" "$tmp" & v=$!
    wait_until test -e "$tmp/ready" || fail "$how: the victim never started"   # the victim's own signal, not a wait for a duration
    kill -TERM "$v"; wait "$v" || true
  else bash "$tmp/victim.sh" "$root" "$tmp" fail || true; fi
  for f in child grand; do g=$(pid_of "$tmp/job.$f" "$how")
    wait_until swapdown "$g" || fail "$how: the background $f survived the abort (orphan)"; ran_case; done
done
# the check can fail: with the reaper trap removed the grandchild survives (then it is stopped here by its recorded pid)
sed 's/^trap .reapj. EXIT; //' "$tmp/victim.sh" > "$tmp/noreap.sh"; rm -f "$tmp"/job.* "$tmp/ready" "$tmp/ready.tmp"
bash "$tmp/noreap.sh" "$root" "$tmp" fail || true
g=$(pid_of "$tmp/job.grand" self-test); if kill -0 "$g" 2>/dev/null; then kill "$g"; ran_case; else fail "self-test: without the reaper the job did not survive (the check cannot fail)"; fi
ran_done test_reap
