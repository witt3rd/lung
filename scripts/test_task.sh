#!/usr/bin/env bash
# Tier 1: scripts/task's crew seams (offline, mock model, scratch repo). A mock crew (one python tool call that edits a file) runs through the real
# jail with no launcher (LUNG_TASK_LAUNCH= empty), a configured binary (LUNG_TASK_BIN) and a scratch clone as the target repo (LUNG_TASK_REPO), and
# the harness commits on agent/<id>. Two asks in one repo use task ids <request>-t<n>: both t1s get their own branch and worktree (hole d).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
fail() { echo "tier1: task: $*" >&2; [ -f "${T:-/nonexistent}/out" ] && cat "$T/out" >&2; exit 1; }
T=$(mktemp -d); srv=""; trap '[ -z "$srv" ] || kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
git init -q -b main "$T/repo"; git -C "$T/repo" config user.email t@t; git -C "$T/repo" config user.name t
printf 'hello\n' > "$T/repo/notes.txt"; printf '# scratch\n' > "$T/repo/AGENTS.md"; git -C "$T/repo" add -A; git -C "$T/repo" commit -qm init
cp .lake/build/bin/lung-agent "$T/lung-agent-pinned"
cp .lake/build/bin/lung-protected "$T/lung-protected"   # scripts/task reads the jail set through lung-protected, found next to the agent binary it is given
R='{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"open(\"notes.txt\",\"a\").write(\"edited by the crew\\n\")"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
crew() { # crew <task-id>: a fresh mock server per run (its script is one global order), then scripts/task on the scratch repo
  rm -f "$T/port"
  MOCK_LOG="$T/mock.log" python3 scripts/mock_llm.py 0 "$R" > "$T/port" & srv=$!
  for _ in $(seq 50); do grep -q '^PORT ' "$T/port" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$T/port"); [ -n "$port" ] && ran_case || fail "mock server not ready"
  LUNG_TASK_REPO="$T/repo" LUNG_TASK_LAUNCH= LUNG_TASK_BIN="$T/lung-agent-pinned" LUNG_TASK_JOURNALS="$T" LUNG_TASK_VERIFY= LUNG_PROVIDER=mock \
    LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    timeout 120 scripts/task "$1" "Append a line to notes.txt." > "$T/out" 2>&1 && ran_case || fail "scripts/task $1 failed"
  kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; srv=""
}
crew 7-t1
grep -q 'for review (worktree .*NOT verified: no verifier configured)' "$T/out" && ran_case || fail "with no verifier configured scripts/task must say the result is NOT verified"
git -C "$T/repo" rev-parse --verify -q agent/7-t1 >/dev/null && ran_case || fail "no branch agent/7-t1"
[ "$(git -C "$T/repo" show agent/7-t1:notes.txt | tail -1)" = "edited by the crew" ] && ran_case || fail "the crew's edit is not committed on agent/7-t1"
git -C "$T/repo" log -1 --format=%B agent/7-t1 | grep '^Task-ID: 7-t1$' >/dev/null && ran_case || fail "the commit does not carry the task id"
[ "$(git -C "$T/repo" rev-parse main)" = "$(git -C "$T/repo" rev-list --max-parents=0 main)" ] && ran_case || fail "main moved"
crew 8-t1   # another ask, same task number: its own branch and worktree
git -C "$T/repo" rev-parse --verify -q agent/8-t1 >/dev/null && ran_case || fail "no branch agent/8-t1"
[ "$(git -C "$T/repo" worktree list | grep -c 'agent-')" = 2 ] && ran_case || fail "the two t1s did not get two worktrees"
# a task id is one safe path component: an id naming a path outside the worktree layout is refused before anything is made (no branch, no worktree)
for bad in "../x" "a/b" ".." "-x" "a..b" ""; do
  rc=0; LUNG_TASK_REPO="$T/repo" LUNG_TASK_LAUNCH= LUNG_TASK_BIN=/bin/false timeout 20 scripts/task "$bad" "p" > "$T/out" 2>&1 || rc=$?
  [ "$rc" != 0 ] && ran_case || fail "scripts/task accepted the unsafe id '$bad'"
done
[ ! -e "$T/repo.wt/x" ] && [ "$(git -C "$T/repo" worktree list | grep -c 'agent-')" = 2 ] && ran_case || fail "an unsafe task id made a worktree"
# the launcher is a prefix: here a recorder that then runs the command, so the agent still runs
printf '#!/bin/sh\necho "$@" > %s/launch.args\nexec "$@"\n' "$T" > "$T/launch"; chmod +x "$T/launch"
rm -f "$T/port"
MOCK_LOG="$T/mock.log" python3 scripts/mock_llm.py 0 "$R" > "$T/port" & srv=$!
for _ in $(seq 50); do grep -q '^PORT ' "$T/port" 2>/dev/null && break; sleep 0.1; done
port=$(sed -n 's/^PORT //p' "$T/port")
LUNG_TASK_REPO="$T/repo" LUNG_TASK_LAUNCH="$T/launch" LUNG_TASK_BIN="$T/lung-agent-pinned" LUNG_TASK_JOURNALS="$T" LUNG_TASK_VERIFY= LUNG_PROVIDER=mock \
  LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  timeout 120 scripts/task 9-t1 "Append a line to notes.txt." > "$T/out" 2>&1 && ran_case || fail "scripts/task with a launcher failed"
kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; srv=""
grep -q "lung-agent-pinned" "$T/launch.args" && ran_case || fail "the launcher did not wrap the agent command: $(cat "$T/launch.args" 2>&1)"
# another repository's own FAST checks: the LAND_GATES_CMD its lander names (scripts/land.conf as of the base) is the verifier, in the jail and again by the harness; a repository naming none has its Tier 1 at landing
mkdir -p "$T/repo2/scripts"; git init -q -b main "$T/repo2"; git -C "$T/repo2" config user.email t@t; git -C "$T/repo2" config user.name t
printf 'hello\n' > "$T/repo2/notes.txt"; printf '# scratch\n' > "$T/repo2/AGENTS.md"; printf 'LAND_BASE=main\nLAND_GATES_CMD=grep -q "edited by the crew" notes.txt\n' > "$T/repo2/scripts/land.conf"; git -C "$T/repo2" add -A; git -C "$T/repo2" commit -qm init
fast() { # fast <task-id> <repo>: scripts/task on that repo with the verifier left to the repository (LUNG_TASK_VERIFY unset); prints the exit
  rm -f "$T/port"
  MOCK_LOG="$T/mock.log" python3 scripts/mock_llm.py 0 "$R" > "$T/port" & srv=$!
  for _ in $(seq 50); do grep -q '^PORT ' "$T/port" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$T/port"); [ -n "$port" ] && ran_case || fail "mock server not ready"
  local rc=0; LUNG_TASK_REPO="$2" LUNG_TASK_LAUNCH= LUNG_TASK_BIN="$T/lung-agent-pinned" LUNG_TASK_JOURNALS="$T" LUNG_PROVIDER=mock LUNG_VERIFY_ROUNDS=1 \
    LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    timeout 120 scripts/task "$1" "Append a line to notes.txt." > "$T/out" 2>&1 || rc=$?
  kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; srv=""; echo "$rc"
}
[ "$(fast 10-t1 "$T/repo2")" = 0 ] && grep -q "verified: the repository's own fast checks passed (grep -q" "$T/out" && ran_case || fail "the repository's own fast checks did not verify a good change"
git -C "$T/repo2" show agent/10-t1:notes.txt | grep -q "edited by the crew" && ran_case || fail "the change of the fast-checked task is not committed"
printf 'LAND_BASE=main\nLAND_GATES_CMD=grep -q "a line the crew never writes" notes.txt\n' > "$T/repo2/scripts/land.conf"; git -C "$T/repo2" commit -qam "stricter fast checks"
[ "$(fast 11-t1 "$T/repo2")" = 1 ] && grep -q "NOT verified: the repository's own fast checks FAILED" "$T/out" && ran_case || fail "a change failing the repository's own fast checks was verified (or the exit is not 1)"
# The typed-outcome gate (LUNG_TASK_OUTCOME=1, which lung-work sets): the harness commits ONLY a run whose typed outcome is done or done_with_assumptions, read
# from the journal by `lung-agent outcome`; a blocked run is committed NOTHING and its work stays in the worktree (issue #143: a leftover scratch file is never the
# item's change). Off, the commit is held behind the finish check alone, as every case above shows. A stubbed mise keeps this offline.
gate() { # gate <task-id> <finish-json>: scripts/task on the scratch repo under the contract; prints the exit, leaves $T/out
  local R rc=0
  R=$(jq -nc --arg c 'open("notes.txt","a").write("edited by the crew\n")' --argjson f "$2" \
      '{replies:[{tool_calls:[{name:"python",arguments:{code:$c}}]},{tool_calls:[{name:"finish",arguments:$f}]}]}')
  rm -f "$T/port"
  python3 scripts/mock_llm.py 0 "$R" > "$T/port" & srv=$!
  for _ in $(seq 50); do grep -q '^PORT ' "$T/port" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$T/port"); [ -n "$port" ] && ran_case || fail "mock server not ready"
  LUNG_TASK_REPO="$T/repo" LUNG_TASK_LAUNCH= LUNG_TASK_BIN="$T/lung-agent-pinned" LUNG_TASK_JOURNALS="$T" LUNG_TASK_VERIFY= LUNG_PROVIDER=mock \
    LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    PATH="$T/bin:$PATH" MISE_PREFIX="$T/toolchain" timeout 120 scripts/task "$1" "Append a line to notes.txt." > "$T/out" 2>&1 || rc=$?
  kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; srv=""; echo "$rc"
}
mkdir -p "$T/bin" "$T/toolchain/bin"
printf '#!/bin/sh\n[ "$1" = exec ] || exit 0; shift; [ "$1" = -- ] && shift\nif [ "$1" = lean ] && [ "$2" = --print-prefix ]; then echo "$MISE_PREFIX"; exit 0; fi\nexec "$@"\n' > "$T/bin/mise"; chmod +x "$T/bin/mise"
[ "$(gate 20-t1 '{"outcome":"done"}')" = 0 ] && grep -q "for review" "$T/out" && git -C "$T/repo" show agent/20-t1:notes.txt | grep -q "edited by the crew" && ran_case \
  || fail "a done run under the contract was not committed"
[ -s "$T/task-20-t1.journal" ] && ran_case \
  || fail "scripts/task did not write \$LUNG_TASK_JOURNALS/task-<id>.journal, the exact name lung-work reads the typed outcome from"
base=$(git -C "$T/repo" rev-parse main)
[ "$(gate 21-t1 '{"outcome":"blocked","kind":"missingInput","reason":"no such theorem"}')" = 2 ] && grep -q "the run's typed outcome is blocked" "$T/out" && ran_case \
  || fail "a blocked run under the contract did not exit 2 with its typed kind named"
[ "$(git -C "$T/repo" rev-parse agent/21-t1)" = "$base" ] && [ -n "$(git -C "$T/repo.wt/agent-21-t1" status --porcelain)" ] && ran_case \
  || fail "a blocked run's work was committed (or its worktree was emptied): issue #143"
# The SESSION seam, as the live launch sets it (lung-work's launcher: LUNG_TASK_SESSION=1, and LUNG_SESSION=1 for the agent): the round's typed end is
# `round-end`, not `outcome` (scripts/task reads the one the caller declared), and `--continue` is a repair round of the SAME journal (test_session.sh B is the same property
# through lung-agent). sess <mock-script-json> <scripts/task args...>: a fresh mock per round, its request bodies in $T/bodies-N (N counts the rounds); prints the exit.
sess() { # sess <bodies-dir-name> <mock-script-json> <scripts/task args...>
  local d=$1 s=$2 rc=0; shift 2; mkdir -p "$T/$d"
  rm -f "$T/port"
  MOCK_BODIES="$T/$d" python3 scripts/mock_llm.py 0 "$s" > "$T/port" & srv=$!
  for _ in $(seq 50); do grep -q '^PORT ' "$T/port" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$T/port"); [ -n "$port" ] && ran_case || fail "mock server not ready"
  LUNG_TASK_REPO="$T/repo" LUNG_TASK_LAUNCH= LUNG_TASK_BIN="$T/lung-agent-pinned" LUNG_TASK_JOURNALS="$T" LUNG_TASK_VERIFY= LUNG_PROVIDER=mock \
    LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    LUNG_TASK_SESSION=1 LUNG_SESSION=1 \
    PATH="$T/bin:$PATH" MISE_PREFIX="$T/toolchain" timeout 120 scripts/task "$@" > "$T/out" 2>&1 || rc=$?
  kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; srv=""; echo "$rc"
}
sreplies() { # sreplies <finish-json> <text>: an edit, then a finish
  jq -nc --arg c "open(\"notes.txt\",\"a\").write(\"$2\\n\")" --argjson f "$1" \
    '{replies:[{tool_calls:[{name:"python",arguments:{code:$c}}]},{tool_calls:[{name:"finish",arguments:$f}]},"never"]}'
}
# B1: round 1 through scripts/task, round 2 through scripts/task --continue: the mock's second request begins with the first request's messages, byte for byte
printf 'the review asked for two, whole\nsecond line\n' > "$T/msg"
[ "$(sess bodies-1 "$(sreplies '{"outcome":"done"}' round-one)" 30-t1 "Append a line to notes.txt.")" = 0 ] && ran_case || fail "B1: round 1 of a session through scripts/task did not exit 0"
[ "$(sess bodies-2 "$(sreplies '{"outcome":"done"}' round-two)" --continue 30-t1 "$T/msg")" = 0 ] && ran_case || fail "B1: scripts/task --continue did not exit 0"
python3 - "$T/bodies-1/1.json" "$T/bodies-2/1.json" <<'PY' && ran_case || fail "B1: the continuation through scripts/task did not extend the first round's request (earlier messages not a byte-identical prefix, or the message file's text not whole)"
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
ma, mb = a["messages"], b["messages"]
assert len(ma) >= 2, "too short"
assert mb[:len(ma)] == ma, "not a prefix"
assert any(m.get("role") == "user" and "the review asked for two, whole\nsecond line" in (m.get("content") or "") for m in mb[len(ma):]), "message missing"
PY
[ "$(grep -c '"kind":"roundEnd"' "$T/task-30-t1.journal")" = 2 ] && ran_case || fail "B1: the one journal does not hold the two rounds' round ends"
[ "$(git -C "$T/repo" show agent/30-t1:notes.txt | tail -1)" = "round-two" ] && ran_case || fail "B1: round 2's change is not committed on agent/30-t1"
# B2: under the session seam a blocked ROUND END exits 2 and commits nothing; a done one commits
base=$(git -C "$T/repo" rev-parse main)
[ "$(sess bodies-3 "$(sreplies '{"outcome":"blocked","kind":"missingInput","reason":"no such theorem"}' blocked-work)" 31-t1 "Append a line to notes.txt.")" = 2 ] && grep -q "the run's typed outcome is blocked" "$T/out" && ran_case \
  || fail "B2: a blocked round end under the session seam did not exit 2 with its kind named"
[ "$(git -C "$T/repo" rev-parse agent/31-t1)" = "$base" ] && [ -n "$(git -C "$T/repo.wt/agent-31-t1" status --porcelain)" ] && ran_case \
  || fail "B2: a blocked round end's work was committed (or its worktree emptied)"
[ "$(sess bodies-4 "$(sreplies '{"outcome":"done"}' done-work)" 32-t1 "Append a line to notes.txt.")" = 0 ] && git -C "$T/repo" show agent/32-t1:notes.txt | grep -q done-work && ran_case \
  || fail "B2: a done round end under the session seam was not committed"
ran_done test_task
echo "tier1: task seams: ok"
