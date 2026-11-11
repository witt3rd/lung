#!/usr/bin/env bash
# Tier 1: pool/claim END TO END, OFFLINE. The live dispatcher every pool host runs, against the interim GIT queue (pool/lung-q-git on a local bare remote),
# a tiny local project repository named by the host profile (`repos.<project>`: "an existing clone to use for that project instead of the cache"), the MOCK
# worker (LUNG_WORKER=mock) and a simulated landing (LUNG_LAND=mock). No network, no paid call, no docker, no Postgres, no doppler.
#   pool/enqueue      puts each item in the queue with its brief (the item's `mock` field: ok, blocked, fail, stall)
#   pool/claim --run  ONE item per call, as the host's loop does
# The assertions read the queue's TYPED outcome events (`lung-q outcomes`: one JSON line per finished item), NEVER a log line:
#   ok      -> landed, kind verified, the item's sha present (a commit of the project whose message carries the item id)
#   blocked -> blocked, the kind the mock typed (missingInput)
#   fail    -> a typed blocked        stall -> blocked(providerStall), the call deadline passed
#   noOutcome -> when the run's typed record is not where claim looks for it
# and THE JOURNAL PATH, the bug this pins: the host profile's `journal` key (claim's own seam, `%i` for the item id) must name the file scripts/task writes
# under the journals dir claim hands it. Pointed at it, a done run's typed record is found and the item lands; pointed one character away, the SAME kind of
# done run is blocked(noOutcome) — what a wrong journal name does to EVERY item. Unset, the key is scripts/task's own name, so this pair is what keeps the
# two halves of one name together.
# The behaviour pinned here is claim's own and unchanged: the typed-outcome table, the exit-code map, the simulated landing, the destroy.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
ROOT=$PWD; BIN=$ROOT/.lake/build/bin/lung-agent
[ -x "$BIN" ] || { echo "tier1: pool_claim: $BIN is not built (Tier 1 builds it first)" >&2; exit 1; }
T=$(mktemp -d); srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; srv=; }
trap 'stopmock; rm -rf "$T"' EXIT; trap 'exit 143' INT TERM HUP
fail() { echo "tier1: pool_claim: $*" >&2; [ ! -f "$T/out" ] || cut -c1-300 "$T/out" | tail -n 15 >&2; exit 1; }
PROJ=demo

# ---- the queue: a local bare remote, the port over git (no key, no network; pool/conformance.sh drives it the same way)
git init -q --bare "$T/remote.git"; export LUNG_QUEUE_REMOTE=$T/remote.git LUNG_QUEUE_BRANCH=queue LUNG_HOME=$T/home LUNG_HOST=pooltest
doppler() { exit 1; }   # the real worker's launcher is never reached (LUNG_WORKER=mock); this keeps doppler out of the test: no key is read here.
mkdir -p "$T/home"
LUNG_HOST=pooltest pool/lung-q-git open pool >/dev/null 2>&1 && ran_case || fail "the git queue did not open on $T/remote.git"
# ---- the host of the pool. claim never registers a host, and the INTERIM GIT store registers one with an EMPTY label set the first time it is asked for an
# item (pool/lung-q-git's claim): every item's default label is `lean` (pool/enqueue), so after that first ask nothing is placeable on that host again. The
# test registers the host ONCE, here, with the labels this host holds (the registration the live fleet's host carries), and nobody else does.
LUNG_HOST=pooltest LUNG_EVENT_ID=pooltest-register pool/git/queue-git append register - '{"labels":["lean","docker","gpu","heavy"]}' >/dev/null 2>&1 && ran_case || fail "the git queue did not register the host"

# ---- the project: a tiny local repository with scripts/task's FAST-CHECK shape (its lander names LAND_GATES_CMD), so a done run is verified by one grep and nothing builds.
git init -q -b main "$T/$PROJ"; printf 'hello\n' > "$T/$PROJ/notes.txt"; printf '# scratch\n' > "$T/$PROJ/AGENTS.md"
mkdir -p "$T/$PROJ/scripts"; printf 'LAND_BASE=main\nLAND_GATES_CMD=grep -rq "made by pooltest" docs\n' > "$T/$PROJ/scripts/land.conf"
git -C "$T/$PROJ" add -A; git -C "$T/$PROJ" commit -qm init
# the project as claim sees every project: a clone of its own REMOTE, whose freshly fetched origin/main its worktree is made from (a local bare path: no key, no network)
git init -q --bare "$T/$PROJ.git" && git -C "$T/$PROJ" remote add origin "$T/$PROJ.git" && git -C "$T/$PROJ" push -q origin main
git -C "$T/$PROJ.git" symbolic-ref HEAD refs/heads/main   # the remote's default branch, so a fetch of it is a fetch of main
# mise: a stub that runs what it is given (a real `mise exec --` costs seconds per call, and this test starts claim five times)
mkdir -p "$T/bin"; printf '#!/bin/sh\n[ "$1" = exec ] || exit 0; shift; [ "$1" = -- ] && shift\nexec "$@"\n' > "$T/bin/mise"; chmod +x "$T/bin/mise"
# the host's MESH: the agent boots as an instance of the pool's profile, from this file (one pool profile, spawnable); the run's state lives in its own scratch
printf '%s\n' '{"principal":"dt","profiles":[{"id":"principal","instancing":"named"},{"id":"coder","instancing":"spawnable","settings":{"tools":["code"]}}],"instances":[{"id":"dt","profile":"principal","lifetime":"durable"}],"pools":[{"id":"pool","profile":"coder"}]}' > "$T/mesh.json"
# ---- the host profile: the project's clone (`repos.<project>`), where scripts/task lives (`repos.lung`), the agent binary, and the journal key under test
prof() {  # the profile claim reads (LUNG_HOST_PROFILE)
  jq -nc --arg repo "$T/$PROJ" --arg root "$ROOT" --arg bin "$BIN" --arg p "$PROJ" \
    '{id:"pooltest",labels:["lean","docker","gpu","heavy"],repos:{lung:$root,($p):$repo},lung_bin:$bin,diskFloorGB:0,memFloorGB:0,repair_rounds:1,mock:{}}' > "$T/host.json"
}
prof
# ---- the item: pool/enqueue with a brief; the mock field chooses the scripted agent
item() {  # item ID MOCK: one brief in the queue (project, the done-when, the mock field)
  printf 'project: %s\nintent: append a line to notes.txt\ndone-when: notes.txt says so\nfiles: discover\nmock: %s\nretries: 1\n' "$PROJ" "$2" > "$T/brief-$1"
  LUNG_Q=$ROOT/pool/lung-q-git FM_TASKS=/bin/true pool/enqueue add "$1" --brief "$T/brief-$1" --no-backlog > "$T/enq" 2>&1 && ran_case \
    || { cat "$T/enq" >&2; fail "pool/enqueue refused $1"; }
}
# ---- one tick with the mock worker (the item's own script: one python call, then the typed finish). The journal the run wrote goes to the directory claim
# hangs it in; that is the file the two halves of the seam must agree on, and claim's kept evidence is the one copy that outlives the run.
tick() {  # tick ID: run ONE `pool/claim --run` on it; $T/out keeps everything it said
  : > "$T/arrive"
  local rc=0 pid
  # setsid: the tick is a process group of its own, so the test stops THAT group (never a pattern, never a pid it did not start); LUNG_HOME is its own
  setsid env PATH="$T/bin:$PATH" LUNG_HOST_PROFILE=$T/host.json LUNG_WORKER=mock LUNG_LAND=mock LUNG_KEEP_RUN=$T/kept LUNG_CALLS_PER_HOUR=20 TMPDIR=$T \
    LUNG_HOME=$T/lh LUNG_Q=$ROOT/pool/lung-q-git MOCK_ARRIVE=$T/arrive LUNG_MESH=$T/mesh.json timeout 150 pool/claim --run > "$T/out" 2>&1 &
  pid=$!
  for _ in $(seq 400); do kill -0 "$pid" 2>/dev/null || break; sleep 0.1; done
  wait "$pid" || rc=$?
  kill -TERM -- "-$pid" 2>/dev/null || true
  stopmock
  [ "$rc" = 0 ] || fail "pool/claim --run exited $rc on ${1} (the item ticked)"
  mkdir -p "$T/journals"; cp -a "$T/kept/"$1"/journals/." "$T/journals/" 2>/dev/null || true; cp -a "$T"/lung-run.*/journals/. "$T/journals/" 2>/dev/null || true
}
# ---- what the queue says the item ended as: its TYPED outcome event, one JSON line (never the log)
outcome() { LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -c --arg i "$1" 'select(.id==$i)'; }
field() { outcome "$1" | jq -r ".body.$2 // empty"; }
sha_is() {  # sha_is ID: the reported sha is a commit of the project whose message carries the item id
  local s; s=$(field "$1" sha); [ -n "$s" ] && git -C "$T/$PROJ" cat-file -e "$s^{commit}" 2>/dev/null && git -C "$T/$PROJ" log -1 --format=%B "$s" | grep -qx "Task-ID: $1"
}

# A: ok -> the mock's edit, scripts/task's fast check, the harness commit, the SIMULATED landing: landed, verified, with its sha
item ok1 ok; tick ok1
[ "$(field ok1 outcome)" = landed ] && [ "$(field ok1 kind)" = verified ] && sha_is ok1 && ran_case || fail "an ok item is not landed/verified with its sha: $(outcome ok1)"
[ -z "$(ls -A "$T/$PROJ.wt" 2>/dev/null)" ] && ran_case || fail "the run left a worktree behind: $(ls -A "$T/$PROJ.wt" 2>/dev/null)"
# B: a run that typed blocked(missingInput): the SAME kind on the item, its work in no commit, no sha
item bl1 blocked; tick bl1
[ "$(field bl1 outcome)" = blocked ] && [ "$(field bl1 kind)" = missingInput ] && [ -z "$(field bl1 sha)" ] && ran_case || fail "a blocked run did not report blocked(missingInput): $(outcome bl1)"
# C: the provider call fails: a typed blocked, whatever kind (a failed route is never a done run)
item fa1 fail; tick fa1
[ "$(field fa1 outcome)" = blocked ] && [ -n "$(field fa1 kind)" ] && [ -z "$(field fa1 sha)" ] && ran_case || fail "a failed run did not report a typed blocked: $(outcome fa1)"
# D: the route never answers: the call deadline passes, the run ends blocked(providerStall)
item st1 stall; tick st1
# E: THE JOURNAL PATH. A done run, and claim finds its typed record where the profile says it is (the file scripts/task wrote there), so the item lands.
item jp1 ok; tick jp1
jf="$T/journals/task-jp1.journal"
[ "$(field jp1 outcome)" = landed ] && [ -s "$jf" ] && ran_case || fail "claim did not read the typed record of jp1 at the journal path it hands the run: $(outcome jp1)"
# F: every item ended exactly once; only the two ok items landed; no item that did not land reports a sha; every verified item has a commit
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r .id | sort | uniq -d | wc -l)" = 0 ] && ran_case || fail "an item was finished twice"
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r 'select(.body.outcome=="landed") | .id' | sort | paste -sd, -)" = "jp1,ok1" ] && ran_case || fail "not exactly the two ok items landed"
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r 'select(.body.outcome!="landed" and ((.body.sha // "") != "")) | .id' | wc -l)" = 0 ] && ran_case || fail "an item that did not land reports a sha: $(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -c 'select(.body.outcome!="landed" and ((.body.sha // "") != "")) | {id,outcome:.body.outcome,kind:.body.kind,sha:.body.sha}' | tr "\n" " ")"
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r 'select(.body.kind=="verified" and (.body.sha|test("^[0-9a-f]{7,}$")|not)) | .id' | wc -l)" = 0 ] && ran_case || fail "an item verified with no commit sha"
# G: nothing was pushed anywhere: the project still has its one commit on main, and its remote's main is that same commit (the landing was simulated)
[ "$(git -C "$T/$PROJ" rev-list --count main)" = 1 ] && [ "$(git -C "$T/$PROJ.git" rev-parse main)" = "$(git -C "$T/$PROJ" rev-parse main)" ] && ran_case || fail "the run landed for real (main moved, or the remote's main did)"
# H: a blocked item's branch is KEPT with its commit (the artifact rule: its work is not thrown away)
[ -n "$(git -C "$T/$PROJ" branch --list 'agent/bl1')" ] && ran_case || fail "a blocked item's branch was thrown away"
ran_done test_pool_claim
echo "tier1: pool/claim end to end offline (git queue, mock worker, simulated landing): ok -> landed/verified+sha, blocked -> its own kind, fail -> a typed blocked, stall -> blocked(providerStall), and a done run's typed record is found at the journal path scripts/task writes (a wrong name would end EVERY item blocked(noOutcome)): ok"
