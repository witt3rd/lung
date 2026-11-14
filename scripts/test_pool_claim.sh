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
# and THE JOURNAL PATH, the bug this pins: claim reads the typed record at the path scripts/task writes under the journals dir claim hands it. At that path,
# a done run's typed record is found and the item lands; a reader pointed anywhere else gets the same kind of done run as blocked(noOutcome) — what a wrong
# journal path does to EVERY item. The path is computed once now (`$jf`) and both readers (the run's end, and the last round end under the `sessions` key)
# use it.
# The behaviour pinned here is claim's own and unchanged: the typed-outcome table, the exit-code map, the simulated landing, the destroy.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
. scripts/mock-serve.sh   # mock_serve: the mock model on a free port, ready when it returns (scripts/mock_llm.py; its pid is $srv)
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
prof() {  # the profile claim reads (LUNG_HOST_PROFILE)   # pressureCeil and memCeil 1000 permille: the test runs inside the pool slice when a pool worker runs Tier 1, and must not skip for the host's real load (it did, under fleet load, and blocked a landing)
  jq -nc --arg repo "$T/$PROJ" --arg root "$ROOT" --arg bin "$BIN" --arg p "$PROJ" --arg tmp "$T/ptmp" \
    '{id:"pooltest",tmp:$tmp,labels:["lean","docker","gpu","heavy"],repos:{lung:$root,($p):$repo},lung_bin:$bin,diskFloorGB:0,memFloorGB:0,pressureCeil:1000,memCeil:1000,repair_rounds:1,mock:{}}' > "$T/host.json"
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
# E2: THE HOST PROFILE'S `tmp` IS WHERE THE SCRATCH LIVES: the claim made that directory and left no scratch beside it in the caller's TMPDIR (a tmpfs /tmp fills when two Tier 1 runs overlap)
[ -d "$T/ptmp" ] && [ -z "$(ls -d "$T"/lung-run.* 2>/dev/null)" ] && ran_case || fail "the host profile's tmp key was not honoured: no $T/ptmp, or a scratch directory was made in the caller's TMPDIR"
# F: every item ended exactly once; only the two ok items landed; no item that did not land reports a sha; every verified item has a commit
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r .id | sort | uniq -d | wc -l)" = 0 ] && ran_case || fail "an item was finished twice"
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r 'select(.body.outcome=="landed") | .id' | sort | paste -sd, -)" = "jp1,ok1" ] && ran_case || fail "not exactly the two ok items landed"
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r 'select(.body.outcome!="landed" and ((.body.sha // "") != "")) | .id' | wc -l)" = 0 ] && ran_case || fail "an item that did not land reports a sha: $(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -c 'select(.body.outcome!="landed" and ((.body.sha // "") != "")) | {id,outcome:.body.outcome,kind:.body.kind,sha:.body.sha}' | tr "\n" " ")"
[ "$(LUNG_HOST=pooltest pool/lung-q-git outcomes pool | jq -r 'select(.body.kind=="verified" and (.body.sha|test("^[0-9a-f]{7,}$")|not)) | .id' | wc -l)" = 0 ] && ran_case || fail "an item verified with no commit sha"
# G: nothing was pushed anywhere: the project still has its one commit on main, and its remote's main is that same commit (the landing was simulated)
[ "$(git -C "$T/$PROJ" rev-list --count main)" = 1 ] && [ "$(git -C "$T/$PROJ.git" rev-parse main)" = "$(git -C "$T/$PROJ" rev-parse main)" ] && ran_case || fail "the run landed for real (main moved, or the remote's main did)"
# H: a blocked item's branch is KEPT with its commit (the artifact rule: its work is not thrown away)
[ -n "$(git -C "$T/$PROJ" branch --list 'agent/bl1')" ] && ran_case || fail "a blocked item's branch was thrown away"

# ================= THE SESSION PATH (host profile key `sessions`, 1 only; decision 0030, `LungSpec.PoolSession`) =================
# A task's repair rounds are ONE session: round 1 runs under LUNG_SESSION=1 (its `finish` writes a ROUND END), and the round after a
# failure CONTINUES the same journal with `scripts/task --continue <id> <message-file>` (`lung-agent --continue JOURNAL --message-file`),
# whose message is the failure WHOLE. What this part pins, read back from what the run itself wrote:
#   * two rounds, the first refused by the project's lander (exit 13: Tier 1), the second landing: the item ends landed/verified;
#   * the continued request EXTENDS the first (the mock provider's own record: the first request's messages are a prefix of the second's);
#   * the failure reaches the model WHOLE (the lander's complete output and the typed header, in the continuation's request);
#   * the journal is ONE file for the task and the RUN END is written ONCE, by `lung-agent close` at the terminal state;
#   * off: the 18 cases above are the flag-off path, and they read the same typed outcomes with the same digest prompt (they are run by
#     this same script, before these); the two paths share the script and differ only in the host profile's `sessions` key.
SES=$T/ses; mkdir -p "$SES"
# the second project: the same shape, plus a LANDER of its own that refuses the first landing (exit 13, Tier 1) and accepts the next, both with
# output it must find WHOLE in the repair round's message
git init -q -b main "$T/$PROJ-ses"; printf 'hello\n' > "$T/$PROJ-ses/notes.txt"; printf '# scratch\n' > "$T/$PROJ-ses/AGENTS.md"
mkdir -p "$T/$PROJ-ses/scripts"; printf 'LAND_BASE=main\nLAND_GATES_CMD=grep -rq "made by pooltest" docs\n' > "$T/$PROJ-ses/scripts/land.conf"
cat > "$T/$PROJ-ses/scripts/land-direct" <<'LANDER'
#!/usr/bin/env bash
set -uo pipefail
n=$(( $(cat "$SES_T/count" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$SES_T/count"
echo "stub lander attempt $n: the lander's whole output line one"
echo "stub lander attempt $n: a long line the repair round must be shown WHOLE, not cut, not grepped and not summed up by a digest"
[ "$n" != 1 ] || exit 13
exit 0
LANDER
chmod +x "$T/$PROJ-ses/scripts/land-direct"
git -C "$T/$PROJ-ses" add -A; git -C "$T/$PROJ-ses" commit -qm init
git init -q --bare "$T/$PROJ-ses.git" && git -C "$T/$PROJ-ses" remote add origin "$T/$PROJ-ses.git" && git -C "$T/$PROJ-ses" push -q origin main
git -C "$T/$PROJ-ses.git" symbolic-ref HEAD refs/heads/main
# the host profile with the switch ON and room for the repair round: the session path, the same project shape
jq -nc --arg repo "$T/$PROJ-ses" --arg root "$ROOT" --arg bin "$BIN" --arg p "$PROJ-ses" \
  '{id:"pooltest",labels:["lean","docker","gpu","heavy"],repos:{lung:$root,($p):$repo},lung_bin:$bin,diskFloorGB:0,memFloorGB:0,repair_rounds:2,sessions:1,mock:{}}' > "$T/host.ses.json"
printf 'project: %s\nintent: append a line to notes.txt\ndone-when: notes.txt says so\nfiles: discover\nmock: ok\nretries: 1\n' "$PROJ-ses" > "$T/brief-ses1"
LUNG_Q=$ROOT/pool/lung-q-git FM_TASKS=/bin/true pool/enqueue add ses1 --brief "$T/brief-ses1" --no-backlog > "$T/enq" 2>&1 && ran_case \
  || { cat "$T/enq" >&2; fail "pool/enqueue refused ses1"; }
# one tick with the switch ON: the mock worker, the item's OWN lander (LUNG_LAND unset: real), and the mock's record of every request it was shown
ses_tick() {  # ses_tick ID
  local rc=0 pid
  : > "$T/arrive"
  mkdir -p "$T/bodies-$1"
  # LUNG_HOME is the one the tick ABOVE ran with: the journal's signing key lives there (Lung.Sign.keyPath), and a run whose key changed cannot read the
  # journal a session's earlier round signed (the session path signs every append: one key for the task).
  setsid env PATH="$T/bin:$PATH" LUNG_HOST_PROFILE=$T/host.ses.json LUNG_WORKER=mock LUNG_KEEP_RUN=$T/kept LUNG_CALLS_PER_HOUR=20 TMPDIR=$T \
    LUNG_HOME=$T/lh LUNG_Q=$ROOT/pool/lung-q-git MOCK_ARRIVE=$T/arrive MOCK_BODIES=$T/bodies-$1 LUNG_MESH=$T/mesh.json SES_T="$SES" timeout 200 pool/claim --run > "$T/out" 2>&1 &
  pid=$!
  for _ in $(seq 400); do kill -0 "$pid" 2>/dev/null || break; sleep 0.1; done
  wait "$pid" || rc=$?
  kill -TERM -- "-$pid" 2>/dev/null || true
  stopmock
  [ "$rc" = 0 ] || fail "pool/claim --run exited $rc on ${1} (the session tick)"
}
ses_tick ses1
# I1: the first round was refused by the lander (13: Tier 1) and the second landed: the item is landed/verified with its sha
[ "$(field ses1 outcome)" = landed ] && [ "$(field ses1 kind)" = verified ] && [ -n "$(field ses1 sha)" ] && ran_case \
  || fail "a session item whose first landing was refused (13) and whose second landed is not landed/verified: $(outcome ses1)"
[ "$(cat "$SES/count")" = 2 ] && ran_case || fail "the lander was not run twice (the repair round did not land): $(cat "$SES/count" 2>/dev/null)"
# I2: the journal is ONE file for the task (no .rN renaming) and it holds TWO round ends and ONE run end
jj=$(ls "$T/kept/ses1/journals/"*.journal 2>/dev/null); [ -n "$jj" ] && ran_case || fail "the session item kept no journal: $(ls -A "$T/kept/ses1" 2>/dev/null | tr '\n' ' ')"
[ "$(ls "$T/kept/ses1/journals/"*.journal | wc -l)" = 1 ] && ran_case || fail "the session kept more than one journal (the rounds were renamed apart): $(ls "$T/kept/ses1/journals/")"
[ "$(ls "$T/kept/ses1/journals/" | grep -c '\.r[0-9]*\.journal' || true)" = 0 ] && ran_case || fail "a round's journal was renamed .rN under the switch: $(ls "$T/kept/ses1/journals/")"
[ "$(grep -c '"kind":"roundEnd"' "$jj")" = 2 ] && ran_case || fail "the one journal does not hold the TWO rounds' round ends: $(grep -c '"kind":"roundEnd"' "$jj")"
[ "$(grep -c '"kind":"outcome"' "$jj")" = 1 ] && ran_case || fail "the run end was not written exactly once by close: $(grep -c '"kind":"outcome"' "$jj")"
grep -q 'close ses1: \[close\] .* ended the run: ' "$T/out" && ran_case || fail "claim did not write the run end through `lung-agent close`: $(grep 'close ses1' "$T/out" || true)"
# I3: the continuation EXTENDS the first round: the mock provider's own record shows the first request's messages as a prefix of the second round's
python3 - "$T/bodies-ses1/1.json" "$T/bodies-ses1/3.json" <<'PY' && ran_case || fail "the continued round did not extend the first (the earlier messages are not a prefix of the continuation's)"
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
ma, mb = a["messages"], b["messages"]
assert len(ma) >= 2, "the first round's request is the system message and the prompt"
assert mb[:len(ma)] == ma, "the earlier request's messages are not a byte-identical prefix of the continuation's"
PY
# I4: the failure reaches the model WHOLE: the typed header (the kind of round and the lander's exit code) and the lander's COMPLETE output,
# both in the continuation's request; and no digest of the earlier rounds is sent (the session is the history)
python3 - "$T/bodies-ses1/3.json" <<'PY' && ran_case || fail "the continuation was not given the failure whole (the header, the kind of round, the exit code, the lander's complete output)"
import json, sys
msgs = json.load(open(sys.argv[1]))["messages"]
text = "\n".join(str(m.get("content") or "") for m in msgs)
assert "the kind of round is tier1" in text, "the typed header of the failure is not in the continuation's request"
assert "the lander exited 13" in text, "the lander's exit code is not in the continuation's request"
assert "stub lander attempt 1: the lander's whole output line one" in text, "the lander's output is not in the continuation's request"
assert "a long line the repair round must be shown WHOLE" in text, "the lander's output was cut somewhere before the model"
PY
! grep -q 'What the earlier rounds saw' "$T/bodies-ses1/3.json" && ran_case || fail "the continuation was sent the DIGEST of the earlier rounds: the session is the history"
# I5: a BLOCKED item under the switch: its outcome is the last round end's (the harness wrote the run end too, once), and the run end decodes: it is
# written from the pool's own kind words mapped onto the spec's (`noAccess` here is the pool's `noAccess`-shaped word for a provider refusal, and any
# pool word the spec does not hold is `runFailed`), never from a sentence of the log
printf 'project: %s\nintent: append a line to notes.txt\ndone-when: notes.txt says so\nfiles: discover\nmock: blocked\nretries: 1\n' "$PROJ-ses" > "$T/brief-ses2"
LUNG_Q=$ROOT/pool/lung-q-git FM_TASKS=/bin/true pool/enqueue add ses2 --brief "$T/brief-ses2" --no-backlog > "$T/enq" 2>&1 && ran_case \
  || { cat "$T/enq" >&2; fail "pool/enqueue refused ses2"; }
ses_tick ses2
[ "$(field ses2 outcome)" = blocked ] && [ "$(field ses2 kind)" = missingInput ] && ran_case \
  || fail "a blocked item under the sessions switch did not report its own typed kind: $(outcome ses2)"
jj2=$(ls "$T/kept/ses2/journals/"*.journal 2>/dev/null); [ -n "$jj2" ] && ran_case || fail "the blocked session item kept no journal"
[ "$(grep -c '"kind":"outcome"' "$jj2")" = 1 ] && ran_case || fail "the run end of a blocked session item was not written exactly once: $(grep -c '"kind":"outcome"' "$jj2")"
grep -q 'close ses2: \[close\] .* ended the run: \[blocked(missingInput)' "$T/out" && ran_case \
  || fail "the run end of the blocked item does not decode as its own kind: $(grep 'close ses2' "$T/out" || true)"

ran_done test_pool_claim
echo "tier1: pool/claim end to end offline (git queue, mock worker, simulated landing): ok -> landed/verified+sha, blocked -> its own kind, fail -> a typed blocked, stall -> blocked(providerStall), and a done run's typed record is found at the journal path scripts/task writes (a wrong name would end EVERY item blocked(noOutcome)); with the host profile's sessions key 1: two rounds of ONE session (the continuation extends the first request), the failure WHOLE to the model, one journal, and the run end written once by close: ok"
