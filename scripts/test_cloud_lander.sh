#!/usr/bin/env bash
# Offline process-boundary test of `lung-orchestrate` two-phase `CloudLander` (`Lung.CloudLander`, `Lung.OrchestrateMain`):
# 1. Happy path (LUNG_BROKER_URL + LUNG_LAND_REPO set, mock broker HTTP server on ephemeral port 0, fake land-direct):
#    - Phase 1 (`--validate`) runs without calling the broker and with `LUNG_LAND_TOKEN`, `GITHUB_TOKEN`, and `GH_TOKEN` unset in child env.
#    - Phase 2 (`--push`) calls `POST /v1/github/mint` with `phase="lander"` and `ttl_seconds <= 600`, and passes the minted token in `LUNG_LAND_TOKEN` + bot identity env (never in argv).
#    - `lung-orchestrate` exits 0 and prints a JSON report with `outcome.outcome == "done"` and `landed == <sha>`.
# 2. Broker failure / missing bearer env (HTTP 502, unset LUNG_BROKER_TOKEN):
#    - Fails closed (`outcome.outcome == "blocked"`, `outcome.kind == "noAccess"`, `landed == null`) without spawning `--push`.
#    - Never leaks the broker bearer token or any minted token into stdout, stderr, or `trace.jsonl`.
# 3. Minted token redaction on `--push` failure:
#    - When fake lander echoes the minted token in stderr/reason on failure, `trace.jsonl` redacts it to `<redacted>` and never exposes the raw token.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-cloud-lander.XXXXXX")
SRV_PID=""
MOCK_LLM_PID=""
DECISION_PID=""
cleanup() {
  [ -z "$DECISION_PID" ] || kill "$DECISION_PID" 2>/dev/null || true
  [ -n "$SRV_PID" ] && kill "$SRV_PID" 2>/dev/null || true
  [ -n "$MOCK_LLM_PID" ] && kill "$MOCK_LLM_PID" 2>/dev/null || true
  rm -rf -- "$T"
}
trap cleanup EXIT

fail() {
  echo "tier1: cloud_lander: $1" >&2
  [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2
  [ ! -f "$T/out" ] || sed 's/^/     > /' "$T/out" >&2
  exit 1
}

ORCH=$PWD/.lake/build/bin/lung-orchestrate
AGENT=$PWD/.lake/build/bin/lung-agent
[ -x "$ORCH" ] || fail "missing executable $ORCH"
[ -x "$AGENT" ] || fail "missing executable $AGENT"

mkdir -p "$T/bin" "$T/state" "$T/work" "$T/scratch"

# Initialize a real git repo in $T/work so OrchestrateTaskAgent's `git rev-parse HEAD` detects a new commit
git init -q -b main "$T/work"
(
  cd "$T/work"
  git config user.email "test@example.invalid"
  git config user.name "test"
  echo "init" > README.md
  git add README.md
  git commit -qm "init"
)

# Ephemeral mock broker HTTP server on 127.0.0.1:0
python3 - "$T/broker.port" "$T/state" <<'PY' &
import http.server, json, os, sys

port_file, state_dir = sys.argv[1], sys.argv[2]

class Handler(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        n = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(n).decode("utf-8", "replace")
        auth = self.headers.get("Authorization", "")
        with open(os.path.join(state_dir, "broker.log"), "a") as f:
            f.write(json.dumps({"path": self.path, "auth": auth, "body": body}) + "\n")
        if os.path.exists(os.path.join(state_dir, "broker_502")):
            resp = json.dumps({"ok": False, "error": "upstream_unreachable"}).encode()
            self.send_response(502)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(resp)))
            self.end_headers()
            self.wfile.write(resp)
            return
        tok_file = os.path.join(state_dir, "next_token")
        tok = open(tok_file).read().strip() if os.path.exists(tok_file) else "ephem-push-tok-secret"
        resp = json.dumps({
            "ok": True,
            "token": tok,
            "ttl_seconds": 600,
            "expires_at": "2026-12-01T00:10:00Z",
        }).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(resp)))
        self.end_headers()
        self.wfile.write(resp)

    def log_message(self, *args):
        pass

srv = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w") as f:
    f.write(str(srv.server_port))
srv.serve_forever()
PY
SRV_PID=$!

for _ in $(seq 1 50); do
  [ -s "$T/broker.port" ] && break
  sleep 0.05
done
BROKER_PORT=$(cat "$T/broker.port")
[ -n "$BROKER_PORT" ] || fail "mock broker server did not write port"

# Seed a signed session. Only the successful repair appends a second round.
source scripts/mock-serve.sh
reply='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}'
MOCK_LOG="$T/mock_llm.log" mock_serve "{\"replies\":[$reply,$reply]}"
MOCK_LLM_PID=$srv

mkdir -p "$T/seed_home" "$T/seed_work" "$T/seed_state"
env LUNG_HOME="$T/seed_home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/seed.journal" LUNG_WORKDIR="$T/seed_work" LUNG_PY_STATE="$T/seed_state" \
  LUNG_MAX_TASKS=1 timeout 30 "$AGENT" --session "Seed journal." > "$T/seed.out" 2>&1 || fail "seed lung-agent failed: $(cat "$T/seed.out")"

# Fake agent: commits a file in $LUNG_WORKDIR and installs the signed journal + key into $LUNG_JOURNAL / $LUNG_HOME
cat > "$T/bin/fake-agent" <<'AGENT'
#!/usr/bin/env bash
set -euo pipefail
state="${LUNG_TEST_STATE_DIR:?}"
seed_dir="${LUNG_TEST_SEED_DIR:?}"
printf '%s\n' "$*" >> "$state/agent.log"
cd "${LUNG_TEST_WORKDIR:?}"
if [[ ${TEST_LEAN:-} == 1 ]]; then
  if [[ $1 == --continue ]]; then
    grep -Fq 'state the actual equality' "$3"
    echo 'theorem claim (n : Nat) : n + 0 = n := rfl' > Example.lean
  else
    echo 'theorem claim : True := trivial' > Example.lean
  fi
  git add Example.lean
fi
if [[ ${NO_EDIT_REPLY:-} == 1 && $1 != --continue ]];then
  echo 'theorem claim (n : Nat) : n + 0 = n := Nat.add_zero n' > Example.lean
  git add Example.lean
fi
if [[ ${NO_EDIT_REPLY:-} != 1 || $1 != --continue ]];then
  echo "change-$(date +%s%N)" >> work.txt
  git add work.txt
  git commit -qm "feat: agent commit"
fi
j="${LUNG_TEST_JOURNAL:?}"
h="${LUNG_TEST_HOME:?}"
mkdir -p "$(dirname "$j")" "$h"
if [[ $1 == --continue ]]; then
  if [[ ${STALE_REPAIR:-} == 1 ]]; then exit 0; fi
  exec env -i PATH="$PATH" HOME="$seed_dir" LUNG_HOME="$h" LUNG_JOURNAL="$j" \
    LUNG_BASE_URL="$TEST_MODEL_URL" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_MAX_TASKS=1 \
    LUNG_WORKDIR="$PWD" LUNG_PY_STATE="$seed_dir/seed_state" \
    timeout 30 "$TEST_AGENT" --session --continue "$j" --message-file "$3"
fi
cp "$seed_dir/seed.journal" "$j"
cp "$seed_dir/seed.journal.sig" "$j.sig"
cp "$seed_dir/seed_home/journal.key" "$h/journal.key"
AGENT
chmod +x "$T/bin/fake-agent"

# Fake land-direct: records argv and relevant env vars for --validate and --push
cat > "$T/bin/fake-lander" <<'LANDER'
#!/usr/bin/env bash
set -euo pipefail
state="${LUNG_TEST_STATE_DIR:?}"
mode="${1:-unknown}"
arg="${2:-}"
python3 - "$state/lander.log" "$mode" "$arg" <<'PY'
import json, os, sys
log_path, mode, arg = sys.argv[1:4]
rec = {
    "mode": mode,
    "arg": arg,
    "argv": sys.argv[2:],
    "LUNG_LAND_TOKEN": os.environ.get("LUNG_LAND_TOKEN"),
    "broker_present": "LUNG_BROKER_TOKEN" in os.environ,
    "GITHUB_TOKEN": os.environ.get("GITHUB_TOKEN"),
    "GH_TOKEN": os.environ.get("GH_TOKEN"),
    "GIT_AUTHOR_NAME": os.environ.get("GIT_AUTHOR_NAME"),
    "GIT_COMMITTER_NAME": os.environ.get("GIT_COMMITTER_NAME"),
    "GIT_AUTHOR_EMAIL": os.environ.get("GIT_AUTHOR_EMAIL"),
    "GIT_COMMITTER_EMAIL": os.environ.get("GIT_COMMITTER_EMAIL"),
}
with open(log_path, "a") as f:
    f.write(json.dumps(rec) + "\n")
PY

if [ "$mode" = "--validate" ]; then
  printf '{"sha":"%s","commits":1,"tier1_seconds":1,"result":"validated","exit":0}\n' "$arg"
  exit 0
elif [ "$mode" = "--push" ]; then
  if [ -f "$state/push_leak_fail" ]; then
    tok="${LUNG_LAND_TOKEN:-}"
    echo "fatal: push rejected for token ${tok}" >&2
    printf '{"sha":null,"commits":1,"tier1_seconds":null,"result":"error","exit":1,"reason":"auth failed for %s"}\n' "$tok"
    exit 1
  fi
  printf '{"sha":"%s","commits":1,"tier1_seconds":null,"result":"landed","exit":0}\n' "$arg"
  exit 0
fi
echo "unexpected mode: $mode" >&2
exit 2
LANDER
chmod +x "$T/bin/fake-lander"

write_spec() {
  local case_id="$1"
  local scratch="$T/scratch/$case_id"
  mkdir -p "$scratch"
  jq -cn \
    --arg workdir "$T/work" \
    --arg journal "$scratch/agent.journal" \
    --arg scratch "$scratch" \
    --arg taskId "task-$case_id" \
    --arg agent "$T/bin/fake-agent" \
    --arg lander "$T/bin/fake-lander" \
    '{
      fuse: 5000000000000,
      reviewers: [],
      deadlineMs: null,
      workdir: $workdir,
      journal: $journal,
      scratch: $scratch,
      taskId: $taskId,
      prompt: "do it",
      lander: [$lander],
      agent: {
        command: [$agent],
        cwd: $workdir,
        session: true,
        env: { LUNG_TEST_JOURNAL: $journal, LUNG_TEST_HOME: ($scratch + "/home"), LUNG_TEST_WORKDIR: $workdir }
      }
    }' > "$T/spec-$case_id.json"
}

run_orch() {
  local case_id="$1"
  shift
  env \
    LUNG_TEST_STATE_DIR="$T/state" \
    LUNG_TEST_SEED_DIR="$T" \
    LUNG_BROKER_URL="http://127.0.0.1:$BROKER_PORT" \
    LUNG_LAND_REPO="org/repo-a" \
    LUNG_LAND_APP_ID="12345" \
    LUNG_LAND_INSTALLATION_ID="67890" \
    LUNG_LAND_PEM_REF="secrets-store:forge-app-pem" \
    LUNG_LAND_BOT_IDENTITY="forge-lander[bot]" \
    LUNG_LAND_BOT_EMAIL="lander@example.invalid" \
    LUNG_PROJECT="proj-a" \
    LUNG_RUN_ID="run-$case_id" \
    LUNG_LAND_TOKEN="ambient-worker-should-be-stripped" \
    GITHUB_TOKEN="ambient-gh-should-be-stripped" \
    GH_TOKEN="ambient-gh-cli-should-be-stripped" \
    "$@" \
    "$ORCH" "$T/spec-$case_id.json" > "$T/out" 2> "$T/err"
}

# 1. Happy path: validate runs without broker or push tokens; push mints <=600s .lander token and lands
: > "$T/state/broker.log"
: > "$T/state/lander.log"
printf 'ephem-push-tok-happy\n' > "$T/state/next_token"
write_spec "happy"
rc=0; run_orch "happy" LUNG_BROKER_TOKEN="broker-bearer-secret" || rc=$?
[ "$rc" = 0 ] && ran_case || fail "happy path exited $rc"

COMMIT_SHA=$(git -C "$T/work" rev-parse HEAD)
jq -e --arg sha "$COMMIT_SHA" '.outcome.outcome == "done" and .landed == $sha' "$T/out" >/dev/null && ran_case || fail "happy path report mismatch: $(cat "$T/out")"

python3 - "$T/state/lander.log" "$T/state/broker.log" "$COMMIT_SHA" <<'PY' && ran_case || fail "happy path two-phase boundary assertion failed"
import json, sys
lander_recs = [json.loads(l) for l in open(sys.argv[1])]
broker_recs = [json.loads(l) for l in open(sys.argv[2])]
sha = sys.argv[3]

assert len(lander_recs) == 2, f"expected 2 lander calls, got {len(lander_recs)}"
val, push = lander_recs[0], lander_recs[1]

# Phase 1: --validate must strip all push tokens
assert val["mode"] == "--validate" and val["arg"] == sha, val
assert val["LUNG_LAND_TOKEN"] is None, f"validate leaked LUNG_LAND_TOKEN: {val['LUNG_LAND_TOKEN']}"
assert val["GITHUB_TOKEN"] is None, f"validate leaked GITHUB_TOKEN: {val['GITHUB_TOKEN']}"
assert val["GH_TOKEN"] is None, f"validate leaked GH_TOKEN: {val['GH_TOKEN']}"

# Broker: exactly 1 mint call (in Phase 2 only), phase=lander, ttl<=600, single repo, bearer auth
assert len(broker_recs) == 1, f"expected 1 broker call, got {len(broker_recs)}"
b = broker_recs[0]
assert b["path"] == "/v1/github/mint", b["path"]
assert b["auth"] == "Bearer broker-bearer-secret", b["auth"]
req = json.loads(b["body"])
assert req["permissions"] == {"contents": "write", "metadata": "read"}, req
assert req["repository"] == "org/repo-a", req
assert 1 <= req["ttl_seconds"] <= 600, req

# Phase 2: --push receives minted token in env + bot identity, never in argv
assert push["mode"] == "--push" and push["arg"] == sha, push
assert not val["broker_present"] and not push["broker_present"], "broker bearer reached a lander child"
assert push["LUNG_LAND_TOKEN"] == "ephem-push-tok-happy", push
assert push["GIT_AUTHOR_NAME"] == "forge-lander[bot]", push
assert push["GIT_COMMITTER_NAME"] == "forge-lander[bot]", push
assert push["GIT_AUTHOR_EMAIL"] == "lander@example.invalid", push
assert push["GIT_COMMITTER_EMAIL"] == "lander@example.invalid", push
assert all("ephem-push-tok-happy" not in a for a in push["argv"]), push["argv"]
PY

! grep -qE 'broker-bearer-secret|ephem-push-tok-happy' "$T/out" "$T/err" "$T/scratch/happy/trace.jsonl" && ran_case || fail "happy path leaked secret into output or trace"

# 2. Broker HTTP 502: fails closed to blocked/noAccess without spawning --push or leaking bearer
: > "$T/state/broker.log"
: > "$T/state/lander.log"
touch "$T/state/broker_502"
write_spec "broker502"
rc=0; run_orch "broker502" LUNG_BROKER_TOKEN="broker-bearer-secret" || rc=$?
rm -f "$T/state/broker_502"
[ "$rc" = 0 ] && jq -e '.outcome.outcome == "blocked" and .outcome.kind == "runFailed" and (.outcome.reason | contains("credential broker unavailable")) and .landed == null' "$T/out" >/dev/null && ran_case || fail "broker 502 did not fail closed: $(cat "$T/out")"
[ "$(wc -l < "$T/state/lander.log")" = 1 ] && grep -q '"mode": "--validate"' "$T/state/lander.log" && ! grep -q '"mode": "--push"' "$T/state/lander.log" && ran_case || fail "broker 502 spawned --push"
! grep -q 'broker-bearer-secret' "$T/out" "$T/err" "$T/scratch/broker502/trace.jsonl" && ran_case || fail "broker 502 leaked bearer token"

# 3. Missing LUNG_BROKER_TOKEN env var: fails closed without calling broker or spawning --push
: > "$T/state/broker.log"
: > "$T/state/lander.log"
write_spec "nobearer"
rc=0; env -u LUNG_BROKER_TOKEN \
  LUNG_TEST_STATE_DIR="$T/state" \
  LUNG_TEST_SEED_DIR="$T" \
  LUNG_BROKER_URL="http://127.0.0.1:$BROKER_PORT" \
  LUNG_LAND_REPO="org/repo-a" \
  LUNG_LAND_APP_ID="12345" \
  LUNG_LAND_INSTALLATION_ID="67890" \
  LUNG_LAND_PEM_REF="secrets-store:forge-app-pem" \
  LUNG_LAND_BOT_IDENTITY="forge-lander[bot]" \
  "$ORCH" "$T/spec-nobearer.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.outcome.outcome == "blocked" and .outcome.kind == "runFailed" and (.outcome.reason | contains("unset bearer env var")) and .landed == null' "$T/out" >/dev/null && ran_case || fail "missing bearer did not fail closed: $(cat "$T/out")"
[ ! -s "$T/state/broker.log" ] && ! grep -q '"mode": "--push"' "$T/state/lander.log" && ran_case || fail "missing bearer called broker or spawned --push"

# 4. Minted token redaction on --push failure: raw token never appears in trace.jsonl, stdout, or stderr
: > "$T/state/broker.log"
: > "$T/state/lander.log"
printf 'ephem-push-tok-leak-test\n' > "$T/state/next_token"
touch "$T/state/push_leak_fail"
write_spec "redact"
rc=0; run_orch "redact" LUNG_BROKER_TOKEN="broker-bearer-secret" || rc=$?
rm -f "$T/state/push_leak_fail"
[ "$rc" = 0 ] && jq -e '.outcome.outcome == "blocked" and .landed == null' "$T/out" >/dev/null && ran_case || fail "redact case unexpected report: $(cat "$T/out")"
! grep -qE 'ephem-push-tok-leak-test|broker-bearer-secret' "$T/out" "$T/err" "$T/scratch/redact/trace.jsonl" && ran_case || fail "minted token leaked in output or trace"
grep -q '<redacted>' "$T/scratch/redact/trace.jsonl" && ran_case || fail "trace.jsonl missing <redacted> marker"

# Required acceptance is part of validation even with zero reviewers. The gate
# must precede minting, use the rebased identity and never pass private output on.
cat > "$T/bin/pinned" <<'PIN'
#!/bin/sh
set -eu
case "$1" in
  --validate)
    test -z "${LUNG_BROKER_TOKEN+x}${GITHUB_TOKEN+x}${LUNG_LAND_TOKEN+x}" || exit 9
    echo '{"result":"validated","exit":0,"sha":"rebased","validated_base":"base","validated_tree":"tree"}' ;;
  --expected-base)
    test "$2:$3:$4" = 'base:--push:rebased' || exit 9
    echo pushed >> "${0%/*}/published"
    echo '{"result":"landed","exit":0,"sha":"rebased"}' ;;
  *) exit 9 ;;
esac
PIN
cat > "$T/bin/assess" <<'EVALUATOR'
#!/bin/sh
set -eu
test "$PWD" = / && test "$1:$2:$3:$4" = 'delivery:base:rebased:tree' || exit 9
test -z "${LUNG_BROKER_TOKEN+x}${GITHUB_TOKEN+x}${LUNG_LAND_TOKEN+x}${PGPASSWORD+x}" || exit 9
echo private-sentinel >&2
cat "${0%/*}/answer"
EVALUATOR
chmod +x "$T/bin/pinned" "$T/bin/assess"
for verdict in malformed passed; do
  : > "$T/state/broker.log"; : > "$T/state/lander.log"
  echo "$verdict" > "$T/bin/answer"
  write_spec "$verdict"
  run_orch "$verdict" LUNG_BROKER_TOKEN=broker-bearer-secret PGPASSWORD=synthetic LUNG_ACCEPTANCE_REQUEST=delivery \
    LUNG_ACCEPTANCE_ASSESSOR="$T/bin/assess" LUNG_ACCEPTANCE_LANDER="$T/bin/pinned" || fail 'gate failed to report'
  [ ! -s "$T/state/lander.log" ] && ! grep -q private-sentinel "$T/out" "$T/err" || fail 'untrusted launcher or private output reached worker'
  if [ "$verdict" = passed ]; then
    [ "$(wc -l < "$T/bin/published")" = 1 ] && jq -e '.landed=="rebased"' "$T/out" >/dev/null && ran_case || fail 'approved revision not published exactly once'
  else
    [ ! -s "$T/state/broker.log" ] && [ ! -e "$T/bin/published" ] && jq -e '.landed==null' "$T/out" >/dev/null && ran_case || fail 'invalid assessment reached publication'
  fi
done
# LAN: actual two-step lander, first candidate rejected, repaired one accepted.
mkdir -p "$T/work/.land"
echo 'LAND_TEST_CMD=test -s work.txt' > "$T/work/.land/land.conf"
cp .agents/skills/lean4-spec-auditor/SKILL.md "$T/work/audit.md"
git -C "$T/work" add .land/land.conf audit.md
git -C "$T/work" commit -qm 'chore: install fixture checks'
git clone -q --bare "$T/work" "$T/remote.git"
git -C "$T/remote.git" config core.logAllRefUpdates true
git -C "$T/work" remote add origin "$T/remote.git"
cat > "$T/bin/check-object" <<'CHECK'
#!/bin/bash
set -eu
log=${0%/*}/checked
[ "$(git -C "$5" rev-parse "$3^{tree}")" = "$4" ]
[ "$(git -C "$5" diff --no-renames --name-only "$2" "$3")" = work.txt ]
[ "$(git -C "$5" ls-remote origin refs/heads/main | cut -f1)" = "$2" ]
if [ ! -f "$log" ]; then echo "$3" > "$log"; echo rejected; exit 0; fi
[ "$(head -1 "$log")" != "$3" ]
echo "$3" >> "$log"; echo passed
CHECK
chmod +x "$T/bin/check-object"
write_spec local-gate
local_gate() {
  run_orch "$1" LUNG_LAND_REPO= LUNG_ACCEPTANCE_REQUEST=delivery LUNG_ACCEPTANCE_ASSESSOR="$T/bin/check-object" \
    LUNG_ACCEPTANCE_LANDER="$PWD/.land/tool/bin/land-direct" TEST_AGENT="$AGENT" TEST_MODEL_URL="http://127.0.0.1:$port/v1" STALE_REPAIR="$2"
}
local_gate local-gate 0 || fail 'LAN acceptance run failed'
[ "$(wc -l < "$T/bin/checked")" = 2 ] && [ "$(git -C "$T/remote.git" reflog show --format=%H main)" = "$(tail -1 "$T/bin/checked")" ] &&
  jq -e --arg oid "$(tail -1 "$T/bin/checked")" '.landed==$oid' "$T/out" >/dev/null && ran_case || fail 'only the corrected candidate should reach the remote'
# Even a new commit and exit 0 must not reuse the first round's signed success.
mv "$T/bin/checked" "$T/bin/approved-run"
before=$(git -C "$T/remote.git" rev-parse main)
write_spec stale-gate
local_gate stale-gate 1 || fail 'stale repair failed to report'
[ "$(wc -l < "$T/bin/checked")" = 1 ] && [ "$(git -C "$T/remote.git" rev-parse main)" = "$before" ] &&
  jq -e '.rounds==2 and .landed==null and .outcome.kind=="noFinish"' "$T/out" >/dev/null && ran_case || fail 'stale repair reached validation or publication'
# Supervisor-selected specialist: signed report_findings, whole repair feedback,
# then fresh approval on the corrected candidate. No credentials from the author.
kill "$MOCK_LLM_PID"; MOCK_LLM_PID=''
# Reviewer, continuing author, reviewer, then reviewer again on a moved base.
clean='{"tool_calls":[{"name":"report_findings","arguments":{"findings":[]}}]}'
MOCK_LOG="$T/council.log" mock_serve "{\"cost\":0.0001,\"replies\":[{\"tool_calls\":[{\"name\":\"report_findings\",\"arguments\":{\"findings\":[{\"declaration\":\"claim\",\"severity\":\"fix\",\"why\":\"state the actual equality\"}]}}]},$reply,$clean,$clean]}"
MOCK_LLM_PID=$srv
printf '%s\n' "$ORCH" "$port" > "$T/bin/settings"
mkdir "$T/bin/independent"
jq -nc --arg root "$T/bin/independent" --arg digest "$(sha256sum "$T/work/audit.md" | cut -d' ' -f1)" \
  '{delivery:"delivery",author:"coder",role:"lean4-spec-auditor",policy:"accepted",reviewer:"independent",root:$root,skill:"audit.md",skill_sha256:$digest,model:"mock",allowance_usd:"0.01",fuse_usd:"0.03",calls_per_hour:60,wall_s:30}' > "$T/bin/binding"
# Exercise the native selector with a scoped mock provider. A low and high
# answer, repeated across revalidation, then uncertainty and missing cost.
answers='{"model":"fixture","usage":{"cost":0.00001},"answers":{"interface":{"type":"noul","noul":0.01},"lean4-spec-auditor":{"type":"noul","noul":0.95}}}'
replies=$(jq -nc --argjson a "$answers" '{replies:([$a,$a,$a,($a|.answers.interface.noul=0.5),($a|del(.usage)),$a]|map({body:tojson}))}')
MOCK_DECISIONS_LOG="$T/requests" python3 scripts/mock-decisions.py 0 "$replies" >"$T/selector.port" & DECISION_PID=$!
for _ in $(seq 200); do grep -q '^PORT ' "$T/selector.port" && break; sleep 0.05; done
read -r _ decision_port < "$T/selector.port" || fail 'no decision endpoint'
printf '%s\n' "$decision_port" >> "$T/bin/settings"
jq -nc --arg trail "$T/bin/decisions" '{delivery:"delivery",author:"coder",policy:"accepted",required:[],model:"fixture",trail:$trail,roles:[{role:"interface",instructions:"UI?",yes:"interaction",no:"no interface"},{role:"lean4-spec-auditor",instructions:"Proof?",yes:"proof",no:"no proof"}]}' > "$T/bin/catalog"
cat > "$T/bin/select" <<'SELECT'
#!/bin/bash
set -eu
[[ $PWD == / && -z ${LUNG_LAND_TOKEN+x} && -z ${GITHUB_TOKEN+x} ]]
bin=${0%/*}; mapfile -t settings < "$bin/settings"
export LUNG_SELECTION_BINDING="$(<"$bin/catalog")" OPENROUTER_API_KEY=fixture LUNG_JUDGE_URL="http://127.0.0.1:${settings[2]}/decisions"
rc=0
"${settings[0]}" select "$@" > "$bin/select.out" || rc=$?
jq -nc --rawfile stdout "$bin/select.out" --argjson rc "$rc" '{exit:$rc,stdout:$stdout}' >> "$bin/selections"
cat "$bin/select.out"
exit "$rc"
SELECT
printf '#!/bin/bash\njq -c '\''{request:(.base="stale"),selected:["lean4-spec-auditor"]}'\'' <<<"$1"\n' > "$T/bin/stale"
chmod +x "$T/bin/select" "$T/bin/stale"
cat > "$T/bin/review" <<'REVIEW'
#!/bin/bash
set -euo pipefail
bin=${0%/*}; mapfile -t settings < "$bin/settings"
[[ $PWD == / && -z ${LUNG_LAND_TOKEN+x} && -z ${GITHUB_TOKEN+x} ]]
export LUNG_BASE_URL="http://127.0.0.1:${settings[1]}/v1" LUNG_API_KEY=x LUNG_MAX_TASKS=1 LUNG_DEPTH=1
export LUNG_REVIEW_BINDING="$(<"$bin/binding")"
rc=0
"${settings[0]}" review "$@" > "$bin/review.out" || rc=$?
jq -nc --rawfile stdout "$bin/review.out" --argjson rc "$rc" '{exit:$rc,stdout:$stdout}' >> "$bin/reviews"
tee -a "$bin/receipts" < "$bin/review.out"
exit "$rc"
REVIEW
# Advance only the disposable recipient after the first clean review.
cat > "$T/bin/race" <<'RACE'
#!/bin/bash
set -eu
bin=${0%/*}
"$bin/review" "$@"
if [[ $(jq -r .round <<<"$1") == 2 && ! -e $bin/moved ]]; then
  git -C "$bin/../other" push -q origin HEAD:main
  git -C "$bin/../other" rev-parse HEAD > "$bin/moved"
fi
RACE
chmod +x "$T/bin/review" "$T/bin/race"
printf '#!/bin/sh\necho passed\n' > "$T/bin/accept";chmod +x "$T/bin/accept"
council_run() {
  git -C "$T/work" switch -qc "fixture-$1" "$before"
  write_spec "$1"
  local policy
  policy=$(jq -nc --arg cmd "$2" '{command:$cmd,revision:"accepted",author:"coder",roles:["lean4-spec-auditor"]}')
  if [[ -n ${3:-} ]]; then
    policy=$(jq -c --arg selector "$3" '. + {selector:$selector,roles:["interface","lean4-spec-auditor"],required:[]}' <<<"$policy")
  fi
  local -a acceptance=()
  if [[ $1 != reviewed ]];then acceptance=(LUNG_ACCEPTANCE_REQUEST=delivery LUNG_ACCEPTANCE_ASSESSOR="$T/bin/accept");fi
  run_orch "$1" LUNG_LAND_REPO= LUNG_COUNCIL_DELIVERY=delivery "${acceptance[@]}" \
    LUNG_ACCEPTANCE_LANDER="$T/bin/exact" TEST_AGENT="$AGENT" TEST_MODEL_URL="http://127.0.0.1:$port/v1" \
    TEST_LEAN=1 LUNG_REVIEW_COUNCIL="$policy"
}
# The intervening base enrolls the recipient. Only the final, revalidated
# review can authorize the update. The operator, not the checkout, owns HOME.
printf '%s\n' "$PWD/.land/tool/bin/land-direct" > "$T/bin/lander"
cat > "$T/bin/exact" <<'EXACT'
#!/bin/bash
set -eu
export HOME=${0%/*}
exec "$(<"$HOME/lander")" "$@"
EXACT
portdir=$T/bin/.local/libexec/vbm-land
mkdir -p "$portdir"
cat > "$portdir/authorize" <<'AUTHORITY'
#!/bin/bash
set -euo pipefail
bin=${0%/.local/libexec/vbm-land/authorize}
mapfile -t settings < "$bin/settings"
cat > "$bin/line"
# Controlled recipient and supervisor records. Prior selection and round 2
# are independently known in this three-invocation fixture.
test "$(git -C "$1" remote get-url origin)" = "${bin%/bin}/remote.git"
jq -cn --slurpfile ds "$bin/selections" --slurpfile rs "$bin/reviews" \
  --arg policy "$(git -C "$1" rev-parse "$(<"$bin/moved"):.land/publication")" \
  --arg base "$(<"$bin/moved")" '
  {grant:{subject:({remote:"origin",ref:"refs/heads/main",base:$base,policy:$policy} + ($ds[2].stdout|fromjson|.request|{commit,tree})),
    rules:{revision:"accepted",author:"coder",command:"/review",selector:"/select",roles:["interface","lean4-spec-auditor"],required:[]},
    principals:{"lean4-spec-auditor":"independent"},prior:["lean4-spec-auditor"],round:2,delivery:"delivery"},
    selection:$ds[2],reviews:[$rs[2]]}' > "$bin/bundle"
cat "$bin/line" "$bin/bundle" | "${settings[0]}" authorize
AUTHORITY
chmod +x "$portdir/authorize" "$T/bin/exact"
# Independent acceptance and specialist review are cumulative. An explicit
# assessment request cannot be erased by supplying a council delivery.
write_spec incomplete
rc=0
run_orch incomplete LUNG_LAND_REPO= LUNG_ACCEPTANCE_REQUEST=delivery LUNG_ACCEPTANCE_ASSESSOR= \
  LUNG_COUNCIL_DELIVERY=delivery LUNG_ACCEPTANCE_LANDER="$PWD/.land/tool/bin/land-direct" \
  LUNG_REVIEW_COUNCIL="$(jq -nc --arg cmd "$T/bin/review" '{command:$cmd,revision:"accepted",author:"coder",roles:["lean4-spec-auditor"]}')" || rc=$?
[ "$rc" = 2 ] && [ ! -e "$T/scratch/incomplete/trace.jsonl" ] && ran_case || fail 'council replaced required acceptance'
council_run missing "$T/bin/not-installed" || fail 'missing council did not report'
jq -e '.outcome.kind=="unableToReview" and .landed==null' "$T/out" >/dev/null &&
  [ "$(git -C "$T/remote.git" rev-parse main)" = "$before" ] && ran_case || fail 'missing reviewer allowed publication'
council_run stale-selection "$T/bin/review" "$T/bin/stale" || fail 'stale selection failed to report'
jq -e '.outcome.outcome=="blocked" and .landed==null' "$T/out" >/dev/null && [ ! -e "$T/bin/receipts" ] &&
  [ "$(git -C "$T/remote.git" rev-parse main)" = "$before" ] && ran_case || fail 'stale selection reached review or push'
git clone -q "$T/remote.git" "$T/other"
echo enrolled > "$T/other/.land/publication"
echo intervening > "$T/other/other.txt";git -C "$T/other" add other.txt .land/publication
git -C "$T/other" -c user.name=test -c user.email=test@example.invalid commit -qm 'feat: advance fixture'
council_run reviewed "$T/bin/race" "$T/bin/select" || fail 'council run failed'
after=$(git -C "$T/remote.git" rev-parse main)
moved=$(<"$T/bin/moved")
[ "$(git -C "$T/remote.git" reflog show --format=%H main)" = "$(printf '%s\n%s\n%s' "$after" "$moved" "$before")" ] || fail 'unexpected intermediate publication'
jq -se --arg moved "$moved" --arg sha "$after" 'length==3 and all(.selected==["lean4-spec-auditor"] and .cost_pico==10000000) and (map(.request) | .[0].prior==[] and .[1].prior==["lean4-spec-auditor"] and .[2].prior==.[1].prior and .[2].base==$moved and .[2].commit==$sha)' "$T/bin/decisions" >/dev/null && ran_case || fail 'selection not refreshed'
jq -se --arg moved "$moved" --arg sha "$after" 'length==3 and map(.rounds)==[1,2,3] and .[0].verdict=="blocked" and .[0].request.round==1 and .[0].request.commit!=$sha and .[1].verdict=="clean" and .[1].request.round==2 and .[1].request.commit!=$sha and .[2].verdict=="clean" and .[2].request.round==2 and .[2].request.base==$moved and .[2].request.commit==$sha' "$T/bin/receipts" >/dev/null &&
  jq -e --arg sha "$after" '.rounds==2 and .landed==$sha' "$T/out" >/dev/null &&
  [ "$(git -C "$T/remote.git" show main:Example.lean)" = 'theorem claim (n : Nat) : n + 0 = n := rfl' ] && ran_case || fail 'council repair did not reach receiver'
jq -se 'map(.spentPico)==[100000000,100000000,100000000] and map(.cumulativePico)==[100000000,200000000,300000000]' "$T/bin/receipts" >/dev/null && ran_case || fail 'review spend not reconciled'
test -s "$T/bin/bundle" && ran_case || fail 'publication authority not called'
for change in '.reviews=[]' '.reviews+=.reviews' '.selection.exit=1' '.reviews[0].exit=1' \
    '.grant.subject.ref="refs/heads/other"' '.grant.round=1' '.grant.principals["lean4-spec-auditor"]="coder"' \
    '.reviews[0].stdout |= (fromjson | .request.tree="other" | tojson)' \
    '.reviews[0].stdout |= (fromjson | .findings=[{severity:"fix",declaration:"claim",why:"incorrect"}] | .verdict="blocked" | tojson)'; do
  jq -c "$change" "$T/bin/bundle" > "$T/invalid"
  rc=0
  cat "$T/bin/line" "$T/invalid" | "$ORCH" authorize > "$T/refusal" || rc=$?
  [ "$rc" = 2 ] && [ ! -s "$T/refusal" ] && ran_case || fail "authority accepted $change"
done
# Manual publication against the same enrolled recipient cannot reuse that
# successful bundle, including after a new mechanical validation.
git -C "$T/work" switch -qc fixture-manual "$after"
echo manual > "$T/work/manual.txt"
git -C "$T/work" add manual.txt
git -C "$T/work" commit -qm 'feat: manual candidate'
(cd "$T/work" && "$T/bin/exact" --validate HEAD) > "$T/manual" 2>&1 || fail 'manual validation failed'
manual=$(tail -1 "$T/manual" | jq -er .sha)
for path in direct unbound replay; do
  case $path in
    direct) args=("$manual") ;;
    unbound) args=(--push "$manual") ;;
    replay) args=(--expected-base "$after" --push "$manual") ;;
  esac
  rc=0
  (cd "$T/work" && "$T/bin/exact" "${args[@]}") > "$T/manual" 2>&1 || rc=$?
  [ "$rc" = 12 ] && [ "$(git -C "$T/remote.git" rev-parse main)" = "$after" ] && ran_case || fail "manual $path did not refuse"
done
# Reusing the root with a different reviewer or a changed skill must not
# start a fourth review or return a receipt, even on an otherwise valid request.
req=$(tail -1 "$T/bin/receipts" | jq -c .request)
for change in '.reviewer="different"' '.skill_sha256=("0"*64)' '.delivery="different"'; do
  rc=0
  env -i PATH="$PATH" LUNG_REVIEW_BINDING="$(jq -c "$change" "$T/bin/binding")" LUNG_BASE_URL=http://127.0.0.1:1 \
    timeout 10 "$ORCH" review "$req" "$T/work" >"$T/refusal" || rc=$?
  [ "$rc" = 2 ] && [ ! -s "$T/refusal" ] && ran_case || fail 'invalid binding did not refuse before launch'
done
subject=$(tail -1 "$T/bin/decisions" | jq -c .request)
for change in '.delivery="other"' '.tree=("0"*40)' '.catalog=[]' '.' '.'; do
  rc=0
  (cd / && env -i "$T/bin/select" "$(jq -c "$change" <<<"$subject")" "$T/work") >"$T/refusal" || rc=$?
  [ "$rc" != 0 ] && [ ! -s "$T/refusal" ] && ran_case || fail 'bad selection was accepted'
done
jq -se 'length==5 and .[3].selected==null and .[3].cost_pico==10000000 and .[4].selected==null and .[4].cost_pico==null' "$T/bin/decisions" >/dev/null &&
  jq -se 'length==5 and all(.state_keys==["diff"] and .questions==["interface","lean4-spec-auditor"])' "$T/requests" >/dev/null && ran_case || fail 'wrong decision calls or accounting'
# Exact validation: the supervisor releases only designated producer data.
# Repairing a missing dependency repeats validation of the identical SHA,
# not the producer round; a repeated outage cannot spin or enable a push.
cat > "$T/bin/local-validation" <<'VALIDATE'
#!/bin/bash
set -eu
bin=${0%/*}
if [[ $1 == --validate ]];then
  echo "$2" >> "$bin/attempts"
  mode=$(<"$bin/mode")
  if [[ ! -e $bin/tried || $mode == repeated ]];then
    touch "$bin/tried"
    echo private-diagnostic >&2
    case $mode in
      checks) extra='{"kind":"checks","report":"Example.lean: invalid equality"}' ;;
      environment) extra='{"kind":"environment","report":"fixture unavailable"}' ;;
      restored|repeated) extra='{"kind":"restored"}' ;;
      conflict) echo '{"result":"conflict","exit":11,"reason":"resolve overlap","files":["Example.lean"]}'; exit 11 ;;
      reason) echo '{"result":"tier1","exit":13,"reason":"compile step failed"}'; exit 13 ;;
      *) extra=null ;;
    esac
    jq -nc --argjson data "$extra" --arg log "$bin/private" '{result:"tier1",exit:13,reason:"private-diagnostic",log:$log,producer_feedback:$data}'
    exit 13
  fi
fi
exec "$bin/pinned" "$@"
VALIDATE
chmod +x "$T/bin/local-validation"
echo private-diagnostic > "$T/bin/private"; echo passed > "$T/bin/answer"
kill "$MOCK_LLM_PID"; MOCK_LLM_PID=''
MOCK_LOG="$T/mechanical.log" mock_serve "{\"replies\":[$reply,$reply,$reply]}"; MOCK_LLM_PID=$srv
for mode in checks reason conflict restored repeated environment invalid;do
  write_spec "$mode"; echo "$mode" > "$T/bin/mode"; rm -f "$T/bin/tried" "$T/bin/published" "$T/bin/attempts"
  run_orch "$mode" LUNG_LAND_REPO= LUNG_ACCEPTANCE_REQUEST=delivery LUNG_ACCEPTANCE_ASSESSOR="$T/bin/assess" \
    LUNG_ACCEPTANCE_LANDER="$T/bin/local-validation" TEST_AGENT="$AGENT" TEST_MODEL_URL="http://127.0.0.1:$port/v1" || fail "validation $mode"
  trace=$T/scratch/$mode/trace.jsonl; fb=$T/scratch/$mode/feedback-2.txt
  ! grep -qE 'private-diagnostic|private-sentinel' "$trace" "$T/out" "$T/err" || fail 'private validation details escaped'
  case $mode in
    checks|reason|conflict)
      case $mode in checks) detail='Example.lean: invalid equality';; reason) detail='compile step failed';; conflict) detail='conflicted files: Example.lean';; esac
      grep -Fq "$detail" "$fb" && jq -e '.rounds==2 and .landed=="rebased"' "$T/out" >/dev/null && ran_case || fail "missing repair $mode" ;;
    restored)
      [[ ! -e $fb && $(wc -l < "$T/bin/attempts") == 2 && $(sort -u "$T/bin/attempts"|wc -l) == 1 ]] &&
        jq -e '.rounds==1 and .landed=="rebased"' "$T/out" >/dev/null && ran_case || fail 'restoration changed producer or revision' ;;
    *)
      if [[ $mode == repeated ]];then [[ $(wc -l < "$T/bin/attempts") == 2 ]] || fail 'repeated restoration did not stop';fi
      if [[ $mode == environment ]];then jq -e '.outcome.reason=="fixture unavailable"' "$T/out" >/dev/null || fail 'lost environmental exception';fi
      [[ ! -e $fb && ! -e $T/bin/published ]] && jq -e '.rounds==1 and .outcome.outcome=="blocked" and .landed==null' "$T/out" >/dev/null && ran_case || fail "outage resumed producer: $mode" ;;
  esac
done
# A disputed finding is not itself permission. Revalidate unchanged HEAD and
# require the continuing signed reviewer to clear the objection independently.
kill "$MOCK_LLM_PID"; MOCK_LLM_PID=''
objection='{"tool_calls":[{"name":"report_findings","arguments":{"findings":[{"declaration":"claim","severity":"fix","why":"The proof relies on commutativity, which is out of scope."}]}}]}'
response='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["The claim uses Nat.add_zero, not commutativity."]}}]}'
MOCK_BODIES="$T/dialogue" MOCK_LOG="$T/dialogue.log" mock_serve "{\"cost\":0.0001,\"replies\":[$objection,$response,$clean]}"; MOCK_LLM_PID=$srv
printf '%s\n' "$ORCH" "$port" > "$T/bin/settings"
mkdir "$T/bin/dispute"
jq --arg root "$T/bin/dispute" '.root=$root' "$T/bin/binding" > "$T/bin/reviewer-next"; mv "$T/bin/reviewer-next" "$T/bin/binding"
# This disposable remote is separate from the earlier enrolled race fixture.
git clone -q --bare "$T/work" "$T/dialogue.git"; git -C "$T/work" remote set-url origin "$T/dialogue.git"
git -C "$T/dialogue.git" update-ref refs/heads/main "$before"
git -C "$T/dialogue.git" symbolic-ref HEAD refs/heads/main
git -C "$T/work" switch -qc fixture-dialogue "$before"
write_spec dispute
run_orch dispute LUNG_LAND_REPO= LUNG_COUNCIL_DELIVERY=delivery LUNG_ACCEPTANCE_LANDER="$T/bin/exact" \
  LUNG_REVIEW_COUNCIL="$(jq -nc --arg cmd "$T/bin/review" '{command:$cmd,revision:"accepted",author:"coder",roles:["lean4-spec-auditor"]}')" \
  NO_EDIT_REPLY=1 TEST_AGENT="$AGENT" TEST_MODEL_URL="http://127.0.0.1:$port/v1" || fail 'disputed finding run'
tail -2 "$T/bin/receipts" | jq -se --arg sha "$(git -C "$T/dialogue.git" rev-parse main)" '
  map(.verdict)==["blocked","clean"] and map(.rounds)==[1,2] and all(.request.commit==$sha) and
  .[1].request.producer_assumptions==["The claim uses Nat.add_zero, not commutativity."]' >/dev/null &&
  jq -e 'any(.messages[];.role=="user" and (.content|tostring|contains("not commutativity")))' "$T/dialogue/3.json" >/dev/null &&
  jq -se '[.[]|.action|select(.action=="validate")|.commit] | length==2 and .[0]==.[1]' "$T/scratch/dispute/trace.jsonl" >/dev/null && ran_case || fail 'rebuttal did not reach continuing reviewer'
# 8408: this reviewer needs the operator's observations, not a producer edit.
# The port sees no model key, receives no executable input, and may only
# return evidence for the complete challenged subject. All remotes disposable.
cat >"$T/bin/observe" <<'OBSERVE'
#!/bin/bash
set -eu
[[ $PWD == / && -z ${LUNG_API_KEY+x} && -z ${LUNG_REVIEW_BINDING+x} ]]
bin=${0%/*}
printf 'called\n' >>"$bin/observed"
case $(<"$bin/observation") in
  stale) change='.subject.request.base="wrong"' ;;
  wrong) change='.subject.request.tree="wrong"' ;;
  round) change='.subject.request.round+=1' ;;
  absent) change='del(.verification)' ;;
  denied) change='.status="denied"' ;;
  unavailable) exit 1 ;;
  *) change='.' ;;
esac
jq -c '{subject:.,status:"observed",source:"enclosing source",verification:"paired plans and identical output"}' "$1" | jq -c "$change"
OBSERVE
chmod +x "$T/bin/observe"
ask='{"tool_calls":[{"name":"report_findings","arguments":{"request_evidence":"Supply enclosing source, plans and paired comparison"}}]}'
for mode in absent denied unavailable stale wrong round repeated missing supplied; do
  kill "$MOCK_LLM_PID"; MOCK_LLM_PID=''
  next=$clean; if [[ $mode == repeated ]]; then next=$ask; fi
  MOCK_BODIES="$T/$mode-bodies" mock_serve "{\"cost\":0.0001,\"replies\":[$ask,$next]}"; MOCK_LLM_PID=$srv
  printf '%s\n' "$ORCH" "$port" > "$T/bin/settings"
  root="$T/bin/evidence-$mode"; mkdir "$root"
  echo "$mode" >"$T/bin/observation"; : >"$T/bin/observed"
  jq --arg root "$root" --arg cmd "$T/bin/observe" --arg mode "$mode" '.root=$root | if $mode=="missing" then del(.evidence_command) else .evidence_command=$cmd end' "$T/bin/binding" >"$T/bin/updated"
  mv "$T/bin/updated" "$T/bin/binding"
  git -C "$T/work" switch -qc "fixture-evidence-$mode" "$before"
  git -C "$T/dialogue.git" update-ref refs/heads/main "$before"
  write_spec "evidence-$mode"
  run_orch "evidence-$mode" LUNG_LAND_REPO= LUNG_COUNCIL_DELIVERY=delivery LUNG_ACCEPTANCE_LANDER="$T/bin/exact" \
    LUNG_REVIEW_COUNCIL="$(jq -nc --arg cmd "$T/bin/review" '{command:$cmd,revision:"accepted",author:"coder",roles:["lean4-spec-auditor"]}')" \
    NO_EDIT_REPLY=1 TEST_AGENT="$AGENT" TEST_MODEL_URL="http://127.0.0.1:$port/v1" || fail "evidence $mode"
  receipt=$(git -C "$T/dialogue.git" rev-parse main)
  calls=1; if [[ $mode == missing ]];then calls=0;fi
  [[ $(wc -l <"$T/bin/observed") == "$calls" ]] && jq -e '.rounds==1' "$T/out" >/dev/null || fail "evidence loop: $mode"
  if [[ $mode == supplied ]]; then
    jq -e --arg sha "$receipt" '.landed==$sha' "$T/out" >/dev/null &&
      jq -e --arg sha "$receipt" '.request.commit==$sha and .request.round==1 and .rounds==2 and .verdict=="clean" and .spentPico==200000000 and .cumulativePico==200000000 and (.evidenceDigest|length)==64' "$T/bin/review.out" >/dev/null &&
      jq -e 'any(.messages[]; .role=="user" and (.content|tostring|contains("paired plans and identical output")))' "$T/$mode-bodies/2.json" >/dev/null && ran_case || fail 'no fresh evidence review'
  else
    [[ $receipt == "$before" && ! -s $T/bin/review.out ]] && jq -e '.landed==null and .outcome.kind=="unableToReview"' "$T/out" >/dev/null &&
      jq -e --arg m "$mode" '.reason==(if $m=="repeated" then "evidence_exhausted" else "observation_unavailable" end)' "$root/evidence-failure.json" >/dev/null && ran_case || fail "unsafe evidence $mode"
  fi
done
ran_done test_cloud_lander
