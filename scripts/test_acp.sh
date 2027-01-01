#!/usr/bin/env bash
# Offline process-boundary test (mock model, no network, no paid call) of `lung-agent --acp` (ACP v1 JSON-RPC 2.0 stdio server, I-20 A1 / I-26 D4+D6):
# 1. `initialize` (protocolVersion 1 -> ok; unsupported protocolVersion -> -32602).
# 2. `session/new` -> returns a non-empty `sessionId`.
# 3. `session/prompt` (turn 1) -> streams `session/update` notifications (`tool_call`, `tool_call_update`, `usage_update`, `turn_end`) and returns `stopReason: "end_turn"`, `outcome`, and `artifact.journalPath`.
# 4. `session/prompt` (turn 2 on the same `sessionId`) -> multi-turn continuation preserves the prior conversation as a byte-identical prefix (decision 0002) and returns `stopReason: "end_turn"`, `outcome`, and `artifact.journalPath`.
# 5. Fail-closed JSON-RPC 2.0 errors: malformed JSON (`-32700`), unknown method (`-32601`), unknown sessionId (`-32602`).
# 6. `ToolPermissions` enforcement (`session/new` with `toolPermissions: {nativeTools: ["recall"], allowedMcps: ["allowed_srv"]}`):
#    only `recall`, `finish`, and `mcp__allowed_srv__*` appear in the model's `tools` declaration; unallowed native tools (`python`) and unallowed MCP servers (`blocked_srv`) are excluded.
# 7. Ephemeral microVM resume (`lung-agent --acp --continue JOURNAL`):
#    resumes from an existing journal produced by a prior ACP session, preserves the prior messages as a byte-identical prefix, and returns `outcome` + `artifact.journalPath` pointing to the resumed journal;
#    invalid CLI trailing args fail closed with exit 2; missing journal fails closed on `session/new` with `-32603`.
# 8. `lung-check Lung.AcpPort` offline conformance suite passes at the process boundary.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh

srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT

mkdir -p "$T/home" "$T/work" "$T/state" "$T/bodies"
MOCK_BODIES="$T/bodies" MOCK_LOG="$T/mock.log" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(40+2)"}}]},{"text":"Turn 1 done.","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]},{"text":"Turn 2 done.","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'

python3 - "$port" "$T" <<'PY' && ran_case || { echo "tier1: test_acp: ACP stdio protocol check failed" >&2; exit 1; }
import json, os, subprocess, sys

port, T = sys.argv[1], sys.argv[2]
env = os.environ.copy()
env.update({
    "LUNG_HOME": os.path.join(T, "home"),
    "LUNG_BASE_URL": f"http://127.0.0.1:{port}/v1",
    "LUNG_MODEL": "mock",
    "LUNG_API_KEY": "x",
    "LUNG_CALLS_PER_HOUR": "1000",
    "LUNG_WORKDIR": os.path.join(T, "work"),
    "LUNG_PY_STATE": os.path.join(T, "state"),
})

proc = subprocess.Popen(
    [".lake/build/bin/lung-agent", "--acp"],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    text=True,
    env=env,
    bufsize=1,
)

def send(obj):
    proc.stdin.write(json.dumps(obj) + "\n")
    proc.stdin.flush()

def read_until_id(target_id):
    notifs = []
    while True:
        line = proc.stdout.readline()
        assert line, f"EOF before response id={target_id}"
        msg = json.loads(line)
        if "id" in msg:
            assert msg["id"] == target_id, f"expected id={target_id}, got {msg}"
            return msg, notifs
        notifs.append(msg)

try:
    # 1. initialize ok
    send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": 1, "clientInfo": {"name": "test-acp", "version": "1.0"}}})
    r1, n1 = read_until_id(1)
    assert n1 == [], f"unexpected notifications on initialize: {n1}"
    assert r1["result"]["protocolVersion"] == 1, r1
    assert r1["result"]["agentInfo"]["name"] == "lung-agent", r1

    # 2. initialize unsupported protocolVersion -> -32602
    send({"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {"protocolVersion": 99}})
    r2, _ = read_until_id(2)
    assert r2["error"]["code"] == -32602, r2

    # 3. session/new
    send({"jsonrpc": "2.0", "id": 3, "method": "session/new", "params": {"cwd": os.path.join(T, "work")}})
    r3, _ = read_until_id(3)
    sid = r3["result"]["sessionId"]
    assert isinstance(sid, str) and len(sid) > 0, r3
    expected_jpath = os.path.join(T, "home", f"{sid}.journal")

    # 4. session/prompt turn 1 -> live session/update notifications + end_turn + WorkArtifact + Outcome
    send({"jsonrpc": "2.0", "id": 4, "method": "session/prompt", "params": {"sessionId": sid, "prompt": [{"type": "text", "text": "Compute 40+2."}]}})
    r4, n4 = read_until_id(4)
    assert r4["result"]["stopReason"] == "end_turn", r4
    assert r4["result"].get("outcome", {}).get("outcome") == "done", r4
    assert r4["result"].get("artifact", {}).get("journalPath") == expected_jpath, r4
    kinds4 = [m["params"]["update"]["sessionUpdate"] for m in n4]
    assert all(m["method"] == "session/update" and m["params"]["sessionId"] == sid for m in n4), n4
    assert "tool_call" in kinds4 and "tool_call_update" in kinds4 and "usage_update" in kinds4 and "agent_message_chunk" in kinds4 and "turn_end" not in kinds4, kinds4
    usage_evts = [m["params"]["update"] for m in n4 if m["params"]["update"].get("sessionUpdate") == "usage_update"]
    assert usage_evts and isinstance(usage_evts[0].get("used"), int) and isinstance(usage_evts[0].get("size"), int) and usage_evts[0]["size"] >= usage_evts[0]["used"], usage_evts

    # 5. session/prompt turn 2 -> multi-turn continuation + WorkArtifact + Outcome
    send({"jsonrpc": "2.0", "id": 5, "method": "session/prompt", "params": {"sessionId": sid, "prompt": [{"type": "text", "text": "Follow up."}]}})
    r5, n5 = read_until_id(5)
    assert r5["result"]["stopReason"] == "end_turn", r5
    assert r5["result"].get("outcome", {}).get("outcome") == "done", r5
    assert r5["result"].get("artifact", {}).get("journalPath") == expected_jpath, r5
    kinds5 = [m["params"]["update"]["sessionUpdate"] for m in n5]
    assert "usage_update" in kinds5 and "agent_message_chunk" in kinds5 and "turn_end" not in kinds5, kinds5

    # 6. unknown sessionId -> -32602, unknown method -> -32601, malformed JSON -> -32700
    send({"jsonrpc": "2.0", "id": 6, "method": "session/prompt", "params": {"sessionId": "nope", "prompt": [{"type": "text", "text": "hi"}]}})
    r6, _ = read_until_id(6)
    assert r6["error"]["code"] == -32602, r6

    send({"jsonrpc": "2.0", "id": 7, "method": "session/bogus"})
    r7, _ = read_until_id(7)
    assert r7["error"]["code"] == -32601, r7

    proc.stdin.write("{bad-json\n")
    proc.stdin.flush()
    r8, _ = read_until_id(0)
    assert r8["error"]["code"] == -32700, r8

    proc.stdin.close()
    rc = proc.wait(timeout=15)
    assert rc == 0, f"lung-agent --acp exited {rc}: {proc.stderr.read()}"
    assert os.path.isfile(expected_jpath), f"missing session journal: {expected_jpath}"
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()
PY

# Verify turn 2's first request kept turn 1's messages as a byte-identical prefix
python3 - "$T/bodies/1.json" "$T/bodies/3.json" <<'PY' && ran_case || { echo "tier1: test_acp: multi-turn prefix check failed" >&2; exit 1; }
import json, sys
b1 = json.load(open(sys.argv[1]))
b3 = json.load(open(sys.argv[2]))
m1, m3 = b1["messages"], b3["messages"]
assert len(m1) >= 2 and m3[:len(m1)] == m1, "turn 1 messages are not a prefix of turn 2"
assert any(m.get("role") == "user" and "Follow up." in (m.get("content") or "") for m in m3[len(m1):]), "turn 2 prompt missing"
PY

# Ephemeral microVM resume (`--acp --continue JOURNAL`):
# Seed a session-mode round-ended journal (simulating a microVM turn suspended at roundEnd), then resume it via `lung-agent --acp --continue JOURNAL` in a fresh process.
stopmock; srv=
mkdir -p "$T/bodies_seed" "$T/bodies_resume" "$T/home_resume" "$T/state_seed" "$T/state_resume"
RESUME_JOURNAL="$T/home_resume/vm-session.journal"
MOCK_BODIES="$T/bodies_seed" MOCK_LOG="$T/mock_seed.log" mock_serve '{"replies":[{"text":"Seed round 1.","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
env LUNG_HOME="$T/home_resume" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$RESUME_JOURNAL" LUNG_WORKDIR="$T/work" LUNG_PY_STATE="$T/state_seed" \
  .lake/build/bin/lung-agent --session "Start in microVM." > "$T/seed.out" 2>&1 || { cat "$T/seed.out" >&2; echo "tier1: test_acp: seed --session failed" >&2; exit 1; }

stopmock; srv=
MOCK_BODIES="$T/bodies_resume" MOCK_LOG="$T/mock_resume.log" mock_serve '{"replies":[{"text":"Resumed in microVM.","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'

python3 - "$port" "$T" "$RESUME_JOURNAL" <<'PY' && ran_case || { echo "tier1: test_acp: --acp --continue JOURNAL resume check failed" >&2; exit 1; }
import json, os, subprocess, sys

port, T, jpath = sys.argv[1], sys.argv[2], sys.argv[3]
env = os.environ.copy()
env.update({
    "LUNG_HOME": os.path.join(T, "home_resume"),
    "LUNG_BASE_URL": f"http://127.0.0.1:{port}/v1",
    "LUNG_MODEL": "mock",
    "LUNG_API_KEY": "x",
    "LUNG_CALLS_PER_HOUR": "1000",
    "LUNG_WORKDIR": os.path.join(T, "work"),
    "LUNG_PY_STATE": os.path.join(T, "state_resume"),
})

proc = subprocess.Popen(
    [".lake/build/bin/lung-agent", "--acp", "--continue", jpath],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    text=True,
    env=env,
    bufsize=1,
)

def send(obj):
    proc.stdin.write(json.dumps(obj) + "\n")
    proc.stdin.flush()

def read_until_id(target_id):
    notifs = []
    while True:
        line = proc.stdout.readline()
        assert line, f"EOF before response id={target_id}"
        msg = json.loads(line)
        if "id" in msg:
            assert msg["id"] == target_id, f"expected id={target_id}, got {msg}"
            return msg, notifs
        notifs.append(msg)

try:
    send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": 1}})
    r1, _ = read_until_id(1)
    assert r1["result"]["protocolVersion"] == 1, r1

    send({"jsonrpc": "2.0", "id": 2, "method": "session/new", "params": {"cwd": os.path.join(T, "work")}})
    r2, _ = read_until_id(2)
    sid = r2["result"]["sessionId"]
    assert isinstance(sid, str) and len(sid) > 0, r2

    send({"jsonrpc": "2.0", "id": 3, "method": "session/prompt", "params": {"sessionId": sid, "prompt": [{"type": "text", "text": "Continue from microVM."}]}})
    r3, n3 = read_until_id(3)
    assert r3["result"]["stopReason"] == "end_turn", r3
    assert r3["result"].get("outcome", {}).get("outcome") == "done", r3
    assert r3["result"].get("artifact", {}).get("journalPath") == jpath, r3
    kinds3 = [m["params"]["update"]["sessionUpdate"] for m in n3]
    assert "usage_update" in kinds3 and "agent_message_chunk" in kinds3 and "turn_end" not in kinds3, kinds3

    proc.stdin.close()
    rc = proc.wait(timeout=15)
    assert rc == 0, f"lung-agent --acp --continue exited {rc}: {proc.stderr.read()}"
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()
PY

# Verify resumed request kept the prior conversation as a byte-identical prefix
python3 - "$T/bodies_seed/1.json" "$T/bodies_resume/1.json" <<'PY' && ran_case || { echo "tier1: test_acp: --acp --continue prefix check failed" >&2; exit 1; }
import json, sys
b_prev = json.load(open(sys.argv[1]))
b_res = json.load(open(sys.argv[2]))
m_prev, m_res = b_prev["messages"], b_res["messages"]
assert len(m_res) > len(m_prev) and m_res[:len(m_prev)] == m_prev, "resumed microVM messages did not preserve prior prefix"
assert any(m.get("role") == "user" and "Continue from microVM." in (m.get("content") or "") for m in m_res[len(m_prev):]), "resume prompt missing"
PY

# Fail-closed CLI & missing-journal checks for --acp --continue
set +e
.lake/build/bin/lung-agent --acp --continue >/dev/null 2>"$T/cli_bad.err"
bad_rc=$?
set -e
[ "$bad_rc" -eq 2 ] && grep -q "usage: lung-agent --acp" "$T/cli_bad.err" && ran_case || { echo "tier1: test_acp: --acp --continue without JOURNAL did not exit 2" >&2; exit 1; }

python3 - "$port" "$T" <<'PY' && ran_case || { echo "tier1: test_acp: missing-journal --acp --continue fail-closed check failed" >&2; exit 1; }
import json, os, subprocess, sys

port, T = sys.argv[1], sys.argv[2]
env = os.environ.copy()
env.update({
    "LUNG_HOME": os.path.join(T, "home_resume"),
    "LUNG_BASE_URL": f"http://127.0.0.1:{port}/v1",
    "LUNG_MODEL": "mock",
    "LUNG_API_KEY": "x",
    "LUNG_CALLS_PER_HOUR": "1000",
    "LUNG_WORKDIR": os.path.join(T, "work"),
    "LUNG_PY_STATE": os.path.join(T, "state_resume"),
})
proc = subprocess.Popen(
    [".lake/build/bin/lung-agent", "--acp", "--continue", os.path.join(T, "does-not-exist.journal")],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    text=True,
    env=env,
    bufsize=1,
)
try:
    proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 1, "method": "session/new", "params": {}}) + "\n")
    proc.stdin.flush()
    resp = json.loads(proc.stdout.readline())
    assert resp["id"] == 1 and resp["error"]["code"] == -32603, resp
    proc.stdin.close()
    assert proc.wait(timeout=15) == 0
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()
PY

# ToolPermissions conformance: declarative nativeTools + allowedMcps allowlists filter model tool declarations
cat > "$T/mcp_perm_mock.py" <<'PY'
import json, sys

label = sys.argv[1]
for raw in sys.stdin:
    line = raw.strip()
    if not line:
        continue
    msg = json.loads(line)
    if "id" not in msg:
        continue
    rid = msg["id"]
    m = msg.get("method", "")
    if m == "initialize":
        resp = {"jsonrpc": "2.0", "id": rid, "result": {"protocolVersion": "2024-11-05", "capabilities": {}}}
    elif m == "tools/list":
        resp = {
            "jsonrpc": "2.0",
            "id": rid,
            "result": {
                "tools": [
                    {
                        "name": "ping",
                        "description": f"Ping {label}",
                        "inputSchema": {"type": "object", "properties": {}},
                    }
                ]
            },
        }
    else:
        resp = {"jsonrpc": "2.0", "id": rid, "error": {"code": -32601, "message": f"unknown {m}"}}
    sys.stdout.write(json.dumps(resp) + "\n")
    sys.stdout.flush()
PY

stopmock; srv=
mkdir -p "$T/bodies_perms" "$T/home_perms" "$T/state_perms"
MOCK_BODIES="$T/bodies_perms" MOCK_LOG="$T/mock_perms.log" mock_serve '{"replies":[{"text":"Restricted ok.","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'

python3 - "$port" "$T" <<'PY' && ran_case || { echo "tier1: test_acp: ToolPermissions enforcement check failed" >&2; exit 1; }
import json, os, subprocess, sys

port, T = sys.argv[1], sys.argv[2]
mcp_cfg = [
    {"name": "allowed_srv", "transport": "stdio", "command": sys.executable, "args": [os.path.join(T, "mcp_perm_mock.py"), "allowed"]},
    {"name": "blocked_srv", "transport": "stdio", "command": sys.executable, "args": [os.path.join(T, "mcp_perm_mock.py"), "blocked"]},
]
env = os.environ.copy()
env.update({
    "LUNG_HOME": os.path.join(T, "home_perms"),
    "LUNG_BASE_URL": f"http://127.0.0.1:{port}/v1",
    "LUNG_MODEL": "mock",
    "LUNG_API_KEY": "x",
    "LUNG_CALLS_PER_HOUR": "1000",
    "LUNG_WORKDIR": os.path.join(T, "work"),
    "LUNG_PY_STATE": os.path.join(T, "state_perms"),
    "LUNG_MCP_SERVERS": json.dumps(mcp_cfg),
})

proc = subprocess.Popen(
    [".lake/build/bin/lung-agent", "--acp"],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    text=True,
    env=env,
    bufsize=1,
)

def send(obj):
    proc.stdin.write(json.dumps(obj) + "\n")
    proc.stdin.flush()

def read_until_id(target_id):
    notifs = []
    while True:
        line = proc.stdout.readline()
        assert line, f"EOF before response id={target_id}"
        msg = json.loads(line)
        if "id" in msg:
            assert msg["id"] == target_id, f"expected id={target_id}, got {msg}"
            return msg, notifs
        notifs.append(msg)

try:
    send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": 1}})
    assert read_until_id(1)[0]["result"]["protocolVersion"] == 1

    send({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "session/new",
        "params": {
            "cwd": os.path.join(T, "work"),
            "toolPermissions": {"nativeTools": ["recall"], "allowedMcps": ["allowed_srv"]},
        },
    })
    r2, _ = read_until_id(2)
    sid = r2["result"]["sessionId"]

    send({"jsonrpc": "2.0", "id": 3, "method": "session/prompt", "params": {"sessionId": sid, "prompt": [{"type": "text", "text": "Use only permitted tools."}]}})
    r3, _ = read_until_id(3)
    assert r3["result"]["stopReason"] == "end_turn", r3
    assert r3["result"].get("outcome", {}).get("outcome") == "done", r3
    assert r3["result"].get("artifact", {}).get("journalPath") == os.path.join(T, "home_perms", f"{sid}.journal"), r3
    assert not os.path.exists(os.path.join(T, "work", "lung-agent.journal.py")), "ACP must not write lung-agent.journal.py into cwd worktree"

    proc.stdin.close()
    assert proc.wait(timeout=15) == 0
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()

req = json.load(open(os.path.join(T, "bodies_perms", "1.json")))
tool_names = [t["function"]["name"] for t in req.get("tools", [])]
assert set(tool_names) == {"recall", "finish", "mcp__allowed_srv__ping"}, f"unexpected filtered tool list: {tool_names}"
assert "python" not in tool_names and "mcp__blocked_srv__ping" not in tool_names, tool_names
PY

# Wait for actual admission, not a guessed delay. The slow response would
# start a tool. The blocked guest has already committed one effect.
for mode in http watched guest resumed backoff; do
  stopmock; srv=
  mkdir -p "$T/$mode"/{home,work,state}
  if [ "$mode" = guest ]; then
    script='{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"write(\"before\", \"committed\"); import time; time.sleep(15); write(\"late\", \"bad\")"}},{"name":"python","arguments":{"code":"write(\"second\", \"bad\")"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
  else
    script='{"delays_ms":[15000,0],"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"write(\"late\", \"bad\")"}}]},{"text":"fresh","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
  fi
  if [ "$mode" = backoff ]; then
    script='{"replies":[{"reset":true},{"text":"fresh","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
  fi
  if [ "$mode" = resumed ]; then
    script='{"delays_ms":[0,15000,0],"replies":[{"text":"first","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]},{"text":"late"},{"text":"fresh","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
  fi
  MOCK_ARRIVE="$T/$mode/arrived" mock_serve "$script"
  python3 - "$port" "$T/$mode" "$mode" <<'PY' && ran_case || { echo "ACP cancel failed: $mode" >&2; exit 1; }
import json,os,pathlib,signal,subprocess,sys,time
port,root,mode=sys.argv[1:]; root=pathlib.Path(root); work=root/'work'
env=dict(os.environ,LUNG_HOME=str(root/'home'),LUNG_BASE_URL=f'http://127.0.0.1:{port}/v1',LUNG_MODEL='mock',LUNG_API_KEY='x',LUNG_WORKDIR=str(work),LUNG_PY_STATE=str(root/'state'),LUNG_CALL_PROGRESS=str(int(mode=='watched')),LUNG_RETRY_UNBOUNDED='1')
cmd=['.lake/build/bin/lung-agent','--acp']
proc=subprocess.Popen(cmd,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def send(i,method,**params):
    print(json.dumps(dict(jsonrpc='2.0',id=i,method=method,params=params)),file=proc.stdin,flush=True)
def receive(i):
    while True:
        msg=json.loads(proc.stdout.readline())
        if 'id' in msg:
            assert msg['id']==i,msg
            return msg
        assert msg['method']=='session/update',msg
signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('no ACP response')))
try:
    signal.alarm(20)
    send(1,'initialize',protocolVersion=1);receive(1)
    send(2,'session/new',cwd=str(work));sid=receive(2)['result']['sessionId']
    if mode=='resumed':
        send(20,'session/prompt',sessionId=sid,prompt=[{'type':'text','text':'first'}]);assert receive(20)['result']['stopReason']=='end_turn'
        (root/'arrived').unlink()
    send(3,'session/prompt',sessionId=sid,prompt=[{'type':'text','text':'slow'}])
    marker={'guest':work/'before','backoff':root/'home'/'judgments.jsonl'}.get(mode,root/'arrived')
    while not marker.exists() or not marker.stat().st_size: time.sleep(.01)
    signal.alarm(5);start=time.monotonic()
    if mode in ('watched','guest'):
        send(40,'session/cancel',sessionId='unknown');assert receive(40)['error']['code']==-32602
    if mode=='resumed':
        print(json.dumps(dict(jsonrpc='2.0',method='session/cancel',params={'sessionId':sid})),file=proc.stdin,flush=True)
    else: send(4,'session/cancel',sessionId=sid)
    frames=[json.loads(proc.stdout.readline()) for _ in range(1 if mode=='resumed' else 2)]
    replies={m['id']:m['result'] for m in frames}
    assert (mode=='resumed' or replies[4]=={}) and replies[3]['stopReason']=='cancelled',frames
    print(mode,'cancelled in',round(time.monotonic()-start,3),'s')
    journal=pathlib.Path(replies[3]['artifact']['journalPath']);original=journal.read_bytes()
    signal.alarm(20)
    send(5,'session/new',cwd=str(work));other=receive(5)['result']['sessionId']
    for i in [6,7]:
        send(i,'session/cancel',sessionId=other);assert receive(i)['result']=={}
    send(8,'session/prompt',sessionId=other,prompt=[{'type':'text','text':'fresh'}]);assert receive(8)['result']['stopReason']=='end_turn'
    proc.stdin.close();assert proc.wait(timeout=5)==0
    line=json.dumps(dict(jsonrpc='2.0',id=9,method='session/new',params={'cwd':str(work)}))+'\n'
    resumed=subprocess.run(cmd+['--continue',str(journal)],input=line,text=True,env=env,capture_output=True,timeout=5,check=True)
    assert json.loads(resumed.stdout)['error']['code']==-32603,resumed.stdout
    recovered=subprocess.run([cmd[0],'--recover',str(journal)],text=True,env=env,capture_output=True,timeout=5)
    assert recovered.returncode==1,recovered
    ended=subprocess.run([cmd[0],'outcome',str(journal)],text=True,env=env,capture_output=True,timeout=5)
    outcome=json.loads(ended.stdout)
    assert outcome==replies[3]['outcome'] and outcome['outcome']=='blocked' and outcome['kind']=='runFailed',outcome
    assert journal.read_bytes()==original and len((root/'arrived').read_text().splitlines())==2
    assert not (work/'late').exists() and not (work/'second').exists()
    if mode=='guest': assert (work/'before').read_text()=='committed'
finally:
    signal.alarm(0)
    if proc.poll() is None: proc.kill();proc.wait()
PY
done

# Offline conformance suite via lung-check
.lake/build/bin/lung-check --only Lung.AcpPort > "$T/check.out" 2> "$T/check.err" && ran_case || { echo "tier1: test_acp: lung-check Lung.AcpPort failed" >&2; cat "$T/check.err" >&2; exit 1; }
grep -q "acp-port: stdio JSON-RPC 2.0 dispatch, session/update streaming, cancel/refusal stop reasons, and fail-closed errors ok" "$T/check.out" && ran_case || { echo "tier1: test_acp: unexpected lung-check output" >&2; cat "$T/check.out" >&2; exit 1; }

ran_done test_acp
