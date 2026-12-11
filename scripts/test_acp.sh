#!/usr/bin/env bash
# Offline process-boundary test (mock model, no network, no paid call) of `lung-agent --acp` (ACP v1 JSON-RPC 2.0 stdio server, I-20 A1):
# 1. `initialize` (protocolVersion 1 -> ok; unsupported protocolVersion -> -32602).
# 2. `session/new` -> returns a non-empty `sessionId`.
# 3. `session/prompt` (turn 1) -> streams `session/update` notifications (`tool_call`, `tool_call_update`, `usage_update`, `turn_end`) and returns `stopReason: "end_turn"`.
# 4. `session/prompt` (turn 2 on the same `sessionId`) -> multi-turn continuation preserves the prior conversation as a byte-identical prefix (decision 0002) and returns `stopReason: "end_turn"`.
# 5. Fail-closed JSON-RPC 2.0 errors: malformed JSON (`-32700`), unknown method (`-32601`), unknown sessionId (`-32602`).
# 6. `lung-check Lung.AcpPort` offline conformance suite passes at the process boundary.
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

    # 4. session/prompt turn 1 -> live session/update notifications + end_turn
    send({"jsonrpc": "2.0", "id": 4, "method": "session/prompt", "params": {"sessionId": sid, "prompt": [{"type": "text", "text": "Compute 40+2."}]}})
    r4, n4 = read_until_id(4)
    assert r4["result"]["stopReason"] == "end_turn", r4
    kinds4 = [m["params"]["update"]["sessionUpdate"] for m in n4]
    assert all(m["method"] == "session/update" and m["params"]["sessionId"] == sid for m in n4), n4
    assert "tool_call" in kinds4 and "tool_call_update" in kinds4 and "usage_update" in kinds4 and "turn_end" in kinds4, kinds4
    usage_evts = [m["params"]["update"] for m in n4 if m["params"]["update"].get("sessionUpdate") == "usage_update"]
    assert usage_evts and isinstance(usage_evts[0].get("used"), int) and isinstance(usage_evts[0].get("size"), int) and usage_evts[0]["size"] >= usage_evts[0]["used"], usage_evts

    # 5. session/prompt turn 2 -> multi-turn continuation
    send({"jsonrpc": "2.0", "id": 5, "method": "session/prompt", "params": {"sessionId": sid, "prompt": [{"type": "text", "text": "Follow up."}]}})
    r5, n5 = read_until_id(5)
    assert r5["result"]["stopReason"] == "end_turn", r5
    kinds5 = [m["params"]["update"]["sessionUpdate"] for m in n5]
    assert "usage_update" in kinds5 and "turn_end" in kinds5, kinds5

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

# Offline conformance suite via lung-check
.lake/build/bin/lung-check --only Lung.AcpPort > "$T/check.out" 2> "$T/check.err" && ran_case || { echo "tier1: test_acp: lung-check Lung.AcpPort failed" >&2; cat "$T/check.err" >&2; exit 1; }
grep -q "acp-port: stdio JSON-RPC 2.0 dispatch, session/update streaming, cancel/refusal stop reasons, and fail-closed errors ok" "$T/check.out" && ran_case || { echo "tier1: test_acp: unexpected lung-check output" >&2; cat "$T/check.out" >&2; exit 1; }

ran_done test_acp
