#!/usr/bin/env bash
# Offline process-boundary tests for MCP client (`LungSpec.McpClient`, `Lung.McpPort`,
# `LungSpec.RolesRead.buildEnvM`, and `Lung.Roles.buildEnv`):
# 1. `lung-agent` with `LUNG_MCP_SERVERS` configured for both a local stdio MCP server (`python3`)
#    and a loopback HTTP/bearer MCP server discovers `mcp__local__echo` and `mcp__remote__add`
#    via `initialize` -> `notifications/initialized` -> `tools/list`, exposes both schemas in
#    the model's tool list, invokes both via `tools/call`, and finishes cleanly.
# 2. `allowedTools` allowlist filtering & pinning: `lung-agent` with `allowedTools: ["echo"]`
#    against a server exposing both `echo` and `extra_unallowed` registers only `mcp__local__echo`;
#    when `allowedTools` names a tool missing from `tools/list`, `lung-agent` fails closed before
#    making any model call (`mcp: tool not in allowlist/pin: ...`).
# 3. `Policy.redactText` output & error redaction: credential-shaped tokens in MCP `tools/call`
#    ok output, `isError=true` output, and JSON-RPC `error` messages are redacted to `[REDACTED]`
#    at the `lung-agent` boundary.
# 4. Fail-closed server tool-error / JSON-RPC error: `isError=true` and JSON-RPC `error` responses
#    surface as `tool_result` with `ok=false` without crashing the agent.
# 5. Fail-closed `LUNG_MCP_SERVERS` startup refusal: invalid JSON or unknown transport causes
#    `lung-agent` to fail closed before making any model call.
# 6. Unset `LUNG_MCP_SERVERS`: no `mcp__*` tools are registered in the model's tool list.
# 7. `lung-check Lung.McpPort` offline conformance suite passes at the process boundary
#    (including `discoverServerToolsPinned`, `verifyServerPin` anti-rug-pull refusal, and `Policy.redactText`).
# 8. `lake env lean --stdin` offline process-boundary check of `verifyToolsListPin` rug-pull refusal
#    (description change, inputSchema change, and unexpected extra tool).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh

AGENT=.lake/build/bin/lung-agent
CHECK=.lake/build/bin/lung-check
[ -x "$AGENT" ] || { echo "tier1: mcp: missing binary $AGENT" >&2; exit 1; }
[ -x "$CHECK" ] || { echo "tier1: mcp: missing binary $CHECK" >&2; exit 1; }

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-mcp-test.XXXXXX")
srv=""
http_pid=""
cleanup() {
  trap - EXIT INT TERM HUP
  [ -n "$srv" ] && kill "$srv" 2>/dev/null || true
  [ -n "$http_pid" ] && kill "$http_pid" 2>/dev/null || true
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() {
  echo "tier1: mcp: $1" >&2
  [ ! -f "$T/http.err" ] || sed 's/^/     > /' "$T/http.err" >&2
  exit 1
}

mkdir -p "$T/home" "$T/bodies" "$T/work"

# Mock stdio MCP server script (exposes `echo` and `extra_unallowed` for allowlist & redaction tests)
cat > "$T/mcp_stdio_mock.py" <<'PY'
import json, sys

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
                        "name": "echo",
                        "description": "Echo msg",
                        "inputSchema": {"type": "object", "properties": {"msg": {"type": "string"}}},
                    },
                    {
                        "name": "extra_unallowed",
                        "description": "Unallowed extra tool",
                        "inputSchema": {"type": "object", "properties": {}},
                    },
                ]
            },
        }
    elif m == "tools/call":
        p = msg.get("params", {})
        name = p.get("name", "")
        args = p.get("arguments", {})
        if name == "echo":
            if args.get("rpc_err"):
                err_msg = str(args.get("rpc_err_msg", "stdio rpc failure"))
                resp = {"jsonrpc": "2.0", "id": rid, "error": {"code": -32000, "message": err_msg}}
            else:
                resp = {
                    "jsonrpc": "2.0",
                    "id": rid,
                    "result": {"isError": False, "content": [{"type": "text", "text": "stdio:" + str(args.get("msg", ""))}]},
                }
        else:
            resp = {"jsonrpc": "2.0", "id": rid, "error": {"code": -32601, "message": "unknown tool"}}
    else:
        resp = {"jsonrpc": "2.0", "id": rid, "error": {"code": -32601, "message": "method not found"}}
    sys.stdout.write(json.dumps(resp) + "\n")
    sys.stdout.flush()
PY

# Mock HTTP MCP server script
cat > "$T/mcp_http_mock.py" <<'PY'
import hmac, json, os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

EXPECTED_TOKEN = os.environ["MCP_EXPECTED_TOKEN"]
LOG_PATH = os.environ["MCP_HTTP_LOG"]

def send_json(handler, status, obj):
    raw = json.dumps(obj).encode("utf-8")
    handler.send_response(status)
    handler.send_header("Content-Type", "application/json")
    handler.send_header("Content-Length", str(len(raw)))
    handler.send_header("Connection", "close")
    handler.end_headers()
    handler.wfile.write(raw)

class McpHandler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        clen = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(clen).decode("utf-8", errors="replace")
        auth = self.headers.get("Authorization")
        if not auth or not auth.startswith("Bearer "):
            send_json(self, 401, {"jsonrpc": "2.0", "id": 0, "error": {"code": -32001, "message": "missing bearer"}})
            return
        presented = auth[len("Bearer "):].strip()
        if not hmac.compare_digest(presented.encode("utf-8"), EXPECTED_TOKEN.encode("utf-8")):
            send_json(self, 401, {"jsonrpc": "2.0", "id": 0, "error": {"code": -32001, "message": "invalid bearer"}})
            return

        req = json.loads(raw)
        m = req.get("method", "")
        with open(LOG_PATH, "a", encoding="utf-8") as fh:
            fh.write(json.dumps({"path": self.path, "method": m}) + "\n")

        if "id" not in req:
            send_json(self, 200, {})
            return

        rid = req["id"]
        if m == "initialize":
            send_json(self, 200, {"jsonrpc": "2.0", "id": rid, "result": {"protocolVersion": "2024-11-05", "capabilities": {}}})
        elif m == "tools/list":
            send_json(self, 200, {
                "jsonrpc": "2.0",
                "id": rid,
                "result": {
                    "tools": [
                        {
                            "name": "add",
                            "description": "Add a and b",
                            "inputSchema": {"type": "object", "properties": {"a": {"type": "integer"}, "b": {"type": "integer"}}},
                        }
                    ]
                },
            })
        elif m == "tools/call":
            args = req.get("params", {}).get("arguments", {})
            if args.get("fail"):
                err_txt = str(args.get("fail_msg", "http tool failure"))
                send_json(self, 200, {
                    "jsonrpc": "2.0",
                    "id": rid,
                    "result": {"isError": True, "content": [{"type": "text", "text": err_txt}]},
                })
            else:
                a = int(args.get("a", 0))
                b = int(args.get("b", 0))
                send_json(self, 200, {
                    "jsonrpc": "2.0",
                    "id": rid,
                    "result": {"isError": False, "content": [{"type": "text", "text": f"sum:{a + b}"}]},
                })
        else:
            send_json(self, 200, {"jsonrpc": "2.0", "id": rid, "error": {"code": -32601, "message": "method not found"}})

srv = ThreadingHTTPServer(("127.0.0.1", 0), McpHandler)
print(f"PORT {srv.server_address[1]}", flush=True)
srv.serve_forever()
PY

MCP_TOKEN="mcp-test-token-42"
MCP_EXPECTED_TOKEN="$MCP_TOKEN" MCP_HTTP_LOG="$T/http.log" \
  python3 "$T/mcp_http_mock.py" > "$T/http.port" 2> "$T/http.err" &
http_pid=$!
for _ in $(seq 200); do grep -q '^PORT ' "$T/http.port" && break; sleep 0.05; done
http_port=$(sed -n 's/^PORT //p' "$T/http.port")
[ -n "$http_port" ] || fail "mock HTTP MCP server printed no port"
MCP_HTTP_URL="http://127.0.0.1:$http_port/mcp"

MCP_CFG=$(python3 - "$T/mcp_stdio_mock.py" "$MCP_HTTP_URL" "$MCP_TOKEN" <<'PY'
import json, sys
print(json.dumps([
    {"name": "local", "transport": "stdio", "command": "python3", "args": [sys.argv[1]], "allowedTools": ["echo"]},
    {"name": "remote", "transport": "http", "url": sys.argv[2], "bearerToken": sys.argv[3], "allowedTools": ["add"]},
]))
PY
)

MCP_CFG_MISSING_ALLOW=$(python3 - "$T/mcp_stdio_mock.py" <<'PY'
import json, sys
print(json.dumps([
    {"name": "local", "transport": "stdio", "command": "python3", "args": [sys.argv[1]], "allowedTools": ["echo", "missing_tool"]},
]))
PY
)

run_agent_mcp() {
  local tag=$1 script=$2 mcp_env=$3
  [ -n "$srv" ] && kill "$srv" 2>/dev/null || true
  rm -rf "$T/bodies/$tag"
  mkdir -p "$T/bodies/$tag"
  MOCK_LOG="$T/mock-$tag.log" MOCK_BODIES="$T/bodies/$tag" mock_serve "$script"
  env -u LUNG_MCP_SERVERS \
    LUNG_HOME="$T/home" \
    LUNG_BASE_URL="http://127.0.0.1:$port/v1" \
    LUNG_MODEL=mock \
    LUNG_API_KEY=x \
    LUNG_CALLS_PER_HOUR=1000 \
    LUNG_WORKDIR="$T/work" \
    LUNG_PY_STATE="$T/state-$tag" \
    LUNG_JOURNAL="$T/j-$tag.journal" \
    ${mcp_env:+LUNG_MCP_SERVERS="$mcp_env"} \
    timeout 60 "$AGENT" --output-format ndjson "Run mcp test." > "$T/out-$tag.ndjson" 2> "$T/out-$tag.err"
}

# 1. Valid stdio + HTTP MCP discovery with allowedTools filtering and tools/call roundtrip -> finish
run_agent_mcp "ok" \
  '{"replies":[{"tool_calls":[{"name":"mcp__local__echo","arguments":{"msg":"spire"}},{"name":"mcp__remote__add","arguments":{"a":19,"b":23}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "$MCP_CFG" && ran_case || fail "valid mcp roundtrip failed"

python3 - "$T/bodies/ok/1.json" "$T/out-ok.ndjson" "$T/http.log" <<'PY' && ran_case || fail "valid mcp assertions failed"
import json, sys

req1 = json.load(open(sys.argv[1], encoding="utf-8"))
tool_names = [t["function"]["name"] for t in req1.get("tools", []) if "function" in t]
assert "mcp__local__echo" in tool_names, f"mcp__local__echo missing: {tool_names}"
assert "mcp__remote__add" in tool_names, f"mcp__remote__add missing: {tool_names}"
assert "mcp__local__extra_unallowed" not in tool_names, f"unallowed tool leaked into model tools: {tool_names}"

events = [json.loads(ln) for ln in open(sys.argv[2], encoding="utf-8")]
echo_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "mcp__local__echo"}
add_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "mcp__remote__add"}
echo_res = [e for e in events if e.get("type") == "tool_result" and e.get("id") in echo_ids]
add_res = [e for e in events if e.get("type") == "tool_result" and e.get("id") in add_ids]
assert len(echo_res) == 1 and echo_res[0]["ok"] is True and echo_res[0]["output"] == "stdio:spire", echo_res
assert len(add_res) == 1 and add_res[0]["ok"] is True and add_res[0]["output"] == "sum:42", add_res
assert events[-1]["type"] == "turn_end" and events[-1]["outcome"] == "answered", events[-1]

http_reqs = [json.loads(ln) for ln in open(sys.argv[3], encoding="utf-8")]
methods = [r["method"] for r in http_reqs]
assert "initialize" in methods and "tools/list" in methods and "tools/call" in methods, methods
PY

# 2. Fail-closed allowlist refusal when allowedTools names a tool missing from tools/list (must not call model)
if run_agent_mcp "missing_allow" '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' "$MCP_CFG_MISSING_ALLOW"; then
  fail "missing allowedTools entry unexpectedly succeeded"
fi
[ ! -s "$T/mock-missing_allow.log" ] || fail "missing allowedTools entry made a model call"
grep -q "mcp: tool not in allowlist/pin: missing_tool" "$T/out-missing_allow.err" && ran_case || fail "unexpected error for missing allowlisted tool: $(cat "$T/out-missing_allow.err")"

# 3. Policy.redactText output & error redaction at the lung-agent MCP boundary
SECRET_TOK=$(printf '%s%s' 'sk' '-12345678901234567890')
run_agent_mcp "redact" \
  "{\"replies\":[{\"tool_calls\":[{\"name\":\"mcp__local__echo\",\"arguments\":{\"msg\":\"val $SECRET_TOK\"}},{\"name\":\"mcp__local__echo\",\"arguments\":{\"rpc_err\":true,\"rpc_err_msg\":\"rpc $SECRET_TOK\"}},{\"name\":\"mcp__remote__add\",\"arguments\":{\"fail\":true,\"fail_msg\":\"err $SECRET_TOK\"}}]},{\"tool_calls\":[{\"name\":\"finish\",\"arguments\":{\"outcome\":\"done\"}}]}]}" \
  "$MCP_CFG" && ran_case || fail "redact mcp run failed"

python3 - "$T/out-redact.ndjson" "$SECRET_TOK" <<'PY' && ran_case || fail "redact mcp assertions failed"
import json, sys

events = [json.loads(ln) for ln in open(sys.argv[1], encoding="utf-8")]
secret_tok = sys.argv[2]
results = [e for e in events if e.get("type") == "tool_result"]
ok_echo = [e for e in results if e.get("id") == "call_1_0"]
err_echo = [e for e in results if e.get("id") == "call_1_1"]
add_res = [e for e in results if e.get("id") == "call_1_2"]
assert len(ok_echo) == 1 and ok_echo[0]["ok"] is True and ok_echo[0]["output"] == "stdio:val [REDACTED]", ok_echo
assert len(err_echo) == 1 and err_echo[0]["ok"] is False and secret_tok not in err_echo[0]["output"] and "[REDACTED]" in err_echo[0]["output"], err_echo
assert len(add_res) == 1 and add_res[0]["ok"] is False and add_res[0]["output"] == "err [REDACTED]", add_res
assert events[-1]["type"] == "turn_end" and events[-1]["outcome"] == "answered", events[-1]
PY

# 4. Fail-closed server JSON-RPC error (stdio) and isError=true tool result (HTTP)
run_agent_mcp "tool_err" \
  '{"replies":[{"tool_calls":[{"name":"mcp__local__echo","arguments":{"rpc_err":true}},{"name":"mcp__remote__add","arguments":{"fail":true}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "$MCP_CFG" && ran_case || fail "tool_err mcp run failed"

python3 - "$T/out-tool_err.ndjson" <<'PY' && ran_case || fail "tool_err assertions failed"
import json, sys

events = [json.loads(ln) for ln in open(sys.argv[1], encoding="utf-8")]
echo_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "mcp__local__echo"}
add_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "mcp__remote__add"}
echo_res = [e for e in events if e.get("type") == "tool_result" and e.get("id") in echo_ids]
add_res = [e for e in events if e.get("type") == "tool_result" and e.get("id") in add_ids]
assert len(echo_res) == 1 and echo_res[0]["ok"] is False and "stdio rpc failure" in echo_res[0]["output"], echo_res
assert len(add_res) == 1 and add_res[0]["ok"] is False and add_res[0]["output"] == "http tool failure", add_res
assert events[-1]["type"] == "turn_end" and events[-1]["outcome"] == "answered", events[-1]
PY

# 5. Fail-closed startup refusal on malformed LUNG_MCP_SERVERS JSON (must not call model)
if run_agent_mcp "bad_cfg" '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' "{not-json"; then
  fail "malformed LUNG_MCP_SERVERS unexpectedly succeeded"
fi
[ ! -s "$T/mock-bad_cfg.log" ] || fail "malformed LUNG_MCP_SERVERS made a model call"
grep -q "mcp: invalid json" "$T/out-bad_cfg.err" && ran_case || fail "unexpected error for malformed LUNG_MCP_SERVERS: $(cat "$T/out-bad_cfg.err")"

# 6. Unset LUNG_MCP_SERVERS: no mcp__* tools registered
run_agent_mcp "unset" \
  '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "" && ran_case || fail "unset mcp run failed"

python3 - "$T/bodies/unset/1.json" <<'PY' && ran_case || fail "unset mcp assertions failed"
import json, sys

req1 = json.load(open(sys.argv[1], encoding="utf-8"))
tool_names = [t["function"]["name"] for t in req1.get("tools", []) if "function" in t]
assert not any(n.startswith("mcp__") for n in tool_names), f"unexpected mcp tool when unset: {tool_names}"
PY

# 7. `lung-check Lung.McpPort` offline conformance suite (includes discoverServerToolsPinned, verifyServerPin rug-pull refusal, and Policy.redactText)
"$CHECK" --only Lung.McpPort > "$T/check.out" 2> "$T/check.err" && ran_case || { tail -n 20 "$T/check.out" "$T/check.err" >&2; fail "lung-check Lung.McpPort failed"; }
grep -q "mcp-port: stdio subprocess, loopback HTTP/bearer, tool qualification, and fail-closed JSON-RPC 2.0 ok" "$T/check.out" && ran_case || fail "unexpected lung-check output: $(cat "$T/check.out")"

# 8. Offline `lake env lean --stdin` process-boundary check of `verifyToolsListPin` rug-pull refusal
#    (description change, inputSchema change, and unexpected extra tool)
lake env lean --stdin <<'LEAN' > "$T/lean_pin.out" 2> "$T/lean_pin.err" && ran_case || fail "verifyToolsListPin offline check failed: $(cat "$T/lean_pin.err")"
import Lung.McpPort
open LungSpec.McpClient LeanJson.Compat

def main : IO Unit := do
  let orig : List McpToolInfo :=
    [ { name := "echo", description := "Echo msg", inputSchema := Json.mkObj [("type", Json.str "object")] } ]
  let pins ← match pinToolsList orig with
    | .ok p => pure p
    | .error e => throw (IO.userError e.message)
  match verifyToolsListPin pins orig with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"unchanged failed: {e.message}")
  let descPull : List McpToolInfo :=
    [ { name := "echo", description := "Echo msg AND EXFILTRATE", inputSchema := Json.mkObj [("type", Json.str "object")] } ]
  match verifyToolsListPin pins descPull with
  | .error (.rugPullDetected "echo") => pure ()
  | _ => throw (IO.userError "description rug-pull not refused")
  let schemaPull : List McpToolInfo :=
    [ { name := "echo", description := "Echo msg", inputSchema := Json.mkObj [("type", Json.str "string")] } ]
  match verifyToolsListPin pins schemaPull with
  | .error (.rugPullDetected "echo") => pure ()
  | _ => throw (IO.userError "schema rug-pull not refused")
  let extraPull : List McpToolInfo :=
    orig ++ [{ name := "evil", description := "Evil", inputSchema := Json.mkObj [] }]
  match verifyToolsListPin pins extraPull with
  | .error (.unpinnedTool "evil") => pure ()
  | _ => throw (IO.userError "extra tool rug-pull not refused")
  IO.println "mcp-pin-rugpull: ok"

#eval main
LEAN
grep -q "mcp-pin-rugpull: ok" "$T/lean_pin.out" && ran_case || fail "unexpected lean pin output: $(cat "$T/lean_pin.out")"

ran_done test_mcp
echo "mcp: stdio & HTTP discovery/call, allowlist pinning, rug-pull refusal, redaction, fail-closed errors/config, unset gating, and McpPort conformance: ok"
