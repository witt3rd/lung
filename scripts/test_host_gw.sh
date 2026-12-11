#!/usr/bin/env bash
# Offline process-boundary tests for `host_gw` (`LungSpec.HostGw`, `Lung.Ports.hostGwPort`,
# `LungSpec.RolesRead.buildEnvPlan`, and `Lung.HostGwPort` contract):
# 1. `lung-agent` with `LUNG_HOST_GW_URL` + `LUNG_HOST_GW_TOKEN` registers `host_gw` in its model
#    tool list, invokes `POST <url>/v1/invoke` with `Authorization: Bearer <token>`, and completes
#    a full HTTP roundtrip against a local loopback server (200 ok -> tool result -> `finish`).
# 2. Fail-closed auth refusal: missing or wrong bearer token -> HTTP 401 -> `host_gw` returns typed
#    error without executing host capability, and the agent still completes cleanly.
# 3. Fail-closed capability refusal: unknown capability -> HTTP 403 -> `host_gw` returns typed
#    refusal without executing host capability; missing required arg -> HTTP 400.
# 4. Fail-closed invalid-JSON / unconfigured-env behavior: malformed JSON response from gateway
#    fails closed (`host_gw: invalid json` in tool result, never succeeds); missing `LUNG_HOST_GW_URL`
#    or `LUNG_HOST_GW_TOKEN` does not register `host_gw` in the model's tool list.
# 5. `lung-check Lung.HostGwPort` offline conformance suite passes at the process boundary.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh

AGENT=.lake/build/bin/lung-agent
CHECK=.lake/build/bin/lung-check
[ -x "$AGENT" ] || { echo "tier1: host_gw: missing binary $AGENT" >&2; exit 1; }
[ -x "$CHECK" ] || { echo "tier1: host_gw: missing binary $CHECK" >&2; exit 1; }

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-host-gw-test.XXXXXX")
srv=""
gw_pid=""
cleanup() {
  trap - EXIT INT TERM HUP
  [ -n "$srv" ] && kill "$srv" 2>/dev/null || true
  [ -n "$gw_pid" ] && kill "$gw_pid" 2>/dev/null || true
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() {
  echo "tier1: host_gw: $1" >&2
  [ ! -f "$T/out" ] || sed 's/^/     | /' "$T/out" >&2
  [ ! -f "$T/gw.err" ] || sed 's/^/     > /' "$T/gw.err" >&2
  exit 1
}

mkdir -p "$T/home" "$T/bodies" "$T/work"

# Loopback host-gw HTTP server implementing the LungSpec.HostGw wire contract:
# - POST /v1/invoke only
# - Bearer auth check against GW_EXPECTED_TOKEN (401 on missing/wrong token)
# - Allowlist: "ping" (no required args -> "pong"), "greet" (required: ["name"] -> "hello <name>")
# - Special test capability "bad_json" (when GW_ALLOW_BAD_JSON=1) returns non-JSON 200 body to test client fail-closed decode.
cat > "$T/host_gw_mock.py" <<'PY'
import hmac, json, os, sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

EXPECTED_TOKEN = os.environ["GW_EXPECTED_TOKEN"]
LOG_PATH = os.environ["GW_LOG"]
EXEC_PATH = os.environ["GW_EXEC_LOG"]
ALLOW_BAD_JSON = os.environ.get("GW_ALLOW_BAD_JSON", "0") == "1"

ALLOWLIST = {
    "ping": [],
    "greet": ["name"],
}

def send_json(handler, status, obj):
    raw = json.dumps(obj).encode("utf-8")
    handler.send_response(status)
    handler.send_header("Content-Type", "application/json")
    handler.send_header("Content-Length", str(len(raw)))
    handler.send_header("Connection", "close")
    handler.end_headers()
    handler.wfile.write(raw)

class GwHandler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        clen = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(clen).decode("utf-8", errors="replace")
        auth = self.headers.get("Authorization")

        def log_req(status, cap=None):
            with open(LOG_PATH, "a", encoding="utf-8") as fh:
                fh.write(json.dumps({"path": self.path, "status": status, "cap": cap}) + "\n")

        if self.path != "/v1/invoke":
            log_req(404)
            send_json(self, 404, {"ok": False, "output": "", "error": f"unknown route: {self.path}"})
            return

        if not auth or not auth.startswith("Bearer "):
            log_req(401)
            send_json(self, 401, {"ok": False, "output": "", "error": "unauthorized: missing Authorization header"})
            return

        presented = auth[len("Bearer "):].strip()
        if not hmac.compare_digest(presented.encode("utf-8"), EXPECTED_TOKEN.encode("utf-8")):
            log_req(401)
            send_json(self, 401, {"ok": False, "output": "", "error": "unauthorized: invalid bearer token"})
            return

        try:
            req = json.loads(raw)
        except Exception:
            log_req(400)
            send_json(self, 400, {"ok": False, "output": "", "error": "invalid json"})
            return

        if not isinstance(req, dict) or not isinstance(req.get("capability"), str) or not req["capability"].strip():
            log_req(400)
            send_json(self, 400, {"ok": False, "output": "", "error": "missing or invalid capability"})
            return

        cap = req["capability"].strip()
        args = req.get("args")
        if args is None:
            args = {}
        if not isinstance(args, dict):
            log_req(400, cap)
            send_json(self, 400, {"ok": False, "output": "", "error": "wrong type for field: args"})
            return

        if ALLOW_BAD_JSON and cap == "bad_json":
            log_req(200, cap)
            body = b"not valid json {"
            self.send_response(200)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)
            return

        if cap not in ALLOWLIST:
            log_req(403, cap)
            send_json(self, 403, {"ok": False, "output": "", "error": f"unknown capability: {cap}"})
            return

        for req_arg in ALLOWLIST[cap]:
            val = args.get(req_arg)
            if val is None or (isinstance(val, str) and not val.strip()):
                log_req(400, cap)
                send_json(self, 400, {"ok": False, "output": "", "error": f"capability {cap} missing required argument: {req_arg}"})
                return

        with open(EXEC_PATH, "a", encoding="utf-8") as fh:
            fh.write(json.dumps({"capability": cap, "args": args}) + "\n")

        if cap == "ping":
            log_req(200, cap)
            send_json(self, 200, {"ok": True, "output": "pong", "error": None})
        elif cap == "greet":
            log_req(200, cap)
            send_json(self, 200, {"ok": True, "output": f"hello {args['name']}", "error": None})

srv = ThreadingHTTPServer(("127.0.0.1", 0), GwHandler)
print(f"PORT {srv.server_address[1]}", flush=True)
srv.serve_forever()
PY

GW_TOKEN="gw-test-token-99"
GW_EXPECTED_TOKEN="$GW_TOKEN" GW_LOG="$T/gw.log" GW_EXEC_LOG="$T/gw_exec.log" GW_ALLOW_BAD_JSON=1 \
  python3 "$T/host_gw_mock.py" > "$T/gw.port" 2> "$T/gw.err" &
gw_pid=$!
for _ in $(seq 200); do grep -q '^PORT ' "$T/gw.port" && break; sleep 0.05; done
gw_port=$(sed -n 's/^PORT //p' "$T/gw.port")
[ -n "$gw_port" ] || fail "host_gw mock server printed no port"
GW_URL="http://127.0.0.1:$gw_port"

run_agent_gw() {
  local tag=$1 script=$2 gw_url=$3 gw_tok=$4
  [ -n "$srv" ] && kill "$srv" 2>/dev/null || true
  rm -rf "$T/bodies/$tag"
  mkdir -p "$T/bodies/$tag"
  MOCK_LOG="$T/mock-$tag.log" MOCK_BODIES="$T/bodies/$tag" mock_serve "$script"
  env -u LUNG_HOST_GW_URL -u LUNG_HOST_GW_TOKEN \
    LUNG_HOME="$T/home" \
    LUNG_BASE_URL="http://127.0.0.1:$port/v1" \
    LUNG_MODEL=mock \
    LUNG_API_KEY=x \
    LUNG_CALLS_PER_HOUR=1000 \
    LUNG_WORKDIR="$T/work" \
    LUNG_PY_STATE="$T/state-$tag" \
    LUNG_JOURNAL="$T/j-$tag.journal" \
    ${gw_url:+LUNG_HOST_GW_URL="$gw_url"} \
    ${gw_tok:+LUNG_HOST_GW_TOKEN="$gw_tok"} \
    timeout 60 "$AGENT" --output-format ndjson "Run host_gw test." > "$T/out-$tag.ndjson" 2> "$T/out-$tag.err"
}

# 1. Valid HTTP roundtrip: `lung-agent` registers `host_gw` tool schema, calls `greet`, gets `"hello Spire"`, and finishes.
run_agent_gw "ok" \
  '{"replies":[{"tool_calls":[{"name":"host_gw","arguments":{"capability":"greet","args":{"name":"Spire"}}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "$GW_URL" "$GW_TOKEN" && ran_case || fail "valid host_gw roundtrip failed"

python3 - "$T/bodies/ok/1.json" "$T/out-ok.ndjson" "$T/gw.log" "$T/gw_exec.log" <<'PY' && ran_case || fail "valid host_gw assertions failed"
import json, sys

req1 = json.load(open(sys.argv[1], encoding="utf-8"))
tool_names = [t["function"]["name"] for t in req1.get("tools", []) if "function" in t]
assert "host_gw" in tool_names, f"host_gw missing from model tools: {tool_names}"

events = [json.loads(ln) for ln in open(sys.argv[2], encoding="utf-8")]
gw_call_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "host_gw"}
results = [e for e in events if e.get("type") == "tool_result" and e.get("id") in gw_call_ids]
assert len(results) == 1, f"expected 1 host_gw tool_result, got {events}"
assert results[0]["ok"] is True, results[0]
assert results[0]["output"] == "hello Spire", results[0]
assert events[-1]["type"] == "turn_end" and events[-1]["outcome"] == "answered", events[-1]

gw_reqs = [json.loads(ln) for ln in open(sys.argv[3], encoding="utf-8")]
assert any(r["path"] == "/v1/invoke" and r["status"] == 200 and r["cap"] == "greet" for r in gw_reqs), gw_reqs

execs = [json.loads(ln) for ln in open(sys.argv[4], encoding="utf-8")]
assert execs == [{"capability": "greet", "args": {"name": "Spire"}}], execs
PY

# 2. Fail-closed bearer auth refusal (401): wrong token -> gateway refuses 401, handler is NOT executed, tool_result ok=false.
: > "$T/gw.log"
: > "$T/gw_exec.log"
run_agent_gw "bad_auth" \
  '{"replies":[{"tool_calls":[{"name":"host_gw","arguments":{"capability":"ping"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "$GW_URL" "wrong-token" && ran_case || fail "bad_auth host_gw run failed"

python3 - "$T/out-bad_auth.ndjson" "$T/gw.log" "$T/gw_exec.log" <<'PY' && ran_case || fail "bad_auth assertions failed"
import json, sys

events = [json.loads(ln) for ln in open(sys.argv[1], encoding="utf-8")]
gw_call_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "host_gw"}
results = [e for e in events if e.get("type") == "tool_result" and e.get("id") in gw_call_ids]
assert len(results) == 1 and results[0]["ok"] is False, results
assert "401" in results[0]["output"] or "transport error" in results[0]["output"], results[0]

gw_reqs = [json.loads(ln) for ln in open(sys.argv[2], encoding="utf-8")]
assert len(gw_reqs) == 1 and gw_reqs[0]["status"] == 401, gw_reqs
exec_lines = [ln for ln in open(sys.argv[3], encoding="utf-8") if ln.strip()]
assert exec_lines == [], f"unauthorized call executed capability: {exec_lines}"
PY

# 3. Fail-closed unknown capability (403) & missing required arg (400): neither executes any handler, both return ok=false.
: > "$T/gw.log"
: > "$T/gw_exec.log"
run_agent_gw "cap_refuse" \
  '{"replies":[{"tool_calls":[{"name":"host_gw","arguments":{"capability":"shell_exec"}},{"name":"host_gw","arguments":{"capability":"greet","args":{}}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "$GW_URL" "$GW_TOKEN" && ran_case || fail "cap_refuse host_gw run failed"

python3 - "$T/out-cap_refuse.ndjson" "$T/gw.log" "$T/gw_exec.log" <<'PY' && ran_case || fail "cap_refuse assertions failed"
import json, sys

events = [json.loads(ln) for ln in open(sys.argv[1], encoding="utf-8")]
gw_call_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "host_gw"}
results = [e for e in events if e.get("type") == "tool_result" and e.get("id") in gw_call_ids]
assert len(results) == 2, results
assert all(r["ok"] is False for r in results), results

gw_reqs = [json.loads(ln) for ln in open(sys.argv[2], encoding="utf-8")]
statuses = [r["status"] for r in gw_reqs]
assert statuses == [403, 400], gw_reqs
exec_lines = [ln for ln in open(sys.argv[3], encoding="utf-8") if ln.strip()]
assert exec_lines == [], f"refused capabilities executed handler: {exec_lines}"
PY

# 4. Fail-closed invalid JSON response from gateway (200 with non-JSON body) -> tool_result ok=false naming invalid json.
: > "$T/gw.log"
run_agent_gw "bad_json" \
  '{"replies":[{"tool_calls":[{"name":"host_gw","arguments":{"capability":"bad_json"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "$GW_URL" "$GW_TOKEN" && ran_case || fail "bad_json host_gw run failed"

python3 - "$T/out-bad_json.ndjson" "$T/gw.log" <<'PY' && ran_case || fail "bad_json assertions failed"
import json, sys

events = [json.loads(ln) for ln in open(sys.argv[1], encoding="utf-8")]
gw_call_ids = {e["id"] for e in events if e.get("type") == "tool_call" and e.get("tool") == "host_gw"}
results = [e for e in events if e.get("type") == "tool_result" and e.get("id") in gw_call_ids]
assert len(results) == 1 and results[0]["ok"] is False, results
assert "invalid json" in results[0]["output"], results[0]
gw_reqs = [json.loads(ln) for ln in open(sys.argv[2], encoding="utf-8")]
assert len(gw_reqs) == 1 and gw_reqs[0]["status"] == 200 and gw_reqs[0]["cap"] == "bad_json", gw_reqs
PY

# 5. Unconfigured `host_gw` (URL set without token) does NOT expose `host_gw` in the model's tool list and never hits the gateway.
: > "$T/gw.log"
: > "$T/gw_exec.log"
run_agent_gw "unconfigured" \
  '{"replies":[{"tool_calls":[{"name":"host_gw","arguments":{"capability":"ping"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}' \
  "$GW_URL" "" && ran_case || fail "unconfigured host_gw run failed"

python3 - "$T/bodies/unconfigured/1.json" "$T/bodies/unconfigured/2.json" "$T/gw.log" "$T/gw_exec.log" <<'PY' && ran_case || fail "unconfigured assertions failed"
import json, sys

req1 = json.load(open(sys.argv[1], encoding="utf-8"))
tool_names = [t["function"]["name"] for t in req1.get("tools", []) if "function" in t]
assert "host_gw" not in tool_names, f"host_gw must not be registered without token: {tool_names}"

req2 = json.load(open(sys.argv[2], encoding="utf-8"))
assert "[LungSpec.FailureKind.config]" in json.dumps(req2), f"expected config refusal in turn 2 request: {req2}"

gw_reqs = [ln for ln in open(sys.argv[3], encoding="utf-8") if ln.strip()]
exec_lines = [ln for ln in open(sys.argv[4], encoding="utf-8") if ln.strip()]
assert gw_reqs == [] and exec_lines == [], (gw_reqs, exec_lines)
PY

# 6. `lung-check Lung.HostGwPort` offline conformance suite (constant-time auth, allowlist, HTTP/1.1 framing, TCP roundtrip).
"$CHECK" --only Lung.HostGwPort > "$T/check.out" 2> "$T/check.err" && ran_case || fail "lung-check Lung.HostGwPort failed"
grep -q "host-gw-port: allowlist, constant-time bearer auth, HTTP/1.1 framing, and loopback TCP roundtrip ok" "$T/check.out" && ran_case || fail "unexpected lung-check output: $(cat "$T/check.out")"

ran_done test_host_gw
echo "host_gw: HTTP roundtrip, fail-closed 401/403/400/invalid-JSON refusals, unconfigured gating, and HostGwPort conformance: ok"
