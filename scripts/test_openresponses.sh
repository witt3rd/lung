#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. .land/tool/lib/ran.sh

T=$(mktemp -d)
trap 'kill "${srv:-}" 2>/dev/null || true; rm -rf "$T"' EXIT

python3 - "$T" <<'PY' &
import http.server, json, sys, os

T = sys.argv[1]
state = {"calls": 0}

class H(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def log_message(self, *a): pass
    def do_POST(self):
        n = int(self.headers.get("Content-Length", 0))
        raw = self.rfile.read(n).decode()
        req = json.loads(raw)
        open(os.path.join(T, "requests.jsonl"), "a").write(json.dumps({"path": self.path, "req": req}) + "\n")
        assert self.path == "/v1/responses", f"expected /v1/responses, got {self.path}"
        assert "input" in req and "messages" not in req, f"expected OpenResponses input, got {list(req.keys())}"
        state["calls"] += 1

        mode_path = os.path.join(T, 'mode')
        mode = None
        if os.path.exists(mode_path):
            with open(mode_path) as f: mode = f.read().strip()
        split = state['calls'] == 1 or mode == 'truncated_chunk'
        self.send_response(200)
        if split: self.send_header('Transfer-Encoding', 'chunked')
        self.send_header("Content-Type", "text/event-stream")
        self.send_header("Connection", "close")
        self.end_headers()
        def send(ev, data):
            prefix = f"event: {ev}\nda".encode()
            suffix = f"ta: {json.dumps(data)}\n\n".encode()
            if split:
                # No contiguous data: marker on the wire. Only decoded events can renew the deadline.
                import time
                self.wfile.write(f'{len(prefix):x}\r\n'.encode() + prefix + b'\r\n')
                # One HTTP chunk across separate reads, including a split JSON payload.
                if mode == 'truncated_chunk' and ev == 'response.completed':
                    # Even a complete terminal SSE event cannot excuse missing HTTP bytes.
                    self.wfile.write(f'{len(suffix)+1:x}\r\n'.encode() + suffix)
                    return
                mid = len(suffix) // 2
                self.wfile.write(f'{len(suffix):x}\r\n'.encode() + suffix[:mid])
                self.wfile.flush()
                if mode is None: time.sleep(0.5)
                self.wfile.write(suffix[mid:] + b'\r\n')
            else:
                self.wfile.write(prefix + suffix)
            self.wfile.flush()

        send("acme:trace_event", {"type": "acme:trace_event", "sequence_number": 1, "phase": "route"})
        if mode is not None:
            item = dict(type='function_call', id='fc_probe', call_id='call_probe', name='python',
                        arguments='', status='in_progress')
            if any(i.get('type') == 'function_call_output' for i in req['input']):
                item.update(id='fc_end', call_id='call_end', name='finish')
            args = json.dumps({'code': 'open("marker", "a").write("x")'} if item['name'] == 'python' else {'outcome':'done'})
            def emit(kind, seq, **fields):
                send(kind, dict(type=kind, sequence_number=seq, **fields))
            emit('response.output_item.added', 2, output_index=0, item=item)
            emit('response.function_call_arguments.done', 3, item_id=item['id'], arguments=args)
            if mode == 'partial': return
            item.update(arguments=args, status='completed')
            emit('response.output_item.done', 4, output_index=0, item=item)
            if mode == 'disconnect': return
            if mode == 'malformed': self.wfile.write(b'data: {invalid}\n\n')
            status = 'incomplete' if mode == 'incomplete' else 'completed'
            emit('response.' + status, 5, response=dict(status=status, output=[item], model='mock-or'))
            return
        if state["calls"] == 1:
            send("response.output_item.added", {
                "type": "response.output_item.added", "sequence_number": 2, "output_index": 0,
                "item": {"id": "fc_1", "type": "function_call", "call_id": "call_fin_1", "name": "finish", "arguments": "", "status": "in_progress"}
            })
            send("response.function_call_arguments.delta", {
                "type": "response.function_call_arguments.delta", "sequence_number": 3, "item_id": "fc_1", "delta": "{\"outcome\":\"done\""
            })
            send("response.function_call_arguments.done", {
                "type": "response.function_call_arguments.done", "sequence_number": 4, "item_id": "fc_1", "arguments": "{\"outcome\":\"done\"}"
            })
            send("response.output_item.done", {
                "type": "response.output_item.done", "sequence_number": 5, "output_index": 0,
                "item": {"id": "fc_1", "type": "function_call", "call_id": "call_fin_1", "name": "finish", "arguments": "{\"outcome\":\"done\"}", "status": "completed"}
            })
            send("response.completed", {
                "type": "response.completed", "sequence_number": 6,
                "response": {"id": "resp_sse_1", "object": "response", "status": "completed", "model": "mock-or",
                             "usage": {"input_tokens": 30, "output_tokens": 8, "input_tokens_details": {"cached_tokens": 12}}}
            })
            if split: self.wfile.write(b'0\r\n\r\n')
        else:
            send("response.output_text.delta", {"type": "response.output_text.delta", "sequence_number": 2, "delta": "All "})
            send("response.output_text.delta", {"type": "response.output_text.delta", "sequence_number": 3, "delta": "done."})
            send("response.completed", {
                "type": "response.completed", "sequence_number": 4,
                "response": {"id": "resp_sse_2", "object": "response", "status": "completed", "model": "mock-or",
                             "usage": {"input_tokens": 40, "output_tokens": 4}}
            })

srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
open(os.path.join(T, "port"), "w").write(str(srv.server_address[1]))
srv.serve_forever()
PY
srv=$!

for _ in $(seq 1 50); do [ -s "$T/port" ] && break; sleep 0.1; done
port=$(cat "$T/port")

# Case 1: Streaming SSE OpenResponses with LUNG_API_STYLE=responses + function_call + no [DONE] + extension event
if ! env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_STYLE=responses \
  LUNG_WINDOW=100000 LUNG_MODEL=mock-or LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" \
  LUNG_TIMEOUT_MS=2000 LUNG_JOURNAL="$T/j1" timeout 30 .lake/build/bin/lung-agent "Say hi." > "$T/out1" 2>&1; then
  echo "FAIL case 1 exit != 0:"
  cat "$T/out1"
  exit 1
fi
grep -q "report from agent: \[done\]" "$T/out1" && ran_case || { echo "FAIL case 1 output:"; cat "$T/out1"; exit 1; }

# Case 2: URL ending directly in /v1/responses (no LUNG_API_STYLE needed)
if ! env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1/responses" \
  LUNG_WINDOW=100000 LUNG_MODEL=mock-or LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" \
  LUNG_JOURNAL="$T/j2" LUNG_REPLY_ENDS_ROUND=1 timeout 30 .lake/build/bin/lung-agent "Reply directly." > "$T/out2" 2>&1; then
  echo "FAIL case 2 exit != 0:"
  cat "$T/out2"
  exit 1
fi
grep -q "All done\." "$T/out2" && ran_case || { echo "FAIL case 2 output:"; cat "$T/out2"; exit 1; }

# Observe the actual tool effect, including a successful control on the same fixture.
for mode in partial disconnect incomplete malformed truncated_chunk complete; do
  echo "$mode" > "$T/mode"
  rc=0
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1/responses" \
    LUNG_WINDOW=100000 LUNG_MODEL=mock-or LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state-$mode" LUNG_JOURNAL="$T/j-$mode" \
    timeout 30 .lake/build/bin/lung-agent "Probe $mode" > "$T/out" 2>&1 || rc=$?
  if [ "$mode" = complete ]; then
    [ "$rc" = 0 ] && [ "$(cat "$T/marker")" = x ] || { cat "$T/out"; exit 1; }
  else
    [ "$rc" = 0 ] && grep -Fq '[blocked(runFailed)' "$T/out" && [ ! -e "$T/marker" ] || { echo "$mode: $rc"; tail "$T/out"; exit 1; }
  fi
  ran_case
done

# Case 3: Verify requests hit /v1/responses with OpenResponses schema (`input` + flattened `tools`)
python3 - "$T/requests.jsonl" <<'PY'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
assert len(rows) >= 2, rows
for r in rows:
    assert r["path"] == "/v1/responses", r["path"]
    assert "input" in r["req"] and "messages" not in r["req"], r["req"].keys()
    for t in r["req"].get("tools", []):
        assert t["type"] == "function" and "name" in t and "function" not in t, t
PY
ran_case
ran_done test_openresponses
echo "openresponses: streaming SSE (no [DONE], extension event ignored, function_call), direct /v1/responses URL, and flattened tool schema: ok"
