#!/usr/bin/env python3
"""A mock OpenAI-compatible model for offline tests: no network, no spend.

  scripts/mock_llm.py PORT SCRIPT_JSON

PORT 0 lets the kernel pick; the port actually bound is written to $MOCK_PORT_FILE (if set) once the socket is listening, so a test waits for that
file instead of sleeping (scripts/mock_lib.sh).

SCRIPT_JSON: {"overflow_over_chars": N, "replies": ["text", ...]}
  - a request whose body is longer than N characters is refused with a provider-style context-overflow error (HTTP 400);
  - otherwise the next scripted reply is returned (the last one repeats).
Every request is appended as one line to $MOCK_LOG (default /tmp/mock_llm.log): its body length and whether it overflowed.
"""
import json, os, sys, time
from http.server import BaseHTTPRequestHandler, HTTPServer

script = json.loads(sys.argv[2])
state = {"i": 0}
LOG = os.environ.get("MOCK_LOG", "/tmp/mock_llm.log")

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        body = json.dumps({"data": [{"id": "mock", "context_length": 1000000}]}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(body)
    def do_POST(self):
        n = int(self.headers.get("Content-Length", 0))
        raw = self.rfile.read(n).decode()
        over = script.get("overflow_over_chars")
        if over and len(raw) > over:
            open(LOG, "a").write(f"{len(raw)} overflow\n")
            err = json.dumps({"error": {"message": f"prompt token count of {len(raw)//3} exceeds the limit of {over//3}"}}).encode()
            self.send_response(400); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(err); return
        time.sleep(script.get("delay_ms", 0) / 1000)      # model latency (so asynchronous members can report in between)
        replies = script["replies"]
        idx = min(state["i"], len(replies) - 1)
        text = replies[idx]; state["i"] += 1
        frs = script.get("finish_reasons", [])
        fr = frs[idx] if idx < len(frs) else script.get("finish_reason", "stop")
        calls = None
        if isinstance(text, dict) and "tool_calls" in text:
            calls = [{"id": f"call_{state['i']}_{k}", "type": "function",
                      "function": {"name": c["name"], "arguments": json.dumps(c.get("arguments", {}))}}
                     for k, c in enumerate(text["tool_calls"])]
            text = ""
        elif isinstance(text, dict): text = text["repeat"] * text["times"]     # a long reply without a long command line
        open(LOG, "a").write(f"{len(raw)} ok\n")
        if '"stream":true' in raw:
            # server-sent events: the reply in small deltas, then usage, then [DONE]; no content-length (read to close)
            self.send_response(200); self.send_header("Content-Type", "text/event-stream"); self.send_header("Connection", "close"); self.end_headers()
            piece = script.get("delta_chars", 3)
            if calls:
                for k, c in enumerate(calls):
                    first = {"index": k, "id": c["id"], "type": "function", "function": {"name": c["function"]["name"], "arguments": ""}}
                    self.wfile.write(("data: " + json.dumps({"model": script.get("served_model", "mock"), "choices": [{"delta": {"tool_calls": [first]}}]}) + "\n\n").encode())
                    a = c["function"]["arguments"]
                    for i in range(0, len(a), 7):
                        part = {"index": k, "function": {"arguments": a[i:i+7]}}
                        self.wfile.write(("data: " + json.dumps({"choices": [{"delta": {"tool_calls": [part]}}]}) + "\n\n").encode())
            for i in range(0, len(text), piece):
                self.wfile.write(("data: " + json.dumps({"model": script.get("served_model", "mock"), "choices": [{"delta": {"content": text[i:i+piece]}}]}) + "\n\n").encode())
            self.wfile.write(("data: " + json.dumps({"choices": [{"delta": {}, "finish_reason": fr}]}) + "\n\n").encode())
            self.wfile.write(("data: " + json.dumps({"choices": [], "usage": {"prompt_tokens": len(raw)//3, "completion_tokens": len(text)//3, "total_tokens": len(raw)//3 + len(text)//3}}) + "\n\n").encode())
            self.wfile.write(b"data: [DONE]\n\n"); return
        msg = {"role": "assistant", "content": text or None}
        if calls: msg["tool_calls"] = calls
        out = json.dumps({"model": script.get("served_model", "mock"), "choices": [{"message": msg}],
                          "usage": {"prompt_tokens": len(raw)//3, "completion_tokens": 5, "total_tokens": len(raw)//3 + 5}}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(out)

server = HTTPServer(("127.0.0.1", int(sys.argv[1])), H)      # bound and listening from here on: connections queue until serve_forever
pf = os.environ.get("MOCK_PORT_FILE")
if pf:
    open(pf + ".tmp", "w").write(str(server.server_address[1])); os.replace(pf + ".tmp", pf)
server.serve_forever()
