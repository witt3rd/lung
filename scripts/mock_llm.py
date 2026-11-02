#!/usr/bin/env python3
"""A mock OpenAI-compatible model for offline tests: no network, no spend.

  scripts/mock_llm.py PORT SCRIPT_JSON

SCRIPT_JSON: {"overflow_over_chars": N, "replies": ["text", ...]}
  - a request whose body is longer than N characters is refused with a provider-style context-overflow error (HTTP 400);
  - otherwise the next scripted reply is returned (the last one repeats).
Every request is appended as one line to $MOCK_LOG (default /tmp/mock_llm.log): its body length and whether it overflowed.
"""
import json, os, sys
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
        replies = script["replies"]
        text = replies[min(state["i"], len(replies) - 1)]; state["i"] += 1
        open(LOG, "a").write(f"{len(raw)} ok\n")
        out = json.dumps({"choices": [{"message": {"role": "assistant", "content": text}}],
                          "usage": {"prompt_tokens": len(raw)//3, "completion_tokens": 5, "total_tokens": len(raw)//3 + 5}}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(out)

HTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
