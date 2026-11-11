#!/usr/bin/env python3
"""A mock of the decision endpoint (POST .../decisions) for offline tests: no network, no spend, no paid call.

  scripts/mock-decisions.py PORT SCRIPT_JSON

PORT 0 binds a free port and prints `PORT <n>` on stdout (flushed) once the socket is listening, so a test reads the port and
knows the server is ready: no fixed port and no sleep (scripts/mock-serve.sh does the same for the chat mock).

SCRIPT_JSON is the list of scripted replies, served in order; the last one repeats:
  {"replies": [REPLY, ...]}
A REPLY is one of
  {"status": 200, "body": "<the reply body, verbatim>"}       the reply as it is (200 by default)
  {"status": 500, "body": "..."}                              an HTTP status (a provider failure)
  {"delay_ms": N, "body": "..."}                              wait N ms, then answer (a connection that never answers)
  {"drop": true}                                              close the connection with no answer at all
so the same server plays a good answer, an HTTP 500, a body that is not JSON, an answer with an extra or a missing name, a
wrong type, a probability above 1 or a negative one, a stalled connection and a dropped one.

Every request's body is appended to $MOCK_DECISIONS_LOG (default: none) as one line: its length and the names it asked
about, so a test can check WHAT was asked (the set's questions, the state) without reading the reply.

A script may also answer the two questions a money checkpoint asks (`LungSpec.SpendQuestions`: `progress` and
`success`), which is what the money tests need:

  {"answers": [{"progress": P, "success": S}, ...]}    one entry per call, in order; the last entry repeats

P and S are probabilities (a JSON number, 0 to 1) for that call's `progress` and `success` questions. With "answers",
the reply is built by the mock as `{"answers": {"progress": {"type":"noul","noul":P}, "success": {"type":"noul","noul":S}}}`
for exactly the questions the request asked (a name the script does not carry is left out, which the wire refuses: that is
the "judge did not answer" case, a `failed` judgement). "status" and "drop" still apply, so a scripted entry can fail.

This is a mock of a PROVIDER, not of our code: it decides nothing. The reading of a reply is LungSpec.JudgeWire.decode.
"""
import json, os, sys, time
from http.server import BaseHTTPRequestHandler, HTTPServer

script = json.loads(sys.argv[2]) if len(sys.argv) > 2 else {"replies": []}
replies = script.get("replies") or [{"body": "{}"}]
LOG = os.environ.get("MOCK_DECISIONS_LOG", os.devnull)
state = {"i": 0, "n": 0}


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def do_POST(self):
        n = int(self.headers.get("Content-Length", 0) or 0)
        raw = self.rfile.read(n).decode("utf-8", "replace")
        state["n"] += 1
        asked = []
        try:
            j = json.loads(raw)
            qs = j.get("questions")
            if isinstance(qs, dict):
                asked = sorted(qs.keys())
            state_field = j.get("state")
            state_keys = sorted(state_field.keys()) if isinstance(state_field, dict) else []
            model = j.get("model")
        except ValueError:
            model, state_keys = None, []
        open(LOG, "a").write(json.dumps({"n": state["n"], "len": len(raw), "model": model,
                                         "questions": asked, "state_keys": state_keys,
                                         "auth": self.headers.get("Authorization", "")}) + "\n")
        idx = min(state["i"], len(replies) - 1)
        state["i"] += 1
        r = replies[idx]
        if "answers" in script and "body" not in r:
            # a money checkpoint's two questions, answered from the script (`LungSpec.SpendQuestions`)
            ans = script["answers"]
            a = ans[min(state["i"] - 1, len(ans) - 1)]
            body_obj = {"answers": {k: {"type": "noul", "noul": v} for k, v in a.items() if k in asked}}
            r = {**r, "body": json.dumps(body_obj)}
        time.sleep(r.get("delay_ms", 0) / 1000.0)
        if r.get("drop"):
            self.close_connection = True
            return
        body = r.get("body", "").encode()
        self.send_response(r.get("status", 200))
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    srv = HTTPServer(("127.0.0.1", port), H)
    print(f"PORT {srv.server_address[1]}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()
