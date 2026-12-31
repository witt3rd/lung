#!/usr/bin/env python3
"""A mock OpenAI-compatible model for offline tests: no network, no spend.

  scripts/mock_llm.py PORT SCRIPT_JSON

PORT 0 binds a free port and prints `PORT <n>` on stdout (flushed) once the socket is listening, so a test can read the port and
know the server is ready, with no fixed port and no sleep.

SCRIPT_JSON: {"overflow_over_chars": N, "replies": ["text", ...]}
  - a request whose body is longer than N characters is refused with a provider-style context-overflow error (HTTP 400);
  - otherwise the next scripted reply is returned (the last one repeats).
  - "delays_ms": [N, ...]: the same, per reply by its place in the script (a place past the list takes "delay_ms"); each request takes its place when it arrives, so a request abandoned by the client does not hold the next one.
  - "delay_ms": N: wait N ms before answering (a route that never answers: a delay longer than the test); "pace_ms": N: wait N ms between the streamed pieces of the answer.
  - "provider": "NAME": the answer names this backend (`"provider":"NAME"`, as OpenRouter does in every chunk); absent, it names none.
  - "refuse": {"status": N, "message": "TEXT"}: the provider refuses EVERY request with that HTTP status and that error message (402 quota, 401 auth): no reply is served.
  - "by_model": {"<model id>": {"replies": [...], ...}, ...}: a request whose "model" names an entry is answered from that entry (its own
    reply order and settings; keys it omits fall back to the top level); any other model gets the top-level replies. One server can thus
    play several roles, each lung-agent process picking its script through its LUNG_MODEL_<KIND>.
  - "no_usage": true: the reply carries no `usage` object at all (neither a cost nor a token count), which is the "cannot be
    priced at all" case.
  - "cost": N (or "costs": [N, ...], one per reply): the cost the provider REPORTS for the call, as `usage.cost` (decision 0032: the
    accounting is the number the provider wrote). Absent, the reply reports no cost at all (never `0`), which is what a provider that
    prices nothing says; a script that names a cost writes it in both the plain and the streamed answer.
  - "decisions": {...}: the decisions endpoint (`POST /api/alpha/decisions`, the typed-answers API the orchestrator's Judge and its shadow ask), served from this one script:
      "call_progress": P       the question `call_progress` (a silent model call: is it still making progress?, `LungSpec.CallProgress`) is answered with the probability P (default 0.5);
      "progress": P            the Judge's question `progress` is answered with the probability P (default 0.5); a request that does not ask `progress` gets no such answer;
      "shadow": {...}          what a request that asks `converging` and `cause` (the shadow) gets: "mode": "ok" (default: the scripted "answers", else the measured sample), "malformed" (a body that is not the wire's shapes: the
                               `converging` answer is a string), "timeout" (wait "delay_ms", default 5000, before answering: a connection that stops answering), "status" (an HTTP error, "status": N, default 500);
                               "answers": the `answers` object verbatim (`mode` ok); "model": the snapshot named; "cost": the `usage.cost`.
    Every decisions request appends `decisions asked=<the question names, sorted, comma-joined>` to $MOCK_LOG, so a test can count the calls of each kind (and see that a shadow that is OFF made none).
"memory": {...}: the memory provider (`lung-memory/1`, `POST .../memory`: the body is the wire's request, `{"op":"recall"|"search"|"retain"|"doc_get"|"doc_put"|"doc_list"|"doc_history","banks":[...],...}`), served from this one script and BEFORE any model logic (it never counts as a model call, never writes $MOCK_BODIES):
      "records": [{"bank","id","text","source","date"}, ...]   what it holds; a recall or a search answers those of the banks asked, `empty` when there are none; "foreign": true answers every bank's records whatever was asked (a provider that leaks another scope);
      "docs": [{"bank","path","version","content","updated_at","author"}, ...]   initial versioned documents for `doc_get`/`doc_put`/`doc_list`/`doc_history` (`doc_put` increments version and enforces `expected_version` conflicts; `foreign` returns a doc from another bank);
      "retention": "attested"|"unattested" (default attested); "token": T   the bearer it REQUIRES (any other is refused 401); "mode": "garbage" (a body that is not JSON) or "status" (HTTP "status": N, default 503);
      "retain_mode": the same two modes, for a retain only (a recall is served); "unknown_banks": [b, ...]   a recall or a retain naming one of them is answered `{"status":"unavailable","reason":"scope","detail":"unknown bank: <b>"}` (the real provider's words for a bank that does not exist); "refuse_duplicate_text": true   a retain whose text is already held under ANOTHER source of the bank is refused with HTTP 409 and holds nothing (the real provider's rule);
      a retain is held by (bank, source), as the provider holds it: the same key replaces, a new key is added, and the answer is `{"status":"retained","id":"n<k>"}` (the id is the same for a repeated key).
    Every request appends `memory <op> <banks, comma-joined>` to $MOCK_LOG (a retain names its one bank), so a test can count the provider's calls apart from the model's; a retain also appends `held <bank> <source> <n>` (n = how many times that key was written),
    and `$MOCK_HELD`, when set, names a file rewritten with the whole held set, one `<bank> <source> <n> <text as JSON>` line each, so a test can read what the provider ended up holding.
"ingest": {"status": N, "body": "TEXT"}: what `PUT` answers (the edge ingest of `lung-queue fleet-publish`); with $MOCK_REQUIRE_KEY a PUT without that bearer is answered 401.
If $MOCK_BODIES names a directory, each request body is also written there as <n>.json (n from 1), so a test can read what the model was shown.
Every request is appended as one line to $MOCK_LOG (default: none, os.devnull): its body length and whether it overflowed
(with by_model, ` model=<id>` is appended). The line is written when the reply is sent; if $MOCK_ARRIVE names a file, a line is appended to it
as each request ARRIVES, before the scripted delay, so a test can wait until a model call is in flight (scripts/mock-serve.sh, mock_wait_arrivals).
"""
import json, os, sys, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# Close the race if the launching shell exited before setpriv armed PDEATHSIG.
if len(sys.argv) == 4 and os.getppid() != int(sys.argv[3]):
    sys.exit("mock server lost its launching shell")

top = json.loads(sys.argv[2])
states = {}           # per script (the model id, or None for the top level): its own reply counter
LOG = os.environ.get("MOCK_LOG", os.devnull)   # no fixed shared default: a test that wants the log names it
ARRIVE = os.environ.get("MOCK_ARRIVE")
REQUIRE_KEY = os.environ.get("MOCK_REQUIRE_KEY")   # a credential the provider REQUIRES (`Authorization: Bearer <it>`): any other request is refused 401 as the real provider does, so a test can see a run that sent no key
BODIES = os.environ.get("MOCK_BODIES")      # a directory: each request body is saved as N.json (N counts from 1), so a test can compare what two runs SENT, byte for byte
posts = {"n": 0}
HELD = os.environ.get("MOCK_HELD")           # a file rewritten with what the memory provider holds after each retain (see "memory" above)
kept = {}                                  # the memory provider's notes by (bank, source)
docs_store = {}                            # the memory provider's versioned docs by (bank, path) -> list of {bank,path,version,content,updated_at,author,reason}

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        body = json.dumps({"data": [{"id": "mock", "context_length": 1000000}]}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(body)
    def do_PUT(self):
        # the console's edge ingest (`lung-queue fleet-publish`): one authenticated PUT of a snapshot. "ingest": {"status": N, "body": "TEXT"} is the answer (default 200 and `{}`); a wrong or absent bearer is refused 401 (MOCK_REQUIRE_KEY).
        # Every request appends `ingest <body length> <answer status>` to $MOCK_LOG and is saved under $MOCK_BODIES like a POST (the token is never written anywhere).
        n = int(self.headers.get("Content-Length", 0))
        raw = self.rfile.read(n).decode()
        if BODIES:
            posts["n"] += 1; os.makedirs(BODIES, exist_ok=True); open(os.path.join(BODIES, f"{posts['n']}.json"), "w").write(raw)
        ing = top.get("ingest", {})
        status, text = ing.get("status", 200), ing.get("body", "{}")
        if REQUIRE_KEY and self.headers.get("Authorization") != f"Bearer {REQUIRE_KEY}": status, text = 401, '{"error":"unauthorized"}'
        open(LOG, "a").write(f"ingest {len(raw)} {status}\n")
        out = text.encode()
        self.send_response(status); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(out))); self.end_headers(); self.wfile.write(out)
    def decisions(self, raw):
        dec = top.get("decisions", {})
        try: asked = sorted(json.loads(raw).get("questions", {}).keys())
        except (ValueError, AttributeError): asked = []
        open(LOG, "a").write(f"decisions asked={','.join(asked)}\n")
        status, usage = 200, {"input_tokens": 366, "output_tokens": 63}
        if "call_progress" in asked:
            out = {"id": "gen-call-progress", "model": "mock-judge", "answers": {"call_progress": {"type": "noul", "noul": dec.get("call_progress", 0.5)}}, "usage": usage}
        elif "progress" in asked:
            out = {"id": "gen-judge", "model": "mock-judge", "answers": {"progress": {"type": "noul", "noul": dec.get("progress", 0.5)}}, "usage": usage}
        else:
            sh = dec.get("shadow", {})
            mode = sh.get("mode", "ok")
            if mode == "timeout": time.sleep(sh.get("delay_ms", 5000) / 1000)
            answers = sh.get("answers", {"converging": {"type": "noul", "noul": 0.33},
                "cause": {"type": "choice", "choice": "environment_or_load", "probabilities": {"the_change": 0.08, "environment_or_load": 0.89, "unclear": 0.03}, "confidence": 0.83}})
            if mode == "malformed": answers = {"converging": "high", "cause": {"type": "choice"}}
            if mode == "status": status = sh.get("status", 500)
            out = {"id": "gen-shadow", "model": sh.get("model", "typesafe/jev-1.14-mock"), "provider": "TypeSafe", "answers": answers,
                   "usage": {**usage, "cost": sh.get("cost", 0.0000163)}}
        body = json.dumps(out if status == 200 else {"error": {"message": "mock refusal", "code": status}}).encode()
        try:
            self.send_response(status); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
        except OSError: pass
    def memory(self, raw):
        mem = top["memory"]
        try: req = json.loads(raw)
        except ValueError: req = {}
        if not docs_store and mem.get("docs"):
            for d in mem["docs"]:
                k = (d["bank"], d["path"])
                docs_store.setdefault(k, []).append({
                    "bank": d["bank"], "path": d["path"], "version": d.get("version", 1),
                    "content": d.get("content", ""), "updated_at": d.get("updated_at", "2026-12-01"),
                    "author": d.get("author", ""), "reason": d.get("reason", ""),
                })
        path_op = {
            "/lookup": "recall",
            "/retain": "retain",
            "/docs/get": "doc_get",
            "/docs/put": "doc_put",
            "/docs/list": "doc_list",
            "/docs/history": "doc_history",
            "/epochs/put": "epoch_put",
            "/epochs/get": "epoch_get",
            "/ghost-probe": "ghost_probe",
        }
        inferred = next((v for k, v in path_op.items() if self.path.endswith(k)), "?")
        op = req.get("op", inferred)
        if op == "recall" and self.path.endswith("/lookup") and "questions" in req and "task" not in req:
            op = "search"
        banks = req.get("banks", [])
        if not isinstance(banks, list) or not banks:
            banks = [req.get("bank", "")] if req.get("bank") else []
        open(LOG, "a").write(f"memory {op} {','.join(banks)}\n")
        if mem.get("capture_policy"):
            with open(LOG + ".policy", "a") as stream:
                print(json.dumps([self.path, req.get("require_zdr", False)]), file=stream)
        status, out = 200, ""
        att = mem.get("retention", "attested")
        mode = mem.get("retain_mode") if op in ("retain", "doc_put") and mem.get("retain_mode") else mem.get("mode")
        if mem.get("token") and self.headers.get("Authorization") != f"Bearer {mem['token']}": status, out = 401, json.dumps({"error": "unauthorized"})
        elif mode == "status": status, out = mem.get("status", 503), json.dumps(mem.get("refusal", {"error": "mock provider refusal"}))
        elif mode == "garbage": out = "this is not json"
        elif self.path in mem.get("native_replies", {}): out = json.dumps(mem["native_replies"][self.path])
        elif any(b in mem.get("unknown_banks", []) for b in banks): out = json.dumps({"status": "unavailable", "reason": "scope", "detail": "unknown bank: " + next(b for b in banks if b in mem["unknown_banks"]), "retention": att})
        elif op == "retain" and mem.get("refuse_duplicate_text") and any(b == req.get("bank", "") and s != req.get("source", "") and v["text"] == req.get("text", req.get("content", "")) for (b, s), v in kept.items()):
            status, out = 409, json.dumps({"error": "the same content is already stored under another source"})
        elif op == "retain":
            k = (req.get("bank", ""), req.get("source", ""))
            n = kept.setdefault(k, {"id": f"n{len(kept)}", "writes": 0, "text": ""})
            n["writes"] += 1; n["text"] = req.get("text", req.get("content", ""))
            open(LOG, "a").write(f"held {k[0]} {k[1]} {n['writes']}\n")
            if HELD: open(HELD, "w").write("".join(f"{b} {s} {v['writes']} {json.dumps(v['text'])}\n" for (b, s), v in kept.items()))
            out = json.dumps({"status": "retained", "id": n["id"], "retention": att})
        elif op == "doc_get":
            b, p, ver = req.get("bank", ""), req.get("path", req.get("source", "")), req.get("version", req.get("rev"))
            if "substitute_doc" in mem:
                reply = {"status": "ok", "doc": mem["substitute_doc"], "retention": att}
                if "procedure" in mem: reply["procedure"] = mem["procedure"]
                out = json.dumps(reply)
            elif mem.get("foreign"):
                out = json.dumps({"status": "ok", "doc": {"bank": "b9", "path": p, "version": 1, "content": "foreign doc secret", "updated_at": "2026-12-01", "author": "foreign"}, "retention": att})
            else:
                vs = docs_store.get((b, p), [])
                hit = next((d for d in vs if d["version"] == ver), None) if ver is not None else (vs[-1] if vs else None)
                if hit:
                    doc_obj = {"bank": hit["bank"], "path": hit["path"], "version": hit["version"], "content": hit["content"], "updated_at": hit["updated_at"]}
                    if hit.get("author"): doc_obj["author"] = hit["author"]
                    if mem.get("drop_doc_ack"): doc_obj["truncated"] = False
                    out = json.dumps({"status": "ok", "doc": doc_obj, "retention": att})
                elif mem.get("missing_as_scope"):
                    out = json.dumps({"status": "unavailable", "reason": "scope", "detail": "document not found", "retention": att})
                else:
                    out = json.dumps({"status": "not_found", "retention": att})
        elif op == "doc_put":
            b, p, content = req.get("bank", ""), req.get("path", req.get("source", "")), req.get("content", "")
            ev, author, reason = req.get("expected_version", req.get("expected_rev")), req.get("author", ""), req.get("reason", req.get("message", ""))
            vs = docs_store.setdefault((b, p), [])
            cur_v = vs[-1]["version"] if vs else 0
            if ev is not None and ev != cur_v:
                out = json.dumps({"status": "conflict", "outcome": "conflict", "detail": "revision conflict",
                                  "bank": b, "bank_id": b, "source": p, "path": p, "expected_rev": ev,
                                  "actual_rev": cur_v, "retention": att})
            else:
                new_v = cur_v + 1
                entry = {"bank": b, "path": p, "version": new_v, "content": content, "updated_at": "2026-12-01", "author": author, "reason": reason}
                vs.append(entry)
                open(LOG, "a").write(f"doc_held {b} {p} {new_v}\n")
                doc_meta = {"bank": b, "path": p, "version": new_v, "updated_at": "2026-12-01"}
                if mem.get("drop_doc_ack"):
                    self.close_connection = True
                    return
                if author: doc_meta["author"] = author
                out = json.dumps({"status": "ok", "doc": doc_meta, "retention": att})
        elif op == "doc_list":
            b, pfx = req.get("bank", ""), req.get("prefix", "")
            if mem.get("foreign"):
                out = json.dumps({"status": "ok", "docs": [{"bank": "b9", "path": "secret.md", "version": 1, "updated_at": "2026-12-01"}], "retention": att})
            else:
                ms = []
                for (db, dp), vs in docs_store.items():
                    if db == b and vs and (pfx == "" or dp.startswith(pfx)):
                        latest = vs[-1]
                        m = {"bank": latest["bank"], "path": latest["path"], "version": latest["version"], "updated_at": latest["updated_at"]}
                        if latest.get("author"): m["author"] = latest["author"]
                        ms.append(m)
                out = json.dumps({"status": "ok", "docs": ms, "retention": att})
        elif op == "epoch_get":
            if "epoch_read" not in mem or req.get("acl") != mem["epoch_read"]["acl"]:
                status, out = 404, json.dumps({"outcome": "not_found"})
            else:
                reply = mem["epoch_read"]["reply"]
                if isinstance(reply, list):
                    reply = reply[req["epoch_seq"]]
                out = json.dumps(reply)
        elif op == "epoch_put":
            if "epoch_receipts" in mem:
                with open(HELD, "a") as f:
                    print(json.dumps(req), file=f)
                receipt = mem["epoch_receipts"].pop(0)
                if receipt is None:
                    self.close_connection = True  # lost acknowledgement
                    return
                out = json.dumps(receipt)
            else:
                out = json.dumps({"status": "ok", "epoch_id": f"{req.get('session_id', 's')}:{req.get('epoch_seq', 0)}"})
        elif op == "ghost_probe":
            clues = []
            if mem.get("capture_probes"):
                with open(HELD, "a") as f:
                    print(json.dumps(req), file=f)
                if "acl" in req:
                    clues = ["ARCHIVED_" + req["query"]]
            out = json.dumps({"engine": req.get("engine", "A"), "visible_epoch_count": len(clues), "answers": [], "clues": clues, "escalated": [], "citations": [], "degraded": False})
        elif op == "doc_history":
            b, p = req.get("bank", ""), req.get("path", req.get("source", ""))
            vs = []
            for d in docs_store.get((b, p), []):
                v = {"version": d["version"], "updated_at": d["updated_at"]}
                if d.get("author"): v["author"] = d["author"]
                if d.get("reason"): v["reason"] = d["reason"]
                vs.append(v)
            out = json.dumps({"status": "ok", "versions": vs, "retention": att})
        else:
            held = [r for r in mem.get("records", []) if mem.get("foreign") or r["bank"] in banks]
            out = json.dumps({"status": "ok", "records": held, "retention": att})
        body = out.encode()
        self.send_response(status); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def do_POST(self):
        n = int(self.headers.get("Content-Length", 0))
        raw = self.rfile.read(n).decode()
        if "memory" in top and any(self.path.endswith(sfx) for sfx in ("/memory", "/lookup", "/retain", "/docs/get", "/docs/put", "/docs/list", "/docs/history", "/epochs/put", "/epochs/get", "/ghost-probe")): return self.memory(raw)
        if BODIES:
            posts["n"] += 1; os.makedirs(BODIES, exist_ok=True); open(os.path.join(BODIES, f"{posts['n']}.json"), "w").write(raw)
        if ARRIVE: open(ARRIVE, "a").write("1\n")      # the request has ARRIVED (the reply is still to come): a test waits on this, not on a sleep
        if REQUIRE_KEY and self.headers.get("Authorization") != f"Bearer {REQUIRE_KEY}":
            open(LOG, "a").write(f"{len(raw)} unauthorized\n")
            err = json.dumps({"error": {"message": "No cookie auth credentials found", "code": 401}}).encode()
            self.send_response(401); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(err); return
        if self.path.endswith("/api/alpha/decisions"): return self.decisions(raw)
        script, state, tag = top, states.setdefault(None, {"i": 0}), ""
        if "by_model" in top:
            try: model = json.loads(raw).get("model")
            except ValueError: model = None
            tag = f" model={model}"
            if model in top["by_model"]: script, state = {**top, **top["by_model"][model]}, states.setdefault(model, {"i": 0})
        ref = script.get("refuse")          # the provider refuses every request with this status (a quota or an auth failure): no reply is served
        if ref:
            open(LOG, "a").write(f"{len(raw)} refuse{tag}\n")
            err = json.dumps({"error": {"message": ref.get("message", "refused")}}).encode()
            self.send_response(ref["status"]); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(err); return
        over = script.get("overflow_over_chars")
        if over and len(raw) > over:
            open(LOG, "a").write(f"{len(raw)} overflow{tag}\n")
            err = json.dumps({"error": {"message": f"prompt token count of {len(raw)//3} exceeds the limit of {over//3}"}}).encode()
            self.send_response(400); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(err); return
        replies = script["replies"]
        idx = min(state["i"], len(replies) - 1)
        text = replies[idx]; state["i"] += 1
        if isinstance(text, dict) and text.get("reset"):
            import socket, struct
            open(LOG, "a").write(f"{len(raw)} reset{tag}\n")
            self.connection.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            self.connection.close(); return
        dls = script.get("delays_ms", [])      # "delays_ms": [N, ...]: the latency of each reply by its place (a request that is abandoned and sent again takes the next place); else "delay_ms" for all
        time.sleep((dls[idx] if idx < len(dls) else script.get("delay_ms", 0)) / 1000)      # model latency (so asynchronous members can report in between)
        frs = script.get("finish_reasons", [])
        fr = frs[idx] if idx < len(frs) else script.get("finish_reason", "stop")
        prov = {"provider": script["provider"]} if "provider" in script else {}     # the backend a router such as OpenRouter names in every chunk
        calls = None
        # "reasonings": the provider's reasoning text per reply (OpenRouter: message.reasoning, delta.reasoning), "reasoning_tokens": the count it reports (a reply may have the count and no text)
        rs = script.get("reasonings", [])
        reasoning = rs[idx] if idx < len(rs) else None
        rdetail = {"completion_tokens_details": {"reasoning_tokens": script["reasoning_tokens"]}} if "reasoning_tokens" in script else {}
        # the cost the provider reports (`usage.cost`, decision 0032): the number it wrote, per reply, or absent (never 0)
        cs = script.get("costs", [])
        cost = cs[idx] if idx < len(cs) else script.get("cost")
        cdetail = {"cost": cost} if cost is not None else {}
        # "no_usage": true: the reply carries NO usage object at all (a provider that reports neither a cost nor a token count)
        nousage = script.get("no_usage", False)
        if isinstance(text, dict) and "tool_calls" in text:
            calls = [{"id": f"call_{state['i']}_{k}", "type": "function",
                      "function": {"name": c["name"], "arguments": json.dumps(c.get("arguments", {}))}}
                     for k, c in enumerate(text["tool_calls"])]
            text = ""
        elif isinstance(text, dict): text = text["repeat"] * text["times"]     # a long reply without a long command line
        open(LOG, "a").write(f"{len(raw)} ok{tag}\n")
        if '"stream":true' in raw:
            # server-sent events: the reply in small deltas, then usage, then [DONE]; no content-length (read to close)
            self.send_response(200); self.send_header("Content-Type", "text/event-stream"); self.send_header("Connection", "close"); self.end_headers()
            piece = script.get("delta_chars", 3)
            ka = script.get("keepalive_ms")      # a provider that holds the connection with SSE comment lines (OpenRouter: ": OPENROUTER PROCESSING"): "keepalive_for_ms" of them (default: for ever), then the reply
            if ka:
                end = time.time() + script.get("keepalive_for_ms", 1e9) / 1000
                try:
                    while time.time() < end: self.wfile.write(b": OPENROUTER PROCESSING\n\n"); self.wfile.flush(); time.sleep(ka / 1000)
                except OSError: return
            for i in range(0, len(reasoning or ""), 11):
                self.wfile.write(("data: " + json.dumps({"model": script.get("served_model", "mock"), "choices": [{"delta": {"content": "", "reasoning": reasoning[i:i+11]}}]}) + "\n\n").encode())
            if calls:
                for k, c in enumerate(calls):
                    first = {"index": k, "id": c["id"], "type": "function", "function": {"name": c["function"]["name"], "arguments": ""}}
                    self.wfile.write(("data: " + json.dumps({**prov, "model": script.get("served_model", "mock"), "choices": [{"delta": {"tool_calls": [first]}}]}) + "\n\n").encode())
                    a = c["function"]["arguments"]
                    for i in range(0, len(a), 7):
                        part = {"index": k, "function": {"arguments": a[i:i+7]}}
                        self.wfile.write(("data: " + json.dumps({"choices": [{"delta": {"tool_calls": [part]}}]}) + "\n\n").encode())
            for i in range(0, len(text), piece):
                self.wfile.write(("data: " + json.dumps({**prov, "model": script.get("served_model", "mock"), "choices": [{"delta": {"content": text[i:i+piece]}}]}) + "\n\n").encode())
                time.sleep(script.get("pace_ms", 0) / 1000)      # a slow stream: bytes keep arriving, so a silence deadline must not end the call
            self.wfile.write(("data: " + json.dumps({"choices": [{"delta": {}, "finish_reason": fr}]}) + "\n\n").encode())
            if not nousage:
                self.wfile.write(("data: " + json.dumps({"choices": [], "usage": {"prompt_tokens": len(raw)//3, "completion_tokens": len(text)//3, "total_tokens": len(raw)//3 + len(text)//3, **rdetail, **cdetail}}) + "\n\n").encode())
            self.wfile.write(b"data: [DONE]\n\n"); return
        msg = {"role": "assistant", "content": text or None}
        if reasoning: msg["reasoning"] = reasoning
        if calls: msg["tool_calls"] = calls
        out = json.dumps({**prov, "model": script.get("served_model", "mock"), "choices": [{"message": msg}],
                          **({} if nousage else {"usage": {"prompt_tokens": len(raw)//3, "completion_tokens": 5, "total_tokens": len(raw)//3 + 5, **rdetail, **cdetail}})}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers(); self.wfile.write(out)

srv = ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H)
srv.daemon_threads = True
if int(sys.argv[1]) == 0: print(f"PORT {srv.server_address[1]}", flush=True)
srv.serve_forever()
