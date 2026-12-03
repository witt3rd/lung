#!/usr/bin/env bash
# Offline process-boundary test of `lung-telemetry trace` (`LungSpec.FlightRecord`, `LungSpec.SinkLaws`, `Lung.FlightRead`, `Lung.EvidenceStore`, `Lung.TelemetryTrace`).
# Runs the real `lung-telemetry` binary over the real HTTP substrate (`substrate/http.c`) against local Python mock ClickHouse and R2 HTTP servers on free ports (`127.0.0.1:0`).
# Pins:
#   1. CLI validation & missing/invalid profile: bad flags, missing `--run`, or missing/corrupt profile exit 2 with zero HTTP requests.
#   2. Off by default (`telemetry` absent/false, or `telemetry.health`/`telemetry.sink` absent/false): exit 0, empty stdout, zero HTTP requests.
#   3. Profile validation & secret discipline: missing/bad keys, `--evidence` without `telemetry.evidence`, or unset `password_env`/`bearer_env` exit 2 naming the key/var with zero HTTP requests; secrets never leak.
#   4. Complete run + intact evidence chain: ClickHouse `GET` with `X-ClickHouse-User`/`X-ClickHouse-Key`, `param_tenant`, `param_run`; R2 `GET` with `Authorization: Bearer ...`; JSON and `--human` output, `--tenant` override, `telemetry.sink` fallback, `LUNG_HOST_PROFILE` fallback, and `evidence=unconfigured` when `telemetry.evidence` is absent.
#   5. V8 orphan gap & tampered evidence chain: `orphanRun` reports `dead:true`, `complete:false`, `leaseLapsedWithoutReap`; tampered chunk reports `evidence.status="broken"`, `index=1`.
#   6. Store/transport/reconstruction refusals (exit 3): HTTP 500 from ClickHouse or R2, empty response (`noEvents`), `mixedRuns`, `conflict`, and corrupt event row.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

BIN=$PWD/.lake/build/bin/lung-telemetry
T=$(mktemp -d "${TMPDIR:-/tmp}/test-tel-trace.XXXXXX")
ch_srv=""
ev_srv=""
trap '[ -z "$ch_srv" ] || kill "$ch_srv" 2>/dev/null || true; [ -z "$ev_srv" ] || kill "$ev_srv" 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: telemetry_trace: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/  | /' "$T/err" >&2; exit 1; }

CH_SECRET="s3cr3t-tel-trace-ch-44a1"
EV_SECRET="s3cr3t-tel-trace-ev-99b2"

cat > "$T/mock_ch.py" <<'PY'
import http.server, json, os, sys, urllib.parse

port_file, state_dir, req_key = sys.argv[1:4]

class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_GET(self):
        u = self.headers.get("X-ClickHouse-User", "")
        k = self.headers.get("X-ClickHouse-Key", "")
        parsed = urllib.parse.urlparse(self.path)
        qs = urllib.parse.parse_qs(parsed.query)
        rec = {
            "path": parsed.path,
            "database": qs.get("database", [""])[0],
            "param_tenant": qs.get("param_tenant", [""])[0],
            "param_run": qs.get("param_run", [""])[0],
            "query": qs.get("query", [""])[0],
            "user": u,
            "auth_ok": k == req_key,
        }
        with open(os.path.join(state_dir, "ch_reqs.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        if u != "tel_reader" or k != req_key:
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return
        status_file = os.path.join(state_dir, "ch_status.txt")
        if os.path.exists(status_file):
            with open(status_file, "r", encoding="utf-8") as f:
                code = int(f.read().strip() or "200")
            os.remove(status_file)
            if code != 200:
                self.send_response(code); self.end_headers(); self.wfile.write(f"status {code}".encode()); return
        resp_file = os.path.join(state_dir, "ch_resp.jsonl")
        payload = b""
        if os.path.exists(resp_file):
            with open(resp_file, "rb") as f:
                payload = f.read()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w", encoding="utf-8") as f:
    f.write(f"PORT {httpd.server_port}\n")
httpd.serve_forever()
PY

cat > "$T/mock_ev.py" <<'PY'
import http.server, json, os, sys

port_file, state_dir, req_bearer = sys.argv[1:4]

class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_GET(self):
        auth = self.headers.get("Authorization", "")
        with open(os.path.join(state_dir, "ev_reqs.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps({"path": self.path, "auth_ok": auth == f"Bearer {req_bearer}"}) + "\n")
        if auth != f"Bearer {req_bearer}":
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return
        status_file = os.path.join(state_dir, "ev_status.txt")
        if os.path.exists(status_file):
            with open(status_file, "r", encoding="utf-8") as f:
                code = int(f.read().strip() or "200")
            os.remove(status_file)
            if code != 200:
                self.send_response(code); self.end_headers(); self.wfile.write(f"status {code}".encode()); return
        objs_file = os.path.join(state_dir, "ev_objs.json")
        objs = {}
        if os.path.exists(objs_file):
            with open(objs_file, "r", encoding="utf-8") as f:
                objs = json.load(f)
        if self.path not in objs:
            self.send_response(404); self.end_headers(); self.wfile.write(b"not found"); return
        payload = objs[self.path].encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w", encoding="utf-8") as f:
    f.write(f"PORT {httpd.server_port}\n")
httpd.serve_forever()
PY

mkdir -p "$T/state"
python3 "$T/mock_ch.py" "$T/ch_port" "$T/state" "$CH_SECRET" &
ch_srv=$!
python3 "$T/mock_ev.py" "$T/ev_port" "$T/state" "$EV_SECRET" &
ev_srv=$!
for _ in $(seq 200); do
  [ -f "$T/ch_port" ] && grep -q '^PORT ' "$T/ch_port" && [ -f "$T/ev_port" ] && grep -q '^PORT ' "$T/ev_port" && break
  sleep 0.05
done
CH_PORT=$(sed -n 's/^PORT //p' "$T/ch_port")
EV_PORT=$(sed -n 's/^PORT //p' "$T/ev_port")
[ -n "$CH_PORT" ] && [ -n "$EV_PORT" ] || fail "mock servers printed no port"

nosecret() { ! grep -rqF "$CH_SECRET" "$T/out" "$T/err" "$T"/*.json 2>/dev/null && ! grep -rqF "$EV_SECRET" "$T/out" "$T/err" "$T"/*.json 2>/dev/null; }
ch_reqs() { [ -f "$T/state/ch_reqs.jsonl" ] && wc -l < "$T/state/ch_reqs.jsonl" | tr -d ' ' || echo 0; }
ev_reqs() { [ -f "$T/state/ev_reqs.jsonl" ] && wc -l < "$T/state/ev_reqs.jsonl" | tr -d ' ' || echo 0; }
total_reqs() { echo $(( $(ch_reqs) + $(ev_reqs) )); }

# Helper to seed valid VbmJournal.Params.jsonl("lung-journal-v1") chunks for /runs/<run>/chunks/<i>
seed_evidence() {
  python3 - "$T/state/ev_objs.json" "$1" "$2" <<'PY'
import hashlib, json, sys

out_path, run_id, count = sys.argv[1], sys.argv[2], int(sys.argv[3])
genesis = hashlib.sha256(b"lung-journal-v1").hexdigest()
prev = genesis
objs = {}
for i in range(count):
    # VbmJournal.Entry.note (i + 1) encoded in Json format: {"vbm":"n" + "1"*(i+1)}
    enc = '{"vbm":"n' + ("1" * (i + 1)) + '"}'
    link_input = (prev + "\n" + enc).encode("utf-8")
    digest = hashlib.sha256(link_input).hexdigest()
    # jFrame(digest, enc) = '{"c":"' + digest + '",' + enc[1:]
    line = '{"c":"' + digest + '",' + enc[1:]
    objs[f"/runs/{run_id}/chunks/{i}"] = line
    prev = digest
with open(out_path, "w", encoding="utf-8") as f:
    json.dump({"objs": objs, "head": prev}, f)
PY
  python3 - "$T/state/ev_objs.json" <<'PY'
import json, sys
p = sys.argv[1]
with open(p, "r", encoding="utf-8") as f:
    d = json.load(f)
with open(p + ".head", "w", encoding="utf-8") as f:
    f.write(d["head"])
with open(p, "w", encoding="utf-8") as f:
    json.dump(d["objs"], f)
PY
}

# Helper to emit TelemetryEvent.Event JSONL lines
mk_event() {
  local seq=$1 at=$2 kind=$3 extra=${4:-} run=${5:-r0} tenant=${6:-org1}
  if [ -n "$extra" ]; then
    printf '{"version":1,"tenant":"%s","run":"%s","item":"i0","instance":"w0","image":"sha256:d0","commit":"c0","seq":%s,"at":%s,"kind":"%s",%s}\n' "$tenant" "$run" "$seq" "$at" "$kind" "$extra"
  else
    printf '{"version":1,"tenant":"%s","run":"%s","item":"i0","instance":"w0","image":"sha256:d0","commit":"c0","seq":%s,"at":%s,"kind":"%s"}\n' "$tenant" "$run" "$seq" "$at" "$kind"
  fi
}

# 1. CLI errors & missing/invalid profile -> exit 2, zero HTTP requests
rc=0; "$BIN" trace --bogus >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q '^usage: lung-telemetry trace' "$T/err" && [ "$(total_reqs)" = 0 ] && ran_case || fail "unknown flag not refused (rc=$rc)"

rc=0; "$BIN" trace "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q '^usage: lung-telemetry trace' "$T/err" && [ "$(total_reqs)" = 0 ] && ran_case || fail "missing --run not refused (rc=$rc)"

rc=0; "$BIN" trace "$T/nonexistent.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'missing or not valid JSON' "$T/err" && [ "$(total_reqs)" = 0 ] && ran_case || fail "missing profile not refused (rc=$rc)"

echo '{bad json' > "$T/bad.json"
rc=0; "$BIN" trace "$T/bad.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'missing or not valid JSON' "$T/err" && [ "$(total_reqs)" = 0 ] && ran_case || fail "invalid JSON profile not refused (rc=$rc)"

# 2. Off by default (`telemetry` absent, `telemetry: false`, `telemetry.health`/`sink` absent or `false`)
echo '{"id":"h1"}' > "$T/off1.json"
echo '{"id":"h1","telemetry":false}' > "$T/off2.json"
echo '{"id":"h1","telemetry":{"tenant":"org1","health":false}}' > "$T/off3.json"
"$BIN" trace "$T/off1.json" --run r0 >"$T/out" 2>"$T/err" && [ ! -s "$T/out" ] && [ "$(total_reqs)" = 0 ] && ran_case || fail "off1 failed"
"$BIN" trace "$T/off2.json" --run r0 >"$T/out" 2>"$T/err" && [ ! -s "$T/out" ] && [ "$(total_reqs)" = 0 ] && ran_case || fail "off2 failed"
"$BIN" trace "$T/off3.json" --run r0 >"$T/out" 2>"$T/err" && [ ! -s "$T/out" ] && [ "$(total_reqs)" = 0 ] && ran_case || fail "off3 failed"

# 3. Profile validation & secret discipline -> exit 2 naming the key/var, zero HTTP requests
cat > "$T/prof_no_ev.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "tenant": "org1",
    "health": {
      "endpoint": "http://127.0.0.1:$CH_PORT",
      "database": "tel_db",
      "user": "tel_reader",
      "password_env": "TEL_TRACE_CH_PW",
      "timeout_ms": 5000
    }
  }
}
EOF

rc=0; TEL_TRACE_CH_PW="$CH_SECRET" "$BIN" trace "$T/prof_no_ev.json" --run r0 --evidence >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'telemetry.evidence' "$T/err" && [ "$(total_reqs)" = 0 ] && nosecret && ran_case || fail "--evidence without telemetry.evidence not refused (rc=$rc)"

cat > "$T/prof.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "tenant": "org1",
    "health": {
      "endpoint": "http://127.0.0.1:$CH_PORT",
      "database": "tel_db",
      "user": "tel_reader",
      "password_env": "TEL_TRACE_CH_PW",
      "timeout_ms": 5000
    },
    "evidence": {
      "endpoint": "http://127.0.0.1:$EV_PORT",
      "prefix": "runs",
      "bearer_env": "TEL_TRACE_EV_TOK",
      "timeout_ms": 5000
    }
  }
}
EOF

rc=0; env -u TEL_TRACE_CH_PW TEL_TRACE_EV_TOK="$EV_SECRET" "$BIN" trace "$T/prof.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'TEL_TRACE_CH_PW' "$T/err" && [ "$(total_reqs)" = 0 ] && nosecret && ran_case || fail "unset ClickHouse password_env not refused (rc=$rc)"

rc=0; TEL_TRACE_CH_PW="$CH_SECRET" env -u TEL_TRACE_EV_TOK "$BIN" trace "$T/prof.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'TEL_TRACE_EV_TOK' "$T/err" && [ "$(total_reqs)" = 0 ] && nosecret && ran_case || fail "unset evidence bearer_env not refused (rc=$rc)"

# 4. Complete landed run + intact evidence chain (JSON + --human + --tenant + sink fallback + LUNG_HOST_PROFILE)
{
  mk_event 1 100 enqueued
  mk_event 2 200 claimed '"lease":30'
  mk_event 3 300 prepared '"seconds":4'
  mk_event 4 350 leaseBeat
  mk_event 5 400 roundStarted '"n":1'
  mk_event 6 500 toolCall '"name":"read","millis":12,"exitCode":0,"resultBytes":340'
  mk_event 7 600 roundEnded '"n":1,"outcome":"done"'
  mk_event 8 700 gateStep '"name":"build","millis":5000,"exitCode":0,"summary":"ok"'
  mk_event 9 800 landed '"sha":"abc1234"'
} > "$T/state/ch_resp.jsonl"
seed_evidence r0 2
EXPECTED_HEAD=$(cat "$T/state/ev_objs.json.head")

TEL_TRACE_CH_PW="$CH_SECRET" TEL_TRACE_EV_TOK="$EV_SECRET" "$BIN" trace "$T/prof.json" --run r0 --evidence >"$T/out" 2>"$T/err"
jq -e --arg hd "$EXPECTED_HEAD" '
  .tenant == "org1" and
  .run == "r0" and
  .events == 9 and
  .complete == true and
  .dead == false and
  (.phases | length) == 7 and
  (.gaps | length) == 0 and
  .evidence.status == "intact" and
  .evidence.count == 2 and
  .evidence.head == $hd
' "$T/out" >/dev/null && nosecret && ran_case || fail "complete run + intact evidence JSON mismatch: $(cat "$T/out")"

tail -n 1 "$T/state/ch_reqs.jsonl" | jq -e '
  .auth_ok == true and
  .user == "tel_reader" and
  .database == "tel_db" and
  .param_tenant == "org1" and
  .param_run == "r0" and
  (.query | contains("telemetry_events FINAL"))
' >/dev/null && ran_case || fail "ClickHouse request parameters/query mismatch"

tail -n 1 "$T/state/ev_reqs.jsonl" | jq -e '.auth_ok == true and .path == "/runs/r0/chunks/2"' >/dev/null && ran_case || fail "EvidenceStore auth/path mismatch"

# --human + --tenant override + LUNG_HOST_PROFILE fallback
LUNG_HOST_PROFILE="$T/prof.json" TEL_TRACE_CH_PW="$CH_SECRET" TEL_TRACE_EV_TOK="$EV_SECRET" \
  "$BIN" trace --run r0 --tenant org2 --human >"$T/out" 2>"$T/err"
grep -q '^run r0 (tenant=org2): complete, events=9, evidence=intact (2 chunks, head=' "$T/out" &&
  grep -q 'gaps: none' "$T/out" &&
  [ "$(tail -n 1 "$T/state/ch_reqs.jsonl" | jq -r '.param_tenant')" = "org2" ] &&
  nosecret && ran_case || fail "--human / --tenant / LUNG_HOST_PROFILE mismatch"

# telemetry.sink fallback + evidence unconfigured when telemetry.evidence is absent
cat > "$T/prof_sink.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "tenant": "org1",
    "sink": {
      "endpoint": "http://127.0.0.1:$CH_PORT",
      "database": "tel_db",
      "user": "tel_reader",
      "password_env": "TEL_TRACE_CH_PW",
      "timeout_ms": 5000
    }
  }
}
EOF
TEL_TRACE_CH_PW="$CH_SECRET" "$BIN" trace "$T/prof_sink.json" --run r0 >"$T/out" 2>"$T/err"
jq -e '.complete == true and .evidence.status == "unconfigured"' "$T/out" >/dev/null && nosecret && ran_case || fail "telemetry.sink fallback / unconfigured evidence mismatch"

# 5. V8 orphan gap + tampered evidence chain
{
  mk_event 1 100 enqueued
  mk_event 2 200 claimed '"lease":30'
  mk_event 3 250 leaseBeat
  mk_event 4 300 prepared '"seconds":4'
  mk_event 5 400 roundStarted '"n":1'
  mk_event 6 900 leaseLapsed
  mk_event 7 950 infraFailure '"reason":"timedOut"'
} > "$T/state/ch_resp.jsonl"

python3 - "$T/state/ev_objs.json" <<'PY'
import json, sys
p = sys.argv[1]
with open(p, "r", encoding="utf-8") as f:
    objs = json.load(f)
objs["/runs/r0/chunks/1"] = "tampered-chunk-data"
with open(p, "w", encoding="utf-8") as f:
    json.dump(objs, f)
PY

TEL_TRACE_CH_PW="$CH_SECRET" TEL_TRACE_EV_TOK="$EV_SECRET" "$BIN" trace "$T/prof.json" --run r0 --evidence >"$T/out" 2>"$T/err"
jq -e '
  .complete == false and
  .dead == true and
  ([.gaps[].kind] | index("leaseLapsedWithoutReap") != null) and
  .evidence.status == "broken" and
  .evidence.index == 1
' "$T/out" >/dev/null && nosecret && ran_case || fail "orphan + tampered evidence mismatch: $(cat "$T/out")"

# 6. Refusals (exit 3): ClickHouse 500, EvidenceStore 500, noEvents, mixedRuns, conflict, badRow
echo '500' > "$T/state/ch_status.txt"
rc=0; TEL_TRACE_CH_PW="$CH_SECRET" TEL_TRACE_EV_TOK="$EV_SECRET" "$BIN" trace "$T/prof.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'the store refused' "$T/err" && [ ! -s "$T/out" ] && nosecret && ran_case || fail "ClickHouse 500 did not exit 3 (rc=$rc)"

echo '500' > "$T/state/ev_status.txt"
rc=0; TEL_TRACE_CH_PW="$CH_SECRET" TEL_TRACE_EV_TOK="$EV_SECRET" "$BIN" trace "$T/prof.json" --run r0 --evidence >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'evidence store refused' "$T/err" && [ ! -s "$T/out" ] && nosecret && ran_case || fail "EvidenceStore 500 did not exit 3 (rc=$rc)"

: > "$T/state/ch_resp.jsonl"
rc=0; TEL_TRACE_CH_PW="$CH_SECRET" "$BIN" trace "$T/prof_no_ev.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'no events found for run' "$T/err" && nosecret && ran_case || fail "noEvents did not exit 3 (rc=$rc)"

{
  mk_event 1 100 enqueued "" r0
  mk_event 2 200 leaseBeat "" r1
} > "$T/state/ch_resp.jsonl"
rc=0; TEL_TRACE_CH_PW="$CH_SECRET" "$BIN" trace "$T/prof_no_ev.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'mixed runs' "$T/err" && nosecret && ran_case || fail "mixedRuns did not exit 3 (rc=$rc)"

{
  mk_event 1 100 enqueued "" r0
  mk_event 1 100 leaseBeat "" r0
} > "$T/state/ch_resp.jsonl"
rc=0; TEL_TRACE_CH_PW="$CH_SECRET" "$BIN" trace "$T/prof_no_ev.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'conflicting events at seq 1' "$T/err" && nosecret && ran_case || fail "conflict did not exit 3 (rc=$rc)"

echo '{not-json' > "$T/state/ch_resp.jsonl"
rc=0; TEL_TRACE_CH_PW="$CH_SECRET" "$BIN" trace "$T/prof_no_ev.json" --run r0 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'unreadable event row 0' "$T/err" && nosecret && ran_case || fail "badRow did not exit 3 (rc=$rc)"

ran_done telemetry_trace
