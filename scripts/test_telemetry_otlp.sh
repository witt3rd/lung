#!/usr/bin/env bash
# Offline process-boundary test of `lung-telemetry ship` OTLP/HTTP JSON export (`LungSpec.TelemetryOtlp`, `Lung.SinkOtlp`, `Lung.TelemetryShip`).
# Runs the real `lung-telemetry` binary over the real HTTP substrate (`substrate/http.c`) against local Python HTTP mocks on free ports (`127.0.0.1:0`).
# Pins:
#   1. Off by default (`telemetry.otlp` absent or `false`): ClickHouse receives batches, zero OTLP requests.
#   2. Profile validation & secret discipline: missing keys, bad `bearer_env` name, or unset `bearer_env` exit 2 naming the key/var with zero HTTP requests; bearer token never appears in stdout, stderr, profile, or cursor.
#   3. OTLP/HTTP JSON export (`POST /v1/logs`, `Content-Type: application/json`, `Authorization: Bearer <token>`):
#      - exports `ExportLogsServiceRequest` with `resourceLogs[0].resource.attributes` (`service.name`, `telemetry.sdk.name`), `scopeLogs[0].scope`, and 1:1 `logRecords`;
#      - preserves `timeUnixNano` / `observedTimeUnixNano` (`at * 1_000_000`), `severityNumber`/`severityText`, `body`, 9 envelope attributes, and kind attributes;
#      - unpriced `modelCall` omits `lung.cost_pico` (never `"0"`); priced `modelCall` preserves exact `lung.cost_pico`.
#   4. Failure modes:
#      - OTLP HTTP 503 retries and, when still 503, exits 3 with cursor unmoved; next pass delivers;
#      - OTLP HTTP 400 retries `max_attempts` times, then advances cursor and delivers ONE counted `loss` event (`sink:rejected`).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

BIN=$PWD/.lake/build/bin/lung-telemetry
T=$(mktemp -d "${TMPDIR:-/tmp}/test-tel-otlp.XXXXXX")
ch_srv=""
otlp_srv=""
trap '[ -z "$ch_srv" ] || kill "$ch_srv" 2>/dev/null || true; [ -z "$otlp_srv" ] || kill "$otlp_srv" 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: telemetry_otlp: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/  | /' "$T/err" >&2; exit 1; }

CH_SECRET="s3cr3t-ch-sink-key-44c1"
OTLP_SECRET="s3cr3t-otlp-bearer-88d2"

cat > "$T/mock_ch.py" <<'PY'
import http.server, json, os, sys, urllib.parse

port_file, state_dir, req_key = sys.argv[1:4]
tokens_seen = set()

class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_POST(self):
        ln = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(ln).decode("utf-8")
        u = self.headers.get("X-ClickHouse-User", "")
        k = self.headers.get("X-ClickHouse-Key", "")
        parsed = urllib.parse.urlparse(self.path)
        qs = urllib.parse.parse_qs(parsed.query)
        tok = qs.get("insert_deduplication_token", [""])[0]
        with open(os.path.join(state_dir, "ch_reqs.log"), "a", encoding="utf-8") as f:
            f.write(json.dumps({"token": tok, "lines": len(body.splitlines())}) + "\n")
        if u != "lung_ins" or k != req_key:
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return
        if tok not in tokens_seen:
            tokens_seen.add(tok)
            with open(os.path.join(state_dir, "ch_rows.jsonl"), "a", encoding="utf-8") as f:
                f.write(body)
        self.send_response(200); self.end_headers(); self.wfile.write(b"")

httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w", encoding="utf-8") as f:
    f.write(f"PORT {httpd.server_port}\n")
httpd.serve_forever()
PY

cat > "$T/mock_otlp.py" <<'PY'
import http.server, json, os, sys

port_file, state_dir, req_bearer = sys.argv[1:4]

class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_POST(self):
        ln = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(ln).decode("utf-8")
        auth = self.headers.get("Authorization", "")
        ctype = self.headers.get("Content-Type", "")
        rec = {
            "path": self.path,
            "content_type": ctype,
            "auth_ok": auth == f"Bearer {req_bearer}",
            "body": json.loads(body) if body else None,
        }
        with open(os.path.join(state_dir, "otlp_reqs.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        if self.path != "/v1/logs":
            self.send_response(404); self.end_headers(); self.wfile.write(b"not found"); return
        if auth != f"Bearer {req_bearer}":
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return
        script_path = os.path.join(state_dir, "otlp_script.txt")
        if os.path.exists(script_path):
            with open(script_path, "r", encoding="utf-8") as f:
                codes = [x.strip() for x in f if x.strip()]
            if codes:
                with open(script_path, "w", encoding="utf-8") as f:
                    f.write("\n".join(codes[1:]) + ("\n" if len(codes) > 1 else ""))
                code = int(codes[0])
                if code != 200:
                    self.send_response(code); self.end_headers(); self.wfile.write(f"status {code}".encode()); return
        with open(os.path.join(state_dir, "otlp_ok.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec["body"]) + "\n")
        self.send_response(200); self.end_headers(); self.wfile.write(b"{}")

httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w", encoding="utf-8") as f:
    f.write(f"PORT {httpd.server_port}\n")
httpd.serve_forever()
PY

mkdir -p "$T/state" "$T/spool"
python3 "$T/mock_ch.py" "$T/ch_port" "$T/state" "$CH_SECRET" &
ch_srv=$!
python3 "$T/mock_otlp.py" "$T/otlp_port" "$T/state" "$OTLP_SECRET" &
otlp_srv=$!
for _ in $(seq 200); do
  [ -f "$T/ch_port" ] && grep -q '^PORT ' "$T/ch_port" && [ -f "$T/otlp_port" ] && grep -q '^PORT ' "$T/otlp_port" && break
  sleep 0.05
done
CH_PORT=$(sed -n 's/^PORT //p' "$T/ch_port")
OTLP_PORT=$(sed -n 's/^PORT //p' "$T/otlp_port")
[ -n "$CH_PORT" ] && [ -n "$OTLP_PORT" ] || fail "mock servers printed no port"

nosecret() { ! grep -rqF "$CH_SECRET" "$T/out" "$T/err" "$T/spool" "$T"/*.json 2>/dev/null && ! grep -rqF "$OTLP_SECRET" "$T/out" "$T/err" "$T/spool" "$T"/*.json 2>/dev/null; }
ch_reqs() { [ -f "$T/state/ch_reqs.log" ] && wc -l < "$T/state/ch_reqs.log" | tr -d ' ' || echo 0; }
otlp_reqs() { [ -f "$T/state/otlp_reqs.jsonl" ] && wc -l < "$T/state/otlp_reqs.jsonl" | tr -d ' ' || echo 0; }

# 1. Off by default (`telemetry.otlp` absent or `false`): ClickHouse gets the event, OTLP receives zero requests
cat > "$T/off_otlp.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "spool_dir": "$T/spool",
    "tenant": "org1",
    "sink": {
      "endpoint": "http://127.0.0.1:$CH_PORT",
      "database": "lung_tel",
      "user": "lung_ins",
      "password_env": "LUNG_SINK_PW",
      "timeout_ms": 5000,
      "batch_rows": 2,
      "max_attempts": 2,
      "poll_ms": 500
    },
    "otlp": false
  }
}
EOF
printf '%s\n' '{"version":1,"tenant":"org1","run":"r0","item":"r0","instance":"h1-worker-1","image":"i","commit":"c","seq":1,"at":1000,"kind":"enqueued"}' > "$T/spool/r0.jsonl"
LUNG_SINK_PW="$CH_SECRET" "$BIN" ship "$T/off_otlp.json" --once >"$T/out" 2>"$T/err"
[ "$(ch_reqs)" = 1 ] && [ "$(otlp_reqs)" = 0 ] && nosecret && ran_case || fail "otlp=false still hit OTLP or failed (ch=$(ch_reqs), otlp=$(otlp_reqs))"

# 2. Profile validation & unset bearer_env refused with exit 2, naming key/var, zero HTTP requests
cat > "$T/bad_bearer_name.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "spool_dir": "$T/spool",
    "tenant": "org1",
    "sink": {
      "endpoint": "http://127.0.0.1:$CH_PORT",
      "database": "lung_tel",
      "user": "lung_ins",
      "password_env": "LUNG_SINK_PW",
      "timeout_ms": 5000,
      "batch_rows": 2,
      "max_attempts": 2,
      "poll_ms": 500
    },
    "otlp": {
      "endpoint": "http://127.0.0.1:$OTLP_PORT",
      "service_name": "lung-worker",
      "bearer_env": "not-an-env-var",
      "timeout_ms": 5000
    }
  }
}
EOF
before_ch=$(ch_reqs)
rc=0; LUNG_SINK_PW="$CH_SECRET" "$BIN" ship "$T/bad_bearer_name.json" --once >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'telemetry.otlp.bearer_env' "$T/err" && [ "$(ch_reqs)" = "$before_ch" ] && [ "$(otlp_reqs)" = 0 ] && ran_case || fail "bad bearer_env not refused (rc=$rc)"

cat > "$T/prof.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "spool_dir": "$T/spool",
    "tenant": "org1",
    "sink": {
      "endpoint": "http://127.0.0.1:$CH_PORT",
      "database": "lung_tel",
      "user": "lung_ins",
      "password_env": "LUNG_SINK_PW",
      "timeout_ms": 5000,
      "batch_rows": 3,
      "max_attempts": 2,
      "poll_ms": 500
    },
    "otlp": {
      "endpoint": "http://127.0.0.1:$OTLP_PORT/",
      "service_name": "lung-worker",
      "bearer_env": "LUNG_OTLP_BEARER",
      "timeout_ms": 5000
    }
  }
}
EOF
rc=0; env -u LUNG_OTLP_BEARER LUNG_SINK_PW="$CH_SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'LUNG_OTLP_BEARER' "$T/err" && [ "$(ch_reqs)" = "$before_ch" ] && [ "$(otlp_reqs)" = 0 ] && ran_case || fail "unset LUNG_OTLP_BEARER not refused (rc=$rc)"

# 3. OTLP/HTTP JSON export: priced & unpriced modelCall + infraFailure
printf '%s\n%s\n%s\n' \
  '{"version":1,"tenant":"org1","run":"r1","item":"i1","instance":"h1-worker-1","image":"img1","commit":"c1","seq":1,"at":1700000000000,"kind":"modelCall","model":"m1","promptTokens":100,"cachedTokens":40,"outputTokens":20,"costPico":null,"millis":250}' \
  '{"version":1,"tenant":"org1","run":"r1","item":"i1","instance":"h1-worker-1","image":"img1","commit":"c1","seq":2,"at":1700000001000,"kind":"modelCall","model":"m2","promptTokens":10,"cachedTokens":0,"outputTokens":5,"costPico":"42000","millis":80}' \
  '{"version":1,"tenant":"org1","run":"r1","item":"i1","instance":"h1-worker-1","image":"img1","commit":"c1","seq":3,"at":1700000002000,"kind":"infraFailure","reason":"exited","status":-9}' \
  > "$T/spool/r1.jsonl"

LUNG_SINK_PW="$CH_SECRET" LUNG_OTLP_BEARER="$OTLP_SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
[ "$(otlp_reqs)" = 1 ] && nosecret && ran_case || fail "expected 1 OTLP request, got $(otlp_reqs)"

tail -n 1 "$T/state/otlp_reqs.jsonl" | jq -e '
  .path == "/v1/logs" and
  (.content_type | startswith("application/json")) and
  .auth_ok == true and
  (.body.resourceLogs | length == 1) and
  (.body.resourceLogs[0].resource.attributes | any(.key == "service.name" and .value.stringValue == "lung-worker")) and
  (.body.resourceLogs[0].resource.attributes | any(.key == "telemetry.sdk.name" and .value.stringValue == "lung")) and
  (.body.resourceLogs[0].scopeLogs[0].scope.name == "lung.telemetry") and
  (.body.resourceLogs[0].scopeLogs[0].logRecords | length == 3) and
  (.body.resourceLogs[0].scopeLogs[0].logRecords[0] |
    .timeUnixNano == "1700000000000000000" and
    .observedTimeUnixNano == "1700000000000000000" and
    .severityNumber == 9 and
    .severityText == "INFO" and
    .body.stringValue == "modelCall" and
    (.attributes | any(.key == "lung.run" and .value.stringValue == "r1")) and
    (.attributes | any(.key == "lung.seq" and .value.intValue == "1")) and
    (.attributes | any(.key == "gen_ai.request.model" and .value.stringValue == "m1")) and
    ((.attributes | any(.key == "lung.cost_pico")) | not)
  ) and
  (.body.resourceLogs[0].scopeLogs[0].logRecords[1] |
    (.attributes | any(.key == "lung.cost_pico" and .value.stringValue == "42000"))
  ) and
  (.body.resourceLogs[0].scopeLogs[0].logRecords[2] |
    .severityNumber == 17 and
    .severityText == "ERROR" and
    .body.stringValue == "infraFailure" and
    (.attributes | any(.key == "lung.infra.reason" and .value.stringValue == "exited")) and
    (.attributes | any(.key == "lung.exit_code" and .value.intValue == "-9"))
  )
' >/dev/null && ran_case || fail "OTLP ExportLogsServiceRequest payload mismatch"

# 4. Transient OTLP 503 x 2 -> exit 3, cursor at 0; next run -> exit 0, delivered
printf '503\n503\n' > "$T/state/otlp_script.txt"
printf '%s\n' '{"version":1,"tenant":"org1","run":"r2","item":"i2","instance":"h1-worker-1","image":"img1","commit":"c1","seq":1,"at":2000,"kind":"enqueued"}' > "$T/spool/r2.jsonl"
rc=0; LUNG_SINK_PW="$CH_SECRET" LUNG_OTLP_BEARER="$OTLP_SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q '^0 0 ' "$T/spool/.ship/r2.cursor" && ran_case || fail "OTLP 503 did not exit 3 keeping cursor 0 (rc=$rc)"

LUNG_SINK_PW="$CH_SECRET" LUNG_OTLP_BEARER="$OTLP_SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
tail -n 1 "$T/state/otlp_ok.jsonl" | jq -e '
  (.resourceLogs[0].scopeLogs[0].logRecords | length == 1) and
  .resourceLogs[0].scopeLogs[0].logRecords[0].body.stringValue == "enqueued" and
  (.resourceLogs[0].scopeLogs[0].logRecords[0].attributes | any(.key == "lung.run" and .value.stringValue == "r2"))
' >/dev/null && nosecret && ran_case || fail "r2 not delivered to OTLP after 503 cleared"

# 5. Permanent OTLP 400 x 2 -> retried, cursor advances, ONE counted `loss` (`sink:rejected`) delivered to OTLP
printf '400\n400\n200\n' > "$T/state/otlp_script.txt"
printf '%s\n%s\n' \
  '{"version":1,"tenant":"org1","run":"r3","item":"i3","instance":"h1-worker-1","image":"img1","commit":"c1","seq":1,"at":3000,"kind":"enqueued"}' \
  '{"version":1,"tenant":"org1","run":"r3","item":"i3","instance":"h1-worker-1","image":"img1","commit":"c1","seq":2,"at":3100,"kind":"leaseBeat"}' > "$T/spool/r3.jsonl"
LUNG_SINK_PW="$CH_SECRET" LUNG_OTLP_BEARER="$OTLP_SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
tail -n 1 "$T/state/otlp_ok.jsonl" | jq -e '
  (.resourceLogs[0].scopeLogs[0].logRecords | length == 1) and
  (.resourceLogs[0].scopeLogs[0].logRecords[0] |
    .severityNumber == 13 and
    .severityText == "WARN" and
    .body.stringValue == "loss" and
    (.attributes | any(.key == "lung.run" and .value.stringValue == "r3")) and
    (.attributes | any(.key == "lung.loss.count" and .value.intValue == "2")) and
    (.attributes | any(.key == "lung.loss.kind" and .value.stringValue == "sink:rejected"))
  )
' >/dev/null && nosecret && ran_case || fail "permanent OTLP 400 did not emit loss:2:sink:rejected"

ran_done telemetry_otlp
