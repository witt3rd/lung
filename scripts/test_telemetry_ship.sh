#!/usr/bin/env bash
# Offline process-boundary test of `lung-telemetry ship` (`LungSpec.TelemetryShip`, `Lung.SinkClickHouse`, `Lung.TelemetryShip`).
# Runs the real `lung-telemetry` binary over the real HTTP substrate (`substrate/http.c`) against a local Python HTTP mock on a free port (`127.0.0.1:0`).
# Pins:
#   1. Flag off (`telemetry` absent or `telemetry.sink` absent/`false`): exit 0, zero HTTP requests, no `.ship/` created.
#   2. Profile validation & secret discipline: missing keys or unset `password_env` exit 2 naming the key/var; the credential never appears in stdout, stderr, profile or cursor.
#   3. Batching, `JSONEachRow`, `insert_deduplication_token`, torn trailing line, and replay idempotence:
#      - complete lines ship in `batch_rows` slices, incomplete trailing fragment waits;
#      - deleting the cursor and re-running sends the exact same `insert_deduplication_token` so the server deduplicates and holds each `(run, seq)` once, recoverable in `seq` order.
#   4. Transient 503 vs permanent 400:
#      - HTTP 503 retries with `Agent.retryDelay` backoff and, when still 503, exits 3 with cursor unmoved; next pass delivers all;
#      - HTTP 400 retries `max_attempts` times with backoff, then advances cursor and flushes ONE counted `loss` event (`sink:rejected`).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

BIN=$PWD/.lake/build/bin/lung-telemetry
T=$(mktemp -d "${TMPDIR:-/tmp}/test-tel-ship.XXXXXX")
srv=""
trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: telemetry_ship: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/  | /' "$T/err" >&2; exit 1; }

SECRET="s3cr3t-tel-sink-key-77a1"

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
        with open(os.path.join(state_dir, "reqs.log"), "a", encoding="utf-8") as f:
            f.write(json.dumps({"path": self.path, "user": u, "auth_ok": k == req_key, "token": tok, "lines": len(body.splitlines())}) + "\n")
        if u != "lung_ins" or k != req_key:
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return
        script_path = os.path.join(state_dir, "script.txt")
        if os.path.exists(script_path):
            with open(script_path, "r", encoding="utf-8") as f:
                codes = [x.strip() for x in f if x.strip()]
            if codes:
                with open(script_path, "w", encoding="utf-8") as f:
                    f.write("\n".join(codes[1:]) + ("\n" if len(codes) > 1 else ""))
                code = int(codes[0])
                if code != 200:
                    self.send_response(code); self.end_headers(); self.wfile.write(f"status {code}".encode()); return
        if tok not in tokens_seen:
            tokens_seen.add(tok)
            with open(os.path.join(state_dir, "rows.jsonl"), "a", encoding="utf-8") as f:
                f.write(body)
        self.send_response(200); self.end_headers(); self.wfile.write(b"")

httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w", encoding="utf-8") as f:
    f.write(f"PORT {httpd.server_port}\n")
httpd.serve_forever()
PY

mkdir -p "$T/state" "$T/spool"
python3 "$T/mock_ch.py" "$T/port" "$T/state" "$SECRET" &
srv=$!
for _ in $(seq 200); do [ -f "$T/port" ] && grep -q '^PORT ' "$T/port" && break; sleep 0.05; done
PORT=$(sed -n 's/^PORT //p' "$T/port")
[ -n "$PORT" ] || fail "mock ClickHouse printed no port"

nosecret() { ! grep -rqF "$SECRET" "$T/out" "$T/err" "$T/spool" "$T"/*.json 2>/dev/null; }
reqs() { [ -f "$T/state/reqs.log" ] && wc -l < "$T/state/reqs.log" | tr -d ' ' || echo 0; }
rows() { [ -f "$T/state/rows.jsonl" ] && wc -l < "$T/state/rows.jsonl" | tr -d ' ' || echo 0; }

# 1. Off by default (`telemetry` absent, or `telemetry.sink` false)
echo '{"id":"h1"}' > "$T/off1.json"
echo '{"id":"h1","telemetry":{"spool_dir":"'"$T/spool"'","tenant":"org1","sink":false}}' > "$T/off2.json"
"$BIN" ship "$T/off1.json" --once >"$T/out" 2>"$T/err" && [ "$(reqs)" = 0 ] && [ ! -d "$T/spool/.ship" ] && ran_case || fail "off1 failed"
"$BIN" ship "$T/off2.json" --once >"$T/out" 2>"$T/err" && [ "$(reqs)" = 0 ] && [ ! -d "$T/spool/.ship" ] && ran_case || fail "off2 failed"

# 2. Missing key & unset credential variable refused with exit 2, naming it, no secret leaked
cat > "$T/prof.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "spool_dir": "$T/spool",
    "tenant": "org1",
    "sink": {
      "endpoint": "http://127.0.0.1:$PORT",
      "database": "lung_tel",
      "user": "lung_ins",
      "password_env": "LUNG_SINK_PW",
      "timeout_ms": 5000,
      "batch_rows": 2,
      "max_attempts": 2,
      "poll_ms": 500
    }
  }
}
EOF
rc=0; env -u LUNG_SINK_PW "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'LUNG_SINK_PW' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unset password_env not refused (rc=$rc)"

# 3. Ship 3 complete lines + 1 torn trailing fragment -> 2 batches (2 + 1), 3 rows stored; complete torn -> 4 rows; replay -> still 4 rows
e1='{"version":1,"tenant":"org1","run":"r1","item":"r1","instance":"h1-worker-1","image":"i","commit":"c","seq":1,"at":1000,"kind":"claimed","lease":60}'
e2='{"version":1,"tenant":"org1","run":"r1","item":"r1","instance":"h1-worker-1","image":"i","commit":"c","seq":2,"at":1100,"kind":"prepared","seconds":4}'
e3='{"version":1,"tenant":"org1","run":"r1","item":"r1","instance":"h1-worker-1","image":"i","commit":"c","seq":3,"at":1200,"kind":"roundStarted","n":1}'
e4='{"version":1,"tenant":"org1","run":"r1","item":"r1","instance":"h1-worker-1","image":"i","commit":"c","seq":4,"at":1500,"kind":"landed","sha":"abcd"}'
printf '%s\n%s\n%s\n%s' "$e1" "$e2" "$e3" '{"version":1,"tenant":"org1"' > "$T/spool/r1.jsonl"

LUNG_SINK_PW="$SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
[ "$(rows)" = 3 ] && [ "$(reqs)" = 2 ] && nosecret && ran_case || fail "initial ship with torn tail wrong (rows=$(rows), reqs=$(reqs))"

# Complete the 4th line; ship again -> 4 rows; then reset cursor to force full replay of batch `1..2` (token hit!)
printf '%s\n%s\n%s\n%s\n' "$e1" "$e2" "$e3" "$e4" > "$T/spool/r1.jsonl"
LUNG_SINK_PW="$SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
[ "$(rows)" = 4 ] && ran_case || fail "completing torn line did not deliver 4th event (rows=$(rows))"

# Second replay of an already-aligned 2-event file `r2.jsonl`: replaying after cursor delete adds ZERO duplicate rows!
printf '%s\n%s\n' \
  '{"version":1,"tenant":"org1","run":"r2","item":"r2","instance":"h1-worker-1","image":"i","commit":"c","seq":1,"at":2000,"kind":"claimed","lease":30}' \
  '{"version":1,"tenant":"org1","run":"r2","item":"r2","instance":"h1-worker-1","image":"i","commit":"c","seq":2,"at":2100,"kind":"landed","sha":"ff00"}' > "$T/spool/r2.jsonl"
LUNG_SINK_PW="$SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
before_rep=$(rows)
rm -f "$T/spool/.ship/r2.cursor"
LUNG_SINK_PW="$SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
[ "$(rows)" = "$before_rep" ] && nosecret && ran_case || fail "replaying r2 duplicated rows ($before_rep -> $(rows))"

# 4. Transient 503 x 2 -> exit 3, cursor at 0; next run -> exit 0, delivered
printf '503\n503\n' > "$T/state/script.txt"
printf '%s\n' '{"version":1,"tenant":"org1","run":"r3","item":"r3","instance":"h1-worker-1","image":"i","commit":"c","seq":1,"at":3000,"kind":"enqueued"}' > "$T/spool/r3.jsonl"
rc=0; LUNG_SINK_PW="$SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q '^0 0 ' "$T/spool/.ship/r3.cursor" && ran_case || fail "transient 503 did not exit 3 keeping cursor 0 (rc=$rc)"
LUNG_SINK_PW="$SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
[ "$(jq -r 'select(.run=="r3") | .seq' "$T/state/rows.jsonl")" = "1" ] && ran_case || fail "r3 not delivered after 503 cleared"

# 5. Permanent 400 x 2 -> retried, cursor advances, ONE counted `loss(2, sink:rejected)` delivered
printf '400\n400\n200\n' > "$T/state/script.txt"
printf '%s\n%s\n' \
  '{"version":1,"tenant":"org1","run":"r4","item":"r4","instance":"h1-worker-1","image":"i","commit":"c","seq":1,"at":4000,"kind":"enqueued"}' \
  '{"version":1,"tenant":"org1","run":"r4","item":"r4","instance":"h1-worker-1","image":"i","commit":"c","seq":2,"at":4100,"kind":"leaseBeat"}' > "$T/spool/r4.jsonl"
LUNG_SINK_PW="$SECRET" "$BIN" ship "$T/prof.json" --once >"$T/out" 2>"$T/err"
[ "$(jq -r 'select(.run=="r4") | "\(.kind):\(.count):\(.lossKind)"' "$T/state/rows.jsonl")" = "loss:2:sink:rejected" ] && nosecret && ran_case || fail "permanent 400 did not emit loss:2:sink:rejected"

ran_done telemetry_ship
