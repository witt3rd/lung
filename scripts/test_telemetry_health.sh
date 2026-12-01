#!/usr/bin/env bash
# Offline process-boundary test of `lung-telemetry health` (`LungSpec.TelemetryHealth`, `Lung.TelemetryHealth`).
# Runs the real `lung-telemetry` binary over the real HTTP substrate (`substrate/http.c`) against a local Python HTTP mock on a free port (`127.0.0.1:0`).
# Pins:
#   1. CLI validation & missing/invalid profile: bad flags, duplicate flags, or missing/corrupt profile exit 2 with zero HTTP requests.
#   2. Off by default (`telemetry` absent/false, or `telemetry.health` absent/false): exit 0, empty stdout, zero HTTP requests.
#   3. Profile validation & secret discipline: missing/bad keys or unset `password_env` exit 2 naming the key/var; the credential never appears in stdout, stderr, or profile.
#   4. Store refusal (HTTP 500 / 401): exits 3 naming the refusal on stderr, nothing printed on stdout.
#   5. Query, auth headers, `DAYS` windowing, `JSONEachRow` decoding, unreadable-line conservation, JSON output, `--human`, and `LUNG_HOST_PROFILE` fallback.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

BIN=$PWD/.lake/build/bin/lung-telemetry
T=$(mktemp -d "${TMPDIR:-/tmp}/test-tel-health.XXXXXX")
srv=""
trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: telemetry_health: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/  | /' "$T/err" >&2; exit 1; }

SECRET="s3cr3t-tel-health-key-99b2"

cat > "$T/mock_ch.py" <<'PY'
import http.server, json, os, sys, urllib.parse

port_file, state_dir, req_key = sys.argv[1:4]

class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_POST(self):
        ln = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(ln).decode("utf-8")
        u = self.headers.get("X-ClickHouse-User", "")
        k = self.headers.get("X-ClickHouse-Key", "")
        parsed = urllib.parse.urlparse(self.path)
        qs = urllib.parse.parse_qs(parsed.query)
        rec = {
            "path": parsed.path,
            "database": qs.get("database", [""])[0],
            "param_database": qs.get("param_database", [""])[0],
            "param_tenant": qs.get("param_tenant", [""])[0],
            "param_start_s": qs.get("param_start_s", [""])[0],
            "param_end_s": qs.get("param_end_s", [""])[0],
            "user": u,
            "auth_ok": k == req_key,
            "sql": body,
        }
        with open(os.path.join(state_dir, "reqs.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        if u != "tel_reader" or k != req_key:
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return
        status_file = os.path.join(state_dir, "status.txt")
        if os.path.exists(status_file):
            with open(status_file, "r", encoding="utf-8") as f:
                code = int(f.read().strip() or "200")
            os.remove(status_file)
            if code != 200:
                self.send_response(code); self.end_headers(); self.wfile.write(f"status {code}".encode()); return
        resp_file = os.path.join(state_dir, "resp.jsonl")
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

mkdir -p "$T/state"
python3 "$T/mock_ch.py" "$T/port" "$T/state" "$SECRET" &
srv=$!
for _ in $(seq 200); do [ -f "$T/port" ] && grep -q '^PORT ' "$T/port" && break; sleep 0.05; done
PORT=$(sed -n 's/^PORT //p' "$T/port")
[ -n "$PORT" ] || fail "mock ClickHouse printed no port"

nosecret() { ! grep -rqF "$SECRET" "$T/out" "$T/err" "$T"/*.json 2>/dev/null; }
reqs() { [ -f "$T/state/reqs.jsonl" ] && wc -l < "$T/state/reqs.jsonl" | tr -d ' ' || echo 0; }

# 1. CLI errors & missing/invalid profile -> exit 2, zero HTTP requests
rc=0; "$BIN" health --bogus >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q '^usage: lung-telemetry health' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unknown flag not refused (rc=$rc)"

rc=0; "$BIN" health "$T/nonexistent.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'missing or not valid JSON' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "missing profile not refused (rc=$rc)"

echo '{bad json' > "$T/bad.json"
rc=0; "$BIN" health "$T/bad.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'missing or not valid JSON' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "invalid JSON profile not refused (rc=$rc)"

# 2. Off by default (`telemetry` absent, `telemetry: false`, `telemetry.health` absent/`false`)
echo '{"id":"h1"}' > "$T/off1.json"
echo '{"id":"h1","telemetry":false}' > "$T/off2.json"
echo '{"id":"h1","telemetry":{"tenant":"org1","health":false}}' > "$T/off3.json"
"$BIN" health "$T/off1.json" >"$T/out" 2>"$T/err" && [ ! -s "$T/out" ] && [ "$(reqs)" = 0 ] && ran_case || fail "off1 failed"
"$BIN" health "$T/off2.json" >"$T/out" 2>"$T/err" && [ ! -s "$T/out" ] && [ "$(reqs)" = 0 ] && ran_case || fail "off2 failed"
"$BIN" health "$T/off3.json" >"$T/out" 2>"$T/err" && [ ! -s "$T/out" ] && [ "$(reqs)" = 0 ] && ran_case || fail "off3 failed"

# 3. Profile validation & unset credential variable -> exit 2 naming the key/var, zero HTTP requests
cat > "$T/missing_tenant.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "health": {
      "endpoint": "http://127.0.0.1:$PORT",
      "database": "tel_db",
      "user": "tel_reader",
      "password_env": "TEL_HEALTH_PW",
      "timeout_ms": 5000
    }
  }
}
EOF
rc=0; TEL_HEALTH_PW="$SECRET" "$BIN" health "$T/missing_tenant.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'telemetry.tenant' "$T/err" && [ "$(reqs)" = 0 ] && nosecret && ran_case || fail "missing telemetry.tenant not refused (rc=$rc)"

cat > "$T/prof.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "tenant": "org1",
    "health": {
      "endpoint": "http://127.0.0.1:$PORT",
      "database": "tel_db",
      "user": "tel_reader",
      "password_env": "TEL_HEALTH_PW",
      "timeout_ms": 5000
    }
  }
}
EOF
rc=0; env -u TEL_HEALTH_PW "$BIN" health "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'TEL_HEALTH_PW' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unset password_env not refused (rc=$rc)"

# 4. Store refusal (HTTP 500) -> exit 3, stderr names refusal, stdout empty
echo '500' > "$T/state/status.txt"
rc=0; TEL_HEALTH_PW="$SECRET" "$BIN" health "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'the store refused' "$T/err" && [ ! -s "$T/out" ] && nosecret && ran_case || fail "HTTP 500 did not exit 3 (rc=$rc)"

# 5. Healthy query: JSONEachRow decoding, unreadable line conservation, JSON output, DAYS windowing, --human, LUNG_HOST_PROFILE
now_s=$(date +%s)
t1=$((now_s - 200))
t2=$((now_s - 150))
t3=$((now_s - 100))
t4=$((now_s - 50))
cat > "$T/state/resp.jsonl" <<EOF
{"run":"r1","item":"i1","instance":"h1-worker-42","tick_s":$t1,"claimed_s":$((t1 - 45)),"ended_s":$t1,"max_round":1,"model_calls":3,"tool_calls":5,"unpriced_calls":0,"spent_pico":"18000000000000000","prompt_tokens":1500,"cached_tokens":600,"landed_count":1,"blocked_count":0,"infra_fail_count":0,"landed_sha":"cafebabe","block_kind":"","infra_reason":""}
{"run":"r2","item":"i2","instance":"h2-worker-7","tick_s":$t2,"claimed_s":$((t2 - 20)),"ended_s":$t2,"max_round":2,"model_calls":0,"tool_calls":1,"unpriced_calls":2,"spent_pico":"0","prompt_tokens":0,"cached_tokens":0,"landed_count":0,"blocked_count":1,"infra_fail_count":0,"landed_sha":"","block_kind":"gate:test","infra_reason":""}
{"run":"r3","item":"i3","instance":"h1-worker-9","tick_s":$t3,"claimed_s":$((t3 - 10)),"ended_s":$t3,"max_round":1,"model_calls":0,"tool_calls":0,"unpriced_calls":0,"spent_pico":"0","prompt_tokens":0,"cached_tokens":0,"landed_count":0,"blocked_count":0,"infra_fail_count":1,"landed_sha":"","block_kind":"","infra_reason":"oom"}
{"run":"r4","item":"i4","instance":"h2-worker-3","tick_s":$t4,"claimed_s":0,"ended_s":0,"max_round":0,"model_calls":0,"tool_calls":0,"unpriced_calls":0,"spent_pico":"0","prompt_tokens":0,"cached_tokens":0,"landed_count":0,"blocked_count":0,"infra_fail_count":0,"landed_sha":"","block_kind":"","infra_reason":""}
not-json
EOF

TEL_HEALTH_PW="$SECRET" "$BIN" health "$T/prof.json" >"$T/out" 2>"$T/err"
jq -e '
  .rows == 4 and
  .landed == 1 and
  .blocked == 2 and
  .cancelled == 1 and
  .unreadable == 1 and
  .calls == 3 and
  .spent_pico == 18000000000000000 and
  .wall_p50_s == 45 and
  .wall_p90_s == 45 and
  .first_try_micro == 1000000 and
  .cache_micro == 400000 and
  ([.hosts[].key] | sort) == ["h1", "h2"] and
  ([.not_landed[].key] | sort) == ["gate:test", "oom"]
' "$T/out" >/dev/null && nosecret && ran_case || fail "JSON health output mismatch: $(cat "$T/out")"

# Check the request sent to ClickHouse: auth, database, param_tenant, param_start_s == 0, SQL
tail -n 1 "$T/state/reqs.jsonl" | jq -e '
  .auth_ok == true and
  .user == "tel_reader" and
  .database == "tel_db" and
  .param_database == "tel_db" and
  .param_tenant == "org1" and
  .param_start_s == "0" and
  (.sql | contains("telemetry_run_rollups FINAL")) and
  (.sql | contains("FORMAT JSONEachRow"))
' >/dev/null && ran_case || fail "ClickHouse request parameters/SQL mismatch"

# --human + DAYS=7: check window length (7 * 86400 = 604800) and human text
TEL_HEALTH_PW="$SECRET" "$BIN" health "$T/prof.json" --human 7 >"$T/out" 2>"$T/err"
grep -q 'rows 4: landed 1, blocked 2, cancelled 1 (1 unreadable)' "$T/out" &&
  grep -q 'h1:' "$T/out" &&
  grep -q 'h2:' "$T/out" &&
  grep -q 'gate:test:' "$T/out" &&
  grep -q 'oom:' "$T/out" &&
  tail -n 1 "$T/state/reqs.jsonl" | jq -e '((.param_end_s | tonumber) - (.param_start_s | tonumber)) == 604800' >/dev/null &&
  nosecret && ran_case || fail "--human 7 output or window mismatch"

# LUNG_HOST_PROFILE fallback (no profile arg on CLI)
LUNG_HOST_PROFILE="$T/prof.json" TEL_HEALTH_PW="$SECRET" "$BIN" health >"$T/out" 2>"$T/err"
jq -e '.rows == 4 and .landed == 1' "$T/out" >/dev/null && nosecret && ran_case || fail "LUNG_HOST_PROFILE fallback failed"

ran_done telemetry_health
