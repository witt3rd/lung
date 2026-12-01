#!/usr/bin/env bash
# Offline process-boundary test of `lung-telemetry backup` (`LungSpec.TelemetryBackup`, `Lung.TelemetryBackup`).
# Runs the real `lung-telemetry` binary over the real HTTP substrate (`substrate/http.c`) against a local Python HTTP mock on a free port (`127.0.0.1:0`).
# Pins:
#   1. Flag off (`telemetry` absent, `telemetry` false, or `telemetry.backup` absent/`false`): exit 0, zero HTTP requests.
#   2. CLI, profile validation & secret discipline: bad flags, missing/invalid keys, unsafe paths, or unset `password_env` exit 2 without HTTP requests; secret never leaks.
#   3. Full backup (`--stamp`): sends `BACKUP DATABASE ... TO Disk(...) FORMAT JSONEachRow` with auth headers, decodes `JSONEachRow`, exits 0 with JSON summary.
#   4. Incremental async backup (`--stamp`, `--base`, `--async`): sends `SETTINGS base_backup = Disk(...) ASYNC`, exits 0 on `CREATING_BACKUP`.
#   5. Status lookup (`--status NAME`): sends `statusSql` with URL-encoded `param_name`, exits 0 on `BACKUP_CREATED`.
#   6. Store/backup failures: `BACKUP_FAILED`, empty body (not found), unknown status, and HTTP 500 all exit 3.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

BIN=$PWD/.lake/build/bin/lung-telemetry
T=$(mktemp -d "${TMPDIR:-/tmp}/test-tel-backup.XXXXXX")
srv=""
trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: telemetry_backup: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/  | /' "$T/err" >&2; exit 1; }

SECRET="s3cr3t-tel-backup-key-99c2"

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
        with open(os.path.join(state_dir, "reqs.log"), "a", encoding="utf-8") as f:
            f.write(json.dumps({
                "path": self.path,
                "database": qs.get("database", [""])[0],
                "param_name": qs.get("param_name", [None])[0],
                "user": u,
                "auth_ok": k == req_key,
                "sql": body,
            }) + "\n")
        if u != "tel_admin" or k != req_key:
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return
        resp_file = os.path.join(state_dir, "next_resp.json")
        if os.path.exists(resp_file):
            with open(resp_file, "r", encoding="utf-8") as f:
                spec = json.load(f)
            os.remove(resp_file)
            code = spec.get("code", 200)
            payload = spec.get("body", "").encode("utf-8")
            self.send_response(code); self.end_headers(); self.wfile.write(payload); return
        self.send_response(200); self.end_headers(); self.wfile.write(b"")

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
reqs() { [ -f "$T/state/reqs.log" ] && wc -l < "$T/state/reqs.log" | tr -d ' ' || echo 0; }
set_resp() {
  python3 - "$T/state/next_resp.json" "$1" "$2" <<'PY'
import json, sys
with open(sys.argv[1], "w", encoding="utf-8") as f:
    json.dump({"code": int(sys.argv[2]), "body": sys.argv[3]}, f)
PY
}

# 1. Off by default (`telemetry` absent, `telemetry` false, or `telemetry.backup` false)
echo '{"id":"h1"}' > "$T/off1.json"
echo '{"id":"h1","telemetry":false}' > "$T/off2.json"
echo '{"id":"h1","telemetry":{"backup":false}}' > "$T/off3.json"
"$BIN" backup "$T/off1.json" >"$T/out" 2>"$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "off1 failed"
"$BIN" backup "$T/off2.json" >"$T/out" 2>"$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "off2 failed"
"$BIN" backup "$T/off3.json" >"$T/out" 2>"$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "off3 failed"

# 2. CLI, profile validation & secret discipline (exit 2, zero HTTP requests)
cat > "$T/prof.json" <<EOF
{
  "id": "h1",
  "telemetry": {
    "backup": {
      "endpoint": "http://127.0.0.1:$PORT",
      "database": "tel_db",
      "user": "tel_admin",
      "password_env": "LUNG_BACKUP_PW",
      "timeout_ms": 5000,
      "disk": "nas_backups",
      "path_prefix": "lung/telemetry"
    }
  }
}
EOF

rc=0; "$BIN" backup "$T/prof.json" --bogus >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q '^usage: lung-telemetry backup' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "bad flag not refused (rc=$rc)"

echo '{"id":"h1","telemetry":{"backup":{"endpoint":"http://127.0.0.1:'"$PORT"'","database":"tel_db","user":"tel_admin","password_env":"LUNG_BACKUP_PW","timeout_ms":5000,"path_prefix":"lung/telemetry"}}}' > "$T/missing_disk.json"
rc=0; LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/missing_disk.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'telemetry.backup.disk' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "missing disk not refused (rc=$rc)"

rc=0; env -u LUNG_BACKUP_PW "$BIN" backup "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'LUNG_BACKUP_PW' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unset password_env not refused (rc=$rc)"

rc=0; LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --stamp "bad'stamp" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'backup.stamp' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unsafe stamp not refused (rc=$rc)"

rc=0; LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --stamp "ok" --base "bad/../base" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'backup.baseBackup' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unsafe base not refused (rc=$rc)"

# 3. Full backup (`--stamp`)
set_resp 200 '{"id":"b-1","name":"Disk(\u0027nas_backups\u0027, \u0027lung/telemetry/2026-11-24T000000Z\u0027)","status":"BACKUP_CREATED","error":"","start_time":"2026-11-24 00:00:00","end_time":"2026-11-24 00:00:12","total_size":"1048576","compressed_size":524288}'
LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --stamp "2026-11-24T000000Z" >"$T/out" 2>"$T/err"
[ "$(reqs)" = 1 ] &&
  [ "$(jq -r '.status' "$T/out")" = "BACKUP_CREATED" ] &&
  [ "$(jq -r '.total_size' "$T/out")" = "1048576" ] &&
  [ "$(jq -r '.compressed_size' "$T/out")" = "524288" ] &&
  [ "$(tail -n 1 "$T/state/reqs.log" | jq -r '.sql')" = "BACKUP DATABASE tel_db TO Disk('nas_backups', 'lung/telemetry/2026-11-24T000000Z') FORMAT JSONEachRow" ] &&
  [ "$(tail -n 1 "$T/state/reqs.log" | jq -r '.auth_ok')" = "true" ] &&
  nosecret && ran_case || fail "full backup failed"

# 4. Incremental async backup (`--stamp`, `--base`, `--async`)
set_resp 200 '{"id":"b-2","name":"Disk(\u0027nas_backups\u0027, \u0027lung/telemetry/2026-11-24T010000Z\u0027)","status":"CREATING_BACKUP","error":"","start_time":"2026-11-24 01:00:00","end_time":"","total_size":0,"compressed_size":0}'
LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --stamp "2026-11-24T010000Z" --base "lung/telemetry/2026-11-24T000000Z" --async >"$T/out" 2>"$T/err"
[ "$(reqs)" = 2 ] &&
  [ "$(jq -r '.status' "$T/out")" = "CREATING_BACKUP" ] &&
  [ "$(tail -n 1 "$T/state/reqs.log" | jq -r '.sql')" = "BACKUP DATABASE tel_db TO Disk('nas_backups', 'lung/telemetry/2026-11-24T010000Z') SETTINGS base_backup = Disk('nas_backups', 'lung/telemetry/2026-11-24T000000Z') ASYNC FORMAT JSONEachRow" ] &&
  nosecret && ran_case || fail "incremental async backup failed"

# 5. Status lookup (`--status NAME`)
set_resp 200 '{"id":"b-2","name":"Disk(\u0027nas_backups\u0027, \u0027lung/telemetry/2026-11-24T010000Z\u0027)","status":"BACKUP_CREATED","error":"","start_time":"2026-11-24 01:00:00","end_time":"2026-11-24 01:00:05","total_size":2048,"compressed_size":1024}'
LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --status "Disk('nas_backups', 'lung/telemetry/2026-11-24T010000Z')" >"$T/out" 2>"$T/err"
[ "$(reqs)" = 3 ] &&
  [ "$(jq -r '.status' "$T/out")" = "BACKUP_CREATED" ] &&
  [ "$(tail -n 1 "$T/state/reqs.log" | jq -r '.param_name')" = "Disk('nas_backups', 'lung/telemetry/2026-11-24T010000Z')" ] &&
  tail -n 1 "$T/state/reqs.log" | jq -r '.sql' | grep -q 'FROM system.backups WHERE name = {name:String}' &&
  nosecret && ran_case || fail "status lookup failed"

# 6. Failure modes (exit 3): BACKUP_FAILED, empty body (not found), unknown status, HTTP 500
set_resp 200 '{"id":"b-3","name":"x","status":"BACKUP_FAILED","error":"disk full","start_time":"2026-11-24 02:00:00","end_time":"2026-11-24 02:00:01","total_size":0,"compressed_size":0}'
rc=0; LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --stamp "s3" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && [ "$(jq -r '.status' "$T/out")" = "BACKUP_FAILED" ] && nosecret && ran_case || fail "BACKUP_FAILED did not exit 3 (rc=$rc)"

set_resp 200 ''
rc=0; LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --status "missing" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'backup status not found' "$T/err" && nosecret && ran_case || fail "empty status did not exit 3 (rc=$rc)"

set_resp 200 '{"id":"b-4","status":"UNKNOWN_STATE"}'
rc=0; LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --status "x" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'UNKNOWN_STATE' "$T/err" && nosecret && ran_case || fail "unknown status did not exit 3 (rc=$rc)"

set_resp 500 'internal error'
rc=0; LUNG_BACKUP_PW="$SECRET" "$BIN" backup "$T/prof.json" --stamp "s4" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'the store refused' "$T/err" && nosecret && ran_case || fail "HTTP 500 did not exit 3 (rc=$rc)"

ran_done telemetry_backup
