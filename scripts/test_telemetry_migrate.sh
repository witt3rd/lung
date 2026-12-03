#!/usr/bin/env bash
# Offline process-boundary test of `lung-telemetry migrate` (`LungSpec.TelemetryMigrate`, `Lung.TelemetryMigrate`).
# Runs the real `lung-telemetry` binary over the real HTTP substrate (`substrate/http.c`) against a local Python HTTP mock on a free port (`127.0.0.1:0`).
# Pins:
#   1. CLI validation & missing/invalid profile: bad flags, bad `--adopt`, or missing/corrupt profile exit 2 with zero HTTP requests.
#   2. Profile validation & secret discipline: missing/bad keys, `sameCredential` (user or `password_env` matching `telemetry.sink`), `agentScope` (`password_env` in `agent_env`), or unset `password_env` exit 2 without HTTP requests; secret never leaks.
#   3. Migration directory validation: missing dir or `.sql` file without leading number exits 2 with zero HTTP requests.
#   4. End-to-end apply from empty store, comment stripping, statement splitting, `param_database`/`param_ttl_days`/`param_number`/`param_hash`, auth headers, and idempotent re-run (`up to date`).
#   5. `--dry-run` (both empty store without creating `schema_migrations` and partially-applied store) and `--adopt N` (both `--dry-run` and real adoption without executing adopted SQL).
#   6. Plan refusals (`mismatch`, `gap`, `duplicate`, `missingFile`, `outOfOrder`, `adoptUnknown`, `badStore`) exit 2 without recording.
#   7. Store failures (HTTP 500 on probe and statement rejection mid-migration) exit 3 without recording the failed migration.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

BIN=$PWD/.lake/build/bin/lung-telemetry
T=$(mktemp -d "${TMPDIR:-/tmp}/test-tel-migrate.XXXXXX")
srv=""
trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: telemetry_migrate: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/  | /' "$T/err" >&2; exit 1; }

ADMIN_SECRET="s3cr3t-tel-migrate-admin-77d1"
SINK_SECRET="s3cr3t-tel-migrate-sink-33a9"

cat > "$T/mock_ch.py" <<'PY'
import http.server, json, os, sys, urllib.parse

port_file, state_dir, req_key = sys.argv[1:4]
state_path = os.path.join(state_dir, "store.json")

def load_state():
    if os.path.exists(state_path):
        with open(state_path, "r", encoding="utf-8") as f:
            return json.load(f)
    return {"exists": False, "rows": [], "applied_sql": [], "fail_sql": None, "next_code": None, "bad_rows": False}

def save_state(st):
    with open(state_path, "w", encoding="utf-8") as f:
        json.dump(st, f)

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
            "param_database": qs.get("param_database", [""])[0],
            "param_ttl_days": qs.get("param_ttl_days", [""])[0],
            "param_number": qs.get("param_number", [None])[0],
            "param_hash": qs.get("param_hash", [None])[0],
            "user": u,
            "auth_ok": k == req_key,
            "sql": body,
        }
        with open(os.path.join(state_dir, "reqs.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        if u != "tel_admin" or k != req_key:
            self.send_response(401); self.end_headers(); self.wfile.write(b"unauthorized"); return

        st = load_state()
        if st.get("next_code") is not None:
            code = st["next_code"]
            st["next_code"] = None
            save_state(st)
            self.send_response(code); self.end_headers(); self.wfile.write(f"injected {code}".encode()); return

        if st.get("fail_sql") and st["fail_sql"] in body:
            self.send_response(500); self.end_headers(); self.wfile.write(b"syntax or execution error"); return

        if "FROM system.tables" in body and "schema_migrations" in body:
            out = b"1\n" if st["exists"] else b"0\n"
            self.send_response(200); self.end_headers(); self.wfile.write(out); return

        if body.startswith("CREATE DATABASE IF NOT EXISTS"):
            self.send_response(200); self.end_headers(); self.wfile.write(b""); return

        if body.startswith("CREATE TABLE IF NOT EXISTS") and "schema_migrations" in body:
            st["exists"] = True
            save_state(st)
            self.send_response(200); self.end_headers(); self.wfile.write(b""); return

        if body.startswith("SELECT number, hash FROM") and "schema_migrations" in body:
            if st.get("bad_rows"):
                self.send_response(200); self.end_headers(); self.wfile.write(b"{not-json\n"); return
            lines = "".join(json.dumps({"number": r["number"], "hash": r["hash"]}) + "\n" for r in sorted(st["rows"], key=lambda x: x["number"]))
            self.send_response(200); self.end_headers(); self.wfile.write(lines.encode("utf-8")); return

        if body.startswith("INSERT INTO") and "schema_migrations" in body:
            num = int(qs["param_number"][0])
            h = qs["param_hash"][0]
            st["rows"].append({"number": num, "hash": h})
            save_state(st)
            self.send_response(200); self.end_headers(); self.wfile.write(b""); return

        st["applied_sql"].append(body)
        save_state(st)
        self.send_response(200); self.end_headers(); self.wfile.write(b"")

httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w", encoding="utf-8") as f:
    f.write(f"PORT {httpd.server_port}\n")
httpd.serve_forever()
PY

mkdir -p "$T/state"
python3 "$T/mock_ch.py" "$T/port" "$T/state" "$ADMIN_SECRET" &
srv=$!
for _ in $(seq 200); do [ -f "$T/port" ] && grep -q '^PORT ' "$T/port" && break; sleep 0.05; done
PORT=$(sed -n 's/^PORT //p' "$T/port")
[ -n "$PORT" ] || fail "mock ClickHouse printed no port"

nosecret() {
  ! grep -rqF "$ADMIN_SECRET" "$T/out" "$T/err" "$T"/*.json 2>/dev/null &&
  ! grep -rqF "$SINK_SECRET" "$T/out" "$T/err" "$T"/*.json 2>/dev/null
}
reqs() { [ -f "$T/state/reqs.jsonl" ] && wc -l < "$T/state/reqs.jsonl" | tr -d ' ' || echo 0; }
reset_store() {
  rm -f "$T/state/store.json" "$T/state/reqs.jsonl"
}
set_store() {
  python3 - "$T/state/store.json" "$1" <<'PY'
import json, sys
with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write(sys.argv[2])
PY
}

# Prepare valid migrations dir
mkdir -p "$T/migs"
cat > "$T/migs/0001-events.sql" <<'SQL'
-- header comment
CREATE TABLE IF NOT EXISTS {database:Identifier}.events (
  id UInt64
) ENGINE = MergeTree ORDER BY id
TTL now() + INTERVAL {ttl_days:UInt32} DAY;

CREATE TABLE IF NOT EXISTS {database:Identifier}.events_2 (
  id UInt64
) ENGINE = MergeTree ORDER BY id;
SQL
cat > "$T/migs/0002-mv.sql" <<'SQL'
CREATE MATERIALIZED VIEW IF NOT EXISTS {database:Identifier}.mv_events
AS SELECT id FROM {database:Identifier}.events;
SQL
echo "ignored note" > "$T/migs/README.md"

H1=$(sha256sum "$T/migs/0001-events.sql" | cut -d' ' -f1)
H2=$(sha256sum "$T/migs/0002-mv.sql" | cut -d' ' -f1)

cat > "$T/prof.json" <<EOF
{
  "id": "h1",
  "agent_env": {
    "AGENT_ONLY_VAR": "1"
  },
  "telemetry": {
    "sink": {
      "endpoint": "http://127.0.0.1:$PORT",
      "database": "tel_db",
      "user": "lung_ingest",
      "password_env": "LUNG_SINK_PW",
      "timeout_ms": 5000,
      "batch_rows": 10,
      "max_attempts": 2,
      "poll_ms": 500
    },
    "migrate": {
      "endpoint": "http://127.0.0.1:$PORT",
      "database": "tel_db",
      "user": "tel_admin",
      "password_env": "LUNG_MIG_PW",
      "timeout_ms": 5000,
      "ttl_days": 30,
      "migrations_dir": "$T/migs"
    }
  }
}
EOF

# 1. CLI validation & missing/invalid profile -> exit 2, zero HTTP requests
rc=0; "$BIN" migrate --bogus >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q '^usage: lung-telemetry migrate' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unknown flag not refused (rc=$rc)"

rc=0; "$BIN" migrate "$T/prof.json" --adopt >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q '^usage: lung-telemetry migrate' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "bare --adopt not refused (rc=$rc)"

rc=0; "$BIN" migrate "$T/prof.json" --adopt nope >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q '^usage: lung-telemetry migrate' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "non-nat --adopt not refused (rc=$rc)"

rc=0; "$BIN" migrate "$T/nonexistent.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'missing or not valid JSON' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "missing profile not refused (rc=$rc)"

echo '{bad json' > "$T/bad.json"
rc=0; "$BIN" migrate "$T/bad.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'missing or not valid JSON' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "invalid JSON profile not refused (rc=$rc)"

# 2. Profile validation & secret discipline -> exit 2, zero HTTP requests
echo '{"id":"h1"}' > "$T/no_mig.json"
rc=0; "$BIN" migrate "$T/no_mig.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'telemetry.migrate' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "missing telemetry.migrate not refused (rc=$rc)"

sed 's/"ttl_days": 30,/"ttl_days": 0,/' "$T/prof.json" > "$T/bad_ttl.json"
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/bad_ttl.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'telemetry.migrate.ttl_days' "$T/err" && [ "$(reqs)" = 0 ] && nosecret && ran_case || fail "zero ttl_days not refused (rc=$rc)"

sed 's/"LUNG_MIG_PW"/"LUNG_SINK_PW"/' "$T/prof.json" > "$T/same_pw_env.json"
rc=0; LUNG_SINK_PW="$SINK_SECRET" "$BIN" migrate "$T/same_pw_env.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'shipper'\''s credential' "$T/err" && [ "$(reqs)" = 0 ] && nosecret && ran_case || fail "same password_env as sink not refused (rc=$rc)"

sed 's/"tel_admin"/"lung_ingest"/' "$T/prof.json" > "$T/same_user.json"
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/same_user.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'shipper'\''s credential' "$T/err" && [ "$(reqs)" = 0 ] && nosecret && ran_case || fail "same user as sink not refused (rc=$rc)"

sed 's/"LUNG_MIG_PW"/"AGENT_ONLY_VAR"/' "$T/prof.json" > "$T/agent_env_pw.json"
rc=0; AGENT_ONLY_VAR="$ADMIN_SECRET" "$BIN" migrate "$T/agent_env_pw.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'agent_env' "$T/err" && [ "$(reqs)" = 0 ] && nosecret && ran_case || fail "password_env in agent_env not refused (rc=$rc)"

rc=0; env -u LUNG_MIG_PW "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'LUNG_MIG_PW' "$T/err" && [ "$(reqs)" = 0 ] && ran_case || fail "unset password_env not refused (rc=$rc)"

# 3. Migration directory validation -> non-zero exit, zero HTTP requests
sed "s|$T/migs|$T/missing-dir|" "$T/prof.json" > "$T/missing_dir.json"
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/missing_dir.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" -ne 0 ] && [ "$(reqs)" = 0 ] && nosecret && ran_case || fail "missing migrations_dir not refused (rc=$rc)"

mkdir -p "$T/bad_migs"
echo "SELECT 1;" > "$T/bad_migs/init.sql"
sed "s|$T/migs|$T/bad_migs|" "$T/prof.json" > "$T/bad_name.json"
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/bad_name.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'does not start with a number' "$T/err" && [ "$(reqs)" = 0 ] && nosecret && ran_case || fail "non-numbered sql file not refused (rc=$rc)"

# 4. --dry-run on empty store: prints plan, sends only existsSql, does NOT create schema_migrations
reset_store
LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" --dry-run >"$T/out" 2>"$T/err"
[ "$(reqs)" = 1 ] &&
  [ "$(sed -n '1p' "$T/out")" = "apply 1 $H1" ] &&
  [ "$(sed -n '2p' "$T/out")" = "apply 2 $H2" ] &&
  [ ! -f "$T/state/store.json" ] &&
  nosecret && ran_case || fail "--dry-run on empty store failed"

# 5. Apply from empty store + idempotent re-run + LUNG_HOST_PROFILE fallback
reset_store
LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err"
[ "$(sed -n '1p' "$T/out")" = "apply 1 $H1" ] &&
  [ "$(sed -n '2p' "$T/out")" = "apply 2 $H2" ] &&
  jq -e --arg h1 "$H1" --arg h2 "$H2" '
    .exists == true and
    (.rows | length) == 2 and
    .rows[0].number == 1 and .rows[0].hash == $h1 and
    .rows[1].number == 2 and .rows[1].hash == $h2 and
    (.applied_sql | length) == 3 and
    (.applied_sql[0] | contains("header comment") | not)
  ' "$T/state/store.json" >/dev/null &&
  tail -n 1 "$T/state/reqs.jsonl" | jq -e --arg h2 "$H2" '
    .auth_ok == true and
    .user == "tel_admin" and
    .param_database == "tel_db" and
    .param_ttl_days == "30" and
    .param_number == "2" and
    .param_hash == $h2
  ' >/dev/null &&
  nosecret && ran_case || fail "apply from empty store failed"

before_reqs=$(reqs)
LUNG_HOST_PROFILE="$T/prof.json" LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate >"$T/out" 2>"$T/err"
after_reqs=$(reqs)
[ "$((after_reqs - before_reqs))" = 2 ] &&
  [ "$(cat "$T/out")" = "up to date" ] &&
  nosecret && ran_case || fail "idempotent re-run / LUNG_HOST_PROFILE failed"

LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" --dry-run >"$T/out" 2>"$T/err"
[ "$(cat "$T/out")" = "up to date" ] && nosecret && ran_case || fail "--dry-run up to date failed"

# 6. --adopt N (--dry-run and real apply)
cat > "$T/migs/0003-idx.sql" <<'SQL'
ALTER TABLE {database:Identifier}.events ADD INDEX idx_id id TYPE minmax GRANULARITY 4;
SQL
H3=$(sha256sum "$T/migs/0003-idx.sql" | cut -d' ' -f1)

reset_store
LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" --dry-run --adopt 2 >"$T/out" 2>"$T/err"
[ "$(sed -n '1p' "$T/out")" = "adopt 1 $H1" ] &&
  [ "$(sed -n '2p' "$T/out")" = "adopt 2 $H2" ] &&
  [ "$(sed -n '3p' "$T/out")" = "apply 3 $H3" ] &&
  [ ! -f "$T/state/store.json" ] &&
  nosecret && ran_case || fail "--dry-run --adopt 2 failed"

LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" --adopt 2 >"$T/out" 2>"$T/err"
[ "$(sed -n '1p' "$T/out")" = "adopt 1 $H1" ] &&
  [ "$(sed -n '2p' "$T/out")" = "adopt 2 $H2" ] &&
  [ "$(sed -n '3p' "$T/out")" = "apply 3 $H3" ] &&
  jq -e --arg h1 "$H1" --arg h2 "$H2" --arg h3 "$H3" '
    (.rows | length) == 3 and
    .rows[0].hash == $h1 and .rows[1].hash == $h2 and .rows[2].hash == $h3 and
    (.applied_sql | length) == 0
  ' "$T/state/store.json" >/dev/null &&
  nosecret && ran_case || fail "--adopt 2 real apply failed"

# --adopt unknown number -> exit 2
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" --adopt 99 >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q -- '--adopt 99: no unapplied migration has that number' "$T/err" && nosecret && ran_case || fail "adoptUnknown not refused (rc=$rc)"

# 7. Plan refusals (mismatch, gap, duplicate, missingFile, outOfOrder, badStore) -> exit 2
# mismatch
echo "-- edited" >> "$T/migs/0001-events.sql"
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'applied migration 1 was edited' "$T/err" && nosecret && ran_case || fail "mismatch not refused (rc=$rc)"

# missingFile
rm -f "$T/migs/0003-idx.sql"
# restore 0001 first
cat > "$T/migs/0001-events.sql" <<'SQL'
-- header comment
CREATE TABLE IF NOT EXISTS {database:Identifier}.events (
  id UInt64
) ENGINE = MergeTree ORDER BY id
TTL now() + INTERVAL {ttl_days:UInt32} DAY;

CREATE TABLE IF NOT EXISTS {database:Identifier}.events_2 (
  id UInt64
) ENGINE = MergeTree ORDER BY id;
SQL
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'migration 3 is applied but has no file' "$T/err" && nosecret && ran_case || fail "missingFile not refused (rc=$rc)"

# outOfOrder (store has [2], files have [1, 2])
set_store "{\"exists\":true,\"rows\":[{\"number\":2,\"hash\":\"$H2\"}],\"applied_sql\":[]}"
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'migration 2 is applied but an earlier one never was' "$T/err" && nosecret && ran_case || fail "outOfOrder not refused (rc=$rc)"

# gap (files have [1, 3])
rm -f "$T/migs/0002-mv.sql"
echo "SELECT 3;" > "$T/migs/0003-gap.sql"
reset_store
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'jump from 1 to 3' "$T/err" && nosecret && ran_case || fail "gap not refused (rc=$rc)"

# duplicate (files have [1, 1])
rm -f "$T/migs/0003-gap.sql"
echo "SELECT 1;" > "$T/migs/0001-dup.sql"
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'number 1 appears twice' "$T/err" && nosecret && ran_case || fail "duplicate not refused (rc=$rc)"
rm -f "$T/migs/0001-dup.sql"

# badStore
set_store '{"exists":true,"rows":[],"applied_sql":[],"bad_rows":true}'
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'not {number, hash}' "$T/err" && nosecret && ran_case || fail "badStore not refused (rc=$rc)"

# 8. Store failures (exit 3)
# HTTP 500 on probe
set_store '{"exists":false,"rows":[],"applied_sql":[],"next_code":500}'
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] && grep -q 'the store refused' "$T/err" && [ ! -s "$T/out" ] && nosecret && ran_case || fail "HTTP 500 probe did not exit 3 (rc=$rc)"

# Mid-migration failure: 0001 succeeds & is recorded, 0002 fails & is NOT recorded
cat > "$T/migs/0002-fail.sql" <<'SQL'
CREATE TABLE broken_stmt;
SQL
set_store '{"exists":false,"rows":[],"applied_sql":[],"fail_sql":"broken_stmt"}'
rc=0; LUNG_MIG_PW="$ADMIN_SECRET" "$BIN" migrate "$T/prof.json" >"$T/out" 2>"$T/err" || rc=$?
[ "$rc" = 3 ] &&
  grep -q 'migration 2 stopped (nothing recorded for it)' "$T/err" &&
  [ "$(cat "$T/out")" = "apply 1 $H1" ] &&
  jq -e --arg h1 "$H1" '(.rows | length) == 1 and .rows[0].number == 1 and .rows[0].hash == $h1' "$T/state/store.json" >/dev/null &&
  nosecret && ran_case || fail "mid-migration failure did not stop cleanly at 2 (rc=$rc)"

ran_done telemetry_migrate
