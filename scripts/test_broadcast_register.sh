#!/usr/bin/env bash
# Offline process-boundary test of `Lung.OnboardMain` `broadcast-register` subcommand
# (`Lung.BroadcastClient`, `LungSpec.BroadcastConfig`):
# 1. Create when absent (ClickHouse + S3, `--json` and human):
#    issues `GET` then `POST /api/v1/observability/destinations`, exits 0, reports `status: "created"`,
#    and never embeds raw management secrets in the POST payload.
# 2. Idempotent re-registration (`--json` and human):
#    when an active matching destination exists, exits 0 with `status: "already_registered"` and zero `POST`s.
# 3. Pre-flight inline-secret refusal (`sk-...` / `tls=false`) and missing secret env ref:
#    fail closed with exit 2 and zero HTTP requests.
# 4. Conflict refusal: active destination with same name and different targetKey exits 2 with zero `POST`s.
# 5. Secret redaction: HTTP 500 echoing the Bearer token exits 2 with `<redacted>` and never leaks the secret.
# 6. Usage errors (missing `<config.json>`, disallowed `--profile`): exit 2.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-broadcast-register.XXXXXX")
SRV_PID=""
cleanup() {
  [ -n "$SRV_PID" ] && kill "$SRV_PID" 2>/dev/null || true
  rm -rf -- "$T"
}
trap cleanup EXIT

fail() {
  echo "tier1: broadcast_register: $1" >&2
  [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2
  [ ! -f "$T/out" ] || sed 's/^/     > /' "$T/out" >&2
  exit 1
}

mkdir -p "$T/state"

# Build Lung.OnboardExe and link a temporary `lung-onboard` binary (unwired in lakefile.lean)
lake build Lung.OnboardExe:c.o.export > "$T/build.out" 2> "$T/err" || { cat "$T/build.out" >&2; fail "lake build Lung.OnboardExe:c.o.export failed"; }
python3 - "$PWD" .lake/build/bin/lung-check.rsp "$PWD/.lake/build/ir/Lung/OnboardExe.c.o.export" "$T/link2.rsp" <<'PY'
import re, sys
pwd, rsp_path, exe_obj, out_path = sys.argv[1:]
out = [f'"{exe_obj}"']
for line in open(rsp_path):
    s = line.rstrip('\n')
    if '/Lung/Check.c.o' in s:
        continue
    s = re.sub(r'^"[^"]+?(/(\.lake|vendor)/)', f'"{pwd}\\1', s)
    out.append(s)
with open(out_path, 'w') as f:
    f.write('\n'.join(out) + '\n')
PY
leanc -Wl,--allow-multiple-definition -o "$T/lung-onboard" @"$T/link2.rsp" > "$T/link.out" 2> "$T/err" || { cat "$T/link.out" >&2; fail "leanc link of lung-onboard failed"; }

# Initial mock server state
echo "[]" > "$T/state/destinations.json"

# Ephemeral Python mock OpenRouter Broadcast HTTP server on 127.0.0.1:0
python3 - "$T/port" "$T/state" <<'PY' &
import http.server, json, os, sys

port_file, state_dir = sys.argv[1], sys.argv[2]
log_file = os.path.join(state_dir, "http.log")
dest_file = os.path.join(state_dir, "destinations.json")
fail_file = os.path.join(state_dir, "fail_echo")

class Handler(http.server.BaseHTTPRequestHandler):
    def _check_fail(self):
        if os.path.exists(fail_file):
            auth = self.headers.get("Authorization", "")
            tok = auth.replace("Bearer ", "")
            body = f"upstream rejected key {tok}".encode()
            self.send_response(500)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return True
        return False

    def do_GET(self):
        with open(log_file, "a") as f:
            f.write(f"GET {self.path} auth={self.headers.get('Authorization', '')} ws={self.headers.get('X-Workspace-Id', '')}\n")
        if self._check_fail():
            return
        with open(dest_file) as f:
            data = json.load(f)
        body = json.dumps({"data": data}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        n = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(n).decode("utf-8", "replace")
        with open(log_file, "a") as f:
            f.write(f"POST {self.path} {raw}\n")
        if self._check_fail():
            return
        req = json.loads(raw)
        with open(dest_file) as f:
            data = json.load(f)
        new_id = f"dest-{req['type']}-{len(data) + 1}"
        item = {
            "id": new_id,
            "name": req["name"],
            "type": req["type"],
            "active": True,
            "config": req["config"],
        }
        data.append(item)
        with open(dest_file, "w") as f:
            json.dump(data, f)
        body = json.dumps({"data": item}).encode()
        self.send_response(201)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass

srv = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w") as f:
    f.write(str(srv.server_port))
srv.serve_forever()
PY
SRV_PID=$!

for _ in $(seq 1 50); do
  [ -s "$T/port" ] && break
  sleep 0.05
done
PORT=$(cat "$T/port")
[ -n "$PORT" ] || fail "mock HTTP server did not write port"

SECRET_VAL="or-mgmt-secret-xyz"

write_ch_cfg() {
  local out="$1" mgmt_ref="$2" tls="${3:-true}"
  jq -cn \
    --arg url "http://127.0.0.1:$PORT/api/v1" \
    --arg mgmt "$mgmt_ref" \
    --argjson tls "$tls" \
    '{
      name: "factory-traces-ch",
      api_endpoint: $url,
      workspace_id: "ws-factory",
      management_key_ref: $mgmt,
      type: "clickhouse",
      sampling_rate_permille: 1000,
      privacy_mode: "full",
      config: {
        endpoint: "https://ch.example:8443",
        database: "default",
        table: "OPENROUTER_TRACES",
        user: "broadcast_writer",
        secret_ref: "CH_BROADCAST_SECRET",
        tls: $tls
      }
    }' > "$out"
}

write_s3_cfg() {
  local out="$1"
  jq -cn \
    --arg url "http://127.0.0.1:$PORT/api/v1" \
    '{
      name: "factory-traces-r2",
      api_endpoint: $url,
      workspace_id: "ws-factory",
      management_key_ref: "TEST_OR_MGMT_KEY",
      type: "s3",
      config: {
        endpoint: "https://r2.example:9000",
        bucket: "lung-evidence",
        prefix: "openrouter-traces/",
        region: "auto",
        access_key_ref: "R2_AK",
        secret_key_ref: "R2_SK"
      }
    }' > "$out"
}

run_bc() {
  env \
    TEST_OR_MGMT_KEY="$SECRET_VAL" \
    "$T/lung-onboard" "$@" > "$T/out" 2> "$T/err"
}

write_ch_cfg "$T/cfg.ch.json" "TEST_OR_MGMT_KEY" true
write_s3_cfg "$T/cfg.s3.json"

# 1. Create when absent (ClickHouse --json)
: > "$T/state/http.log"
rc=0; run_bc broadcast-register "$T/cfg.ch.json" --json || rc=$?
[ "$rc" = 0 ] && \
  jq -e '.status == "created" and .destination.id == "dest-clickhouse-1" and .destination.name == "factory-traces-ch" and .destination.type == "clickhouse" and .destination.active == true and .destination.target_key == ["https://ch.example:8443","default","OPENROUTER_TRACES"]' "$T/out" >/dev/null && \
  grep -q "^GET /api/v1/observability/destinations auth=Bearer $SECRET_VAL ws=ws-factory$" "$T/state/http.log" && \
  grep -q '^POST /api/v1/observability/destinations ' "$T/state/http.log" && \
  ! grep -q "$SECRET_VAL" <(grep '^POST ' "$T/state/http.log") && \
  ran_case || fail "fresh ClickHouse broadcast-register --json failed (exit $rc)"

# 2. Idempotent already-registered (--json and human, zero POSTs)
: > "$T/state/http.log"
rc=0; run_bc broadcast-register "$T/cfg.ch.json" --json || rc=$?
[ "$rc" = 0 ] && \
  jq -e '.status == "already_registered" and .destination.id == "dest-clickhouse-1"' "$T/out" >/dev/null && \
  grep -q '^GET /api/v1/observability/destinations ' "$T/state/http.log" && \
  ! grep -q '^POST ' "$T/state/http.log" && \
  ran_case || fail "idempotent broadcast-register --json failed (exit $rc)"

: > "$T/state/http.log"
rc=0; run_bc broadcast-register "$T/cfg.ch.json" || rc=$?
[ "$rc" = 0 ] && \
  grep -q '^broadcast-register: already_registered (id=dest-clickhouse-1, name=factory-traces-ch, type=clickhouse)$' "$T/out" && \
  ! grep -q '^POST ' "$T/state/http.log" && \
  ran_case || fail "idempotent human broadcast-register failed (exit $rc)"

# 3. Create when absent (S3 --json)
: > "$T/state/http.log"
rc=0; run_bc broadcast-register "$T/cfg.s3.json" --json || rc=$?
[ "$rc" = 0 ] && \
  jq -e '.status == "created" and .destination.id == "dest-s3-2" and .destination.type == "s3" and .destination.target_key == ["https://r2.example:9000","lung-evidence","openrouter-traces/"]' "$T/out" >/dev/null && \
  ran_case || fail "S3 broadcast-register --json failed (exit $rc)"

# 4. Inline-secret refusal and tls=false refusal (exit 2, zero HTTP calls)
: > "$T/state/http.log"
write_ch_cfg "$T/cfg.inline.json" "sk-inline-secret-literal" true
rc=0; run_bc broadcast-register "$T/cfg.inline.json" --json || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/http.log" ] && grep -q 'inline secret forbidden' "$T/err" && ran_case || fail "inline secret not refused pre-flight (exit $rc)"

: > "$T/state/http.log"
write_ch_cfg "$T/cfg.notls.json" "TEST_OR_MGMT_KEY" false
rc=0; run_bc broadcast-register "$T/cfg.notls.json" --json || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/http.log" ] && grep -q 'tls=true is required' "$T/err" && ran_case || fail "tls=false not refused pre-flight (exit $rc)"

# 5. Missing secret env ref (exit 2, zero HTTP calls)
: > "$T/state/http.log"
rc=0
env -u TEST_OR_MGMT_KEY "$T/lung-onboard" broadcast-register "$T/cfg.ch.json" --json > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/http.log" ] && grep -q 'unavailable' "$T/err" && ran_case || fail "missing secret env ref did not exit 2 (exit $rc)"

# 6. Conflict refusal (active destination with same name and different targetKey -> exit 2, zero POSTs)
jq -cn '[{
  id: "dest-conflict-1",
  name: "factory-traces-ch",
  type: "clickhouse",
  active: true,
  config: { endpoint: "https://ch.example:8443", database: "other_db", table: "OPENROUTER_TRACES" }
}]' > "$T/state/destinations.json"
: > "$T/state/http.log"
rc=0; run_bc broadcast-register "$T/cfg.ch.json" --json || rc=$?
[ "$rc" = 2 ] && \
  grep -q 'conflicting active destination' "$T/err" && \
  grep -q '^GET ' "$T/state/http.log" && \
  ! grep -q '^POST ' "$T/state/http.log" && \
  ran_case || fail "conflict refusal did not exit 2 without POST (exit $rc)"

# 7. Secret redaction on HTTP 500 error (exit 2, secret masked with <redacted>)
touch "$T/state/fail_echo"
rc=0; run_bc broadcast-register "$T/cfg.ch.json" --json || rc=$?
rm -f "$T/state/fail_echo"
[ "$rc" = 2 ] && \
  grep -q '<redacted>' "$T/err" && \
  ! grep -q "$SECRET_VAL" "$T/out" "$T/err" && \
  ran_case || fail "secret redaction check failed (exit $rc)"

# 8. Usage errors -> exit 2
rc=0; run_bc broadcast-register || rc=$?
[ "$rc" = 2 ] && grep -q 'broadcast-register requires <config.json>' "$T/err" && ran_case || fail "missing config arg did not exit 2 (exit $rc)"

rc=0; run_bc broadcast-register "$T/cfg.ch.json" --profile host.json || rc=$?
[ "$rc" = 2 ] && grep -q 'unexpected flag: --profile' "$T/err" && ran_case || fail "disallowed --profile did not exit 2 (exit $rc)"

ran_done test_broadcast_register
