#!/usr/bin/env bash
# Offline process-boundary test of `Lung.OnboardMain` `cloud-probe` subcommand (`Lung.CloudProbe`, `LungSpec.CloudProbe`):
# 1. All 5 probes pass (fake `psql` + local Python HTTP server on ephemeral port 0 + env secret refs):
#    exits 0, `--json` reports `ready: true`, `ok_count: 5`, `fail_count: 0`, all `read_only: true`,
#    and human output prints `cloud-probe: ready=true (ok=5, failed=0)`.
# 2. Inline secret in config (e.g. PEM private key or `postgres://...`) is refused pre-flight (exit 2)
#    before touching `psql`, HTTP, or secret env vars.
# 3. Missing secret env ref or failed probe (e.g. `pgmq` absent or HTTP endpoint down) exits 1 with
#    `ready: false` and never leaks resolved secret values into stdout/stderr.
# 4. Usage errors (`cloud-probe` with no file or `--profile` or bogus flag) exit 2.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-cloud-probe.XXXXXX")
SRV_PID=""
cleanup() {
  [ -n "$SRV_PID" ] && kill "$SRV_PID" 2>/dev/null || true
  rm -rf -- "$T"
}
trap cleanup EXIT

fail() {
  echo "tier1: cloud_probe: $1" >&2
  [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2
  [ ! -f "$T/out" ] || sed 's/^/     > /' "$T/out" >&2
  exit 1
}

mkdir -p "$T/bin" "$T/state"

# Build Lung.OnboardExe and link a temporary `lung-onboard` binary (unwired in lakefile.lean, so Tier 1's build-all leaves no .lake/build/bin/lung-onboard)
lake build Lung.OnboardExe:c.o.export > "$T/build.out" 2> "$T/err" || { cat "$T/build.out" >&2; fail "lake build Lung.OnboardExe:c.o.export failed"; }
# Rewrite any foreign worktree prefix in lung-check.rsp (from warm-cache seeding) to $PWD, and drop Lung/Check.c.o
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

# Fake psql script
cat > "$T/bin/psql" <<'PSQL'
#!/usr/bin/env bash
set -euo pipefail
state="${LUNG_TEST_STATE_DIR:?}"
printf '%s\n' "$*" >> "$state/psql.log"
if [ -f "$state/pg_down" ]; then
  echo "psql: error: connection refused" >&2
  exit 2
fi
if [ -f "$state/pg_no_pgmq" ]; then
  exit 0
fi
echo "1"
PSQL
chmod +x "$T/bin/psql"

# Ephemeral HTTP server on 127.0.0.1:0 recording requests
python3 - "$T/port" "$T/state/http.log" <<'PY' &
import http.server, json, sys

port_file, log_file = sys.argv[1], sys.argv[2]

class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        with open(log_file, "a") as f:
            f.write(f"GET {self.path}\n")
        body = json.dumps({"ok": True}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        n = int(self.headers.get("Content-Length", "0"))
        payload = self.rfile.read(n).decode("utf-8", "replace")
        with open(log_file, "a") as f:
            f.write(f"POST {self.path} {payload}\n")
        body = b"1\n"
        self.send_response(200)
        self.send_header("Content-Type", "text/plain")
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

write_cfg() {
  local out="$1" dsn_ref="$2" pem_ref="$3"
  jq -cn \
    --arg url "http://127.0.0.1:$PORT" \
    --arg dsn "$dsn_ref" \
    --arg pem "$pem_ref" \
    '{
      postgres:   { dsn_ref: $dsn, ssl_mode: "require", require_pgmq: true },
      clickhouse: { endpoint: $url, user: "probe_reader", secret_ref: "TEST_CH_SECRET", database: "default" },
      r2:         { endpoint: $url, bucket: "lung-evidence", access_key_ref: "TEST_R2_AK", secret_key_ref: "TEST_R2_SK" },
      openrouter: { endpoint: ($url + "/api/v1"), workspace_id: "ws-001", management_key_ref: "TEST_OR_MGMT" },
      github_app: { api_endpoint: $url, app_id: "app-1", installation_id: "inst-2", pem_secret_ref: $pem, repository: "org/repo" }
    }' > "$out"
}

run_probe() {
  env \
    LUNG_TEST_STATE_DIR="$T/state" \
    LUNG_POOL_PSQL="$T/bin/psql" \
    TEST_PG_DSN="postgresql://probe@localhost/lung?sslmode=require" \
    TEST_CH_SECRET="ch-pass-val" \
    TEST_R2_AK="r2-ak-val" \
    TEST_R2_SK="r2-sk-sentinel" \
    TEST_OR_MGMT="or-mgmt-val" \
    TEST_GH_PEM="gh-pem-val" \
    "$T/lung-onboard" "$@" > "$T/out" 2> "$T/err"
}

write_cfg "$T/cfg.json" "TEST_PG_DSN" "TEST_GH_PEM"

# 1. All 5 probes pass (--json + human)
rc=0; run_probe cloud-probe "$T/cfg.json" --json || rc=$?
[ "$rc" = 0 ] && jq -e '.ready == true and .ok_count == 5 and .fail_count == 0 and (.results | length) == 5 and ([.results[] | .read_only] | all)' "$T/out" >/dev/null && ran_case || fail "passing cloud-probe --json failed (exit $rc)"
grep -q 'SELECT 1 FROM pg_extension' "$T/state/psql.log" && grep -q 'POST /?database=default SELECT 1' "$T/state/http.log" && grep -q 'GET /lung-evidence?list-type=2&max-keys=1' "$T/state/http.log" && grep -q 'GET /api/v1/keys' "$T/state/http.log" && grep -q 'GET /app/installations/inst-2' "$T/state/http.log" && ran_case || fail "missing expected read-only probe requests"

rc=0; run_probe cloud-probe "$T/cfg.json" || rc=$?
[ "$rc" = 0 ] && grep -q '^cloud-probe: ready=true (ok=5, failed=0)$' "$T/out" && ran_case || fail "passing human cloud-probe failed (exit $rc)"

# 2. Inline secret refused pre-flight (exit 2) without touching psql or HTTP
: > "$T/state/psql.log"
: > "$T/state/http.log"
write_cfg "$T/cfg.inline.json" "TEST_PG_DSN" "-----BEGIN RSA PRIVATE KEY-----"
rc=0; run_probe cloud-probe "$T/cfg.inline.json" --json || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/psql.log" ] && [ ! -s "$T/state/http.log" ] && grep -q 'inline secret forbidden' "$T/err" && ran_case || fail "inline secret not refused pre-flight (exit $rc)"

# 3. Missing pgmq -> ready=false, exit 1
touch "$T/state/pg_no_pgmq"
rc=0; run_probe cloud-probe "$T/cfg.json" --json || rc=$?
rm -f "$T/state/pg_no_pgmq"
[ "$rc" = 1 ] && jq -e '.ready == false and .ok_count == 4 and .fail_count == 1 and (.results[] | select(.target == "postgres") | .status.kind == "failed")' "$T/out" >/dev/null && ran_case || fail "missing pgmq did not exit 1 with ready=false (exit $rc)"

# 4. Missing secret env ref -> ready=false, exit 1, no secret leaked
rc=0
env -u TEST_OR_MGMT \
  LUNG_TEST_STATE_DIR="$T/state" \
  LUNG_POOL_PSQL="$T/bin/psql" \
  TEST_PG_DSN="postgresql://probe@localhost/lung?sslmode=require" \
  TEST_CH_SECRET="ch-pass-val" \
  TEST_R2_AK="r2-ak-val" \
  TEST_R2_SK="r2-sk-sentinel" \
  TEST_GH_PEM="gh-pem-val" \
  "$T/lung-onboard" cloud-probe "$T/cfg.json" --json > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 1 ] && jq -e '.ready == false and .ok_count == 4 and .fail_count == 1' "$T/out" >/dev/null && ! grep -qE 'r2-pass-val|ch-pass-val|or-mgmt-val|gh-pem-val' "$T/out" "$T/err" && ran_case || fail "missing secret ref failed check (exit $rc)"

# 5. Usage errors -> exit 2
rc=0; run_probe cloud-probe || rc=$?
[ "$rc" = 2 ] && grep -q 'cloud-probe requires <config.json>' "$T/err" && ran_case || fail "missing config arg did not exit 2 (exit $rc)"

rc=0; run_probe cloud-probe "$T/cfg.json" --profile host.json || rc=$?
[ "$rc" = 2 ] && grep -q 'unexpected flag: --profile' "$T/err" && ran_case || fail "disallowed --profile did not exit 2 (exit $rc)"

ran_done test_cloud_probe
