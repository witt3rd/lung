#!/usr/bin/env bash
# Offline process-boundary test for `cloud/worker/` (Dockerfile + entrypoint.sh + wrangler.jsonc).
# Verifies:
# - cloud/worker/Dockerfile, entrypoint.sh, wrangler.jsonc exist and are valid
# - entrypoint.sh fails closed (exit 2) when LUNG_POSTGRES_URL/DATABASE_URL, LUNG_BROKER_URL, or LUNG_BROKER_TOKEN is missing
# - entrypoint.sh parses Postgres URL into PGHOST/PGPORT/PGDATABASE/PGUSER/PGSSLMODE/PGPASSWORD/LUNG_POOL_* with zero host.json and zero Doppler
# - entrypoint.sh runs `lung-serve @db` in `once` mode against stubbed tools and exits cleanly
# - entrypoint.sh drains gracefully on SIGTERM (writes pool.off and exits 0)
# - wrangler.jsonc parses as valid JSONC with pinned rolling-update container configuration
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-cloud-worker-test.XXXXXX")
cleanup() {
  trap - EXIT INT TERM HUP
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() { echo "tier1: cloud_worker: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }

EP="$PWD/cloud/worker/entrypoint.sh"
DF="$PWD/cloud/worker/Dockerfile"
WR="$PWD/cloud/worker/wrangler.jsonc"
IDX="$PWD/cloud/worker/src/index.ts"
TST="$PWD/cloud/worker/test/worker.test.ts"

[ -f "$DF" ] && [ -x "$EP" ] && [ -f "$WR" ] && [ -f "$IDX" ] && [ -f "$TST" ] && ran_case || fail "missing cloud/worker/{Dockerfile,entrypoint.sh,wrangler.jsonc,src/index.ts,test/worker.test.ts}"

# 1. Dockerfile sanity: pinned linux/amd64, required tools, zero doppler/host.json
grep -q -- '--platform=linux/amd64' "$DF" &&
  grep -q 'LEAN_VERSION=v4.35.0' "$DF" &&
  grep -q 'NODE_MAJOR=22' "$DF" &&
  grep -q 'pnpm' "$DF" &&
  grep -q 'postgresql-client' "$DF" &&
  grep -q 'pgroll' "$DF" &&
  grep -q 'lung-serve' "$DF" &&
  grep -q 'lung-work' "$DF" &&
  grep -q 'lung-steward' "$DF" &&
  ! grep -qi 'doppler' "$DF" &&
  ran_case || fail "Dockerfile missing required pinned toolchain/binaries or references doppler"

# 2. wrangler.jsonc valid JSONC with containers + rolling update config + zero secrets
python3 - "$WR" <<'PY' && ran_case || fail "wrangler.jsonc invalid"
import json, re, sys
raw = open(sys.argv[1]).read()
# Strip // line comments (not inside strings)
lines = [l for l in raw.splitlines() if not re.match(r'^\s*//', l)]
cfg = json.loads("\n".join(lines))
assert cfg["name"] == "lung-worker"
assert len(cfg["containers"]) == 1
c = cfg["containers"][0]
assert c["class_name"] == "LungWorkerContainer"
assert "rollout_step_percentage" in c
assert "rollout_kind" in c
assert c["image_vars"]["LUNG_IMAGE_TAG"]
assert not any(k in cfg.get("vars", {}) for k in ("LUNG_POSTGRES_URL", "DATABASE_URL", "LUNG_BROKER_TOKEN"))
PY

# 3. Stub toolchain for entrypoint.sh tests (no doppler, no host.json)
mkdir -p "$T/bin" "$T/home" "$T/tmp"
for tool in psql git node pnpm lean lake lung-work lung-steward; do
  printf '#!/bin/sh\nexit 0\n' > "$T/bin/$tool"
  chmod +x "$T/bin/$tool"
done
cat > "$T/bin/lung-serve" <<SERVE
#!/bin/sh
printf '%s\n' "\$*" > "$T/serve.args"
printf '%s|%s|%s|%s|%s|%s|%s|%s\n' \
  "\$PGHOST" "\$PGPORT" "\$PGDATABASE" "\$PGUSER" "\$PGSSLMODE" "\${PGPASSWORD-unset}" \
  "\${LUNG_HOST_PROFILE-unset}" "\$LUNG_BROKER_URL" > "$T/serve.env"
exit 0
SERVE
chmod +x "$T/bin/lung-serve"

run_ep() {
  env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T/home" TMPDIR="$T/tmp" \
    LUNG_HOME="$T/home/.lung" LUNG_KEEP_RUN="$T/home/.lung/kept" \
    LUNG_DISABLE_HEALTH_SERVER=1 "$@" "$EP" > "$T/out" 2> "$T/err"
}

# 4. Fail-closed on missing Postgres URL
rc=0; run_ep LUNG_BROKER_URL="https://broker.example" LUNG_BROKER_TOKEN="tok" || rc=$?
[ "$rc" = 2 ] && grep -q "missing Postgres URL" "$T/err" && ran_case || fail "missing Postgres URL did not fail closed (exit $rc)"

# 5. Fail-closed on missing Broker URL
rc=0; run_ep LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung" LUNG_BROKER_TOKEN="tok" || rc=$?
[ "$rc" = 2 ] && grep -q "missing Broker URL" "$T/err" && ran_case || fail "missing Broker URL did not fail closed (exit $rc)"

# 6. Fail-closed on missing Broker token
rc=0; run_ep LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung" LUNG_BROKER_URL="https://broker.example" || rc=$?
[ "$rc" = 2 ] && grep -q "missing Broker token" "$T/err" && ran_case || fail "missing Broker token did not fail closed (exit $rc)"

# 7. Valid boot with ONLY Postgres URL + Broker URL/token (zero Doppler, zero host.json)
rc=0; run_ep \
  LUNG_WORKER_MODE=once \
  LUNG_POSTGRES_URL="postgres://app.ref:secret123@db.supabase.co:6543/postgres" \
  LUNG_BROKER_URL="https://broker.example" \
  LUNG_BROKER_TOKEN="tok123" || rc=$?
[ "$rc" = 0 ] &&
  [ "$(cat "$T/serve.args")" = "@db pool 120 30" ] &&
  [ "$(cat "$T/serve.env")" = "db.supabase.co|6543|postgres|app.ref|require|secret123|unset|https://broker.example" ] &&
  ran_case || fail "entrypoint once mode failed (rc=$rc, args=$(cat "$T/serve.args" 2>/dev/null), env=$(cat "$T/serve.env" 2>/dev/null))"

# 8. Graceful drain on SIGTERM in serve mode
cat > "$T/bin/lung-serve" <<'SERVE'
#!/bin/sh
sleep 30
SERVE
chmod +x "$T/bin/lung-serve"
rm -f "$T/home/.lung/pool.off"
env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T/home" TMPDIR="$T/tmp" \
  LUNG_HOME="$T/home/.lung" LUNG_KEEP_RUN="$T/home/.lung/kept" \
  LUNG_DISABLE_HEALTH_SERVER=1 \
  LUNG_WORKER_MODE=serve \
  LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung?sslmode=verify-full" \
  LUNG_BROKER_URL="https://broker.example" \
  LUNG_BROKER_TOKEN="tok123" \
  "$EP" > "$T/out" 2> "$T/err" &
EP_PID=$!
sleep 0.5
kill -TERM "$EP_PID"
wait "$EP_PID" || rc=$?
[ -f "$T/home/.lung/pool.off" ] && ran_case || fail "SIGTERM drain did not create pool.off (err=$(cat "$T/err"))"

# 9. Unit tests for cloud/worker/src/index.ts (LungWorkerContainer DO + worker router)
! grep -qi 'doppler' "$IDX" && ran_case || fail "cloud/worker/src/index.ts references doppler"
NODE_BIN=$(command -v /usr/bin/node || command -v node)
node_out=$("$NODE_BIN" --test --experimental-strip-types "$TST") || { echo "$node_out" >&2; fail "worker.test.ts failed"; }
echo "$node_out" | grep -q 'fail 0' && ran_case || fail "unexpected node --test output: $node_out"

# 10. R2 CachePort hydration (Lake + pnpm) + tamper refusal + git bundle restore & >50-commit atomic refresh
mkdir -p "$T/r2" "$T/src-lake" "$T/src-pnpm" "$T/upstream" "$T/restore-lake" "$T/restore-pnpm"
printf 'lake-olean-bytes
' > "$T/src-lake/Test.olean"
printf 'pnpm-store-bytes
' > "$T/src-pnpm/store.idx"
tar -czf "$T/lake.tar.gz" -C "$T/src-lake" .
tar -czf "$T/pnpm.tar.gz" -C "$T/src-pnpm" .
LAKE_DIGEST=$(sha256sum "$T/lake.tar.gz" | awk '{print $1}')
PNPM_DIGEST=$(sha256sum "$T/pnpm.tar.gz" | awk '{print $1}')

# Build a bare upstream git repo and an initial bundle, then advance upstream by 55 commits
git init -q --bare "$T/upstream.git"
git clone -q "$T/upstream.git" "$T/seed"
git -C "$T/seed" config user.email "test@example.com"
git -C "$T/seed" config user.name "Test"
git -C "$T/seed" checkout -q -b main
echo "init" > "$T/seed/README.md"
git -C "$T/seed" add README.md
git -C "$T/seed" commit -q -m "init"
git -C "$T/seed" push -q origin main
INIT_COMMIT=$(git -C "$T/seed" rev-parse HEAD)
git -C "$T/seed" bundle create "$T/init.bundle" main
BUNDLE_DIGEST=$(sha256sum "$T/init.bundle" | awk '{print $1}')

for i in $(seq 1 55); do
  echo "c$i" >> "$T/seed/README.md"
  git -C "$T/seed" commit -q -am "c$i"
done
git -C "$T/seed" push -q origin main
TIP_COMMIT=$(git -C "$T/seed" rev-parse HEAD)

# Local mock R2 HTTP server supporting GET/HEAD/PUT with ETag + If-Match / If-None-Match
python3 - "$T/r2" "$T/r2.port" "$T/r2.log" <<'PY' &
import hashlib, http.server, json, os, sys
root, port_file, log_file = sys.argv[1:4]

class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        with open(log_file, "a") as lf:
            lf.write((fmt % args) + "\n")

    def _path(self):
        rel = self.path.lstrip("/").split("?", 1)[0]
        p = os.path.normpath(os.path.join(root, rel))
        if not p.startswith(os.path.abspath(root)):
            return None
        return p

    def _etag(self, p):
        with open(p, "rb") as f:
            return '"' + hashlib.sha256(f.read()).hexdigest()[:16] + '"'

    def do_HEAD(self):
        p = self._path()
        if not p or not os.path.isfile(p):
            self.send_response(404); self.end_headers(); return
        self.send_response(200)
        self.send_header("ETag", self._etag(p))
        self.end_headers()

    def do_GET(self):
        p = self._path()
        if not p or not os.path.isfile(p):
            self.send_response(404); self.end_headers(); return
        data = open(p, "rb").read()
        self.send_response(200)
        self.send_header("ETag", self._etag(p))
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_PUT(self):
        p = self._path()
        if not p:
            self.send_response(400); self.end_headers(); return
        if_none = self.headers.get("If-None-Match")
        if_match = self.headers.get("If-Match")
        if if_none == "*" and os.path.exists(p):
            self.send_response(412); self.end_headers(); return
        if if_match is not None:
            if not os.path.exists(p) or self._etag(p) != if_match:
                self.send_response(412); self.end_headers(); return
        n = int(self.headers.get("Content-Length", "0"))
        data = self.rfile.read(n)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb") as f:
            f.write(data)
        self.send_response(200)
        self.send_header("ETag", self._etag(p))
        self.end_headers()

srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
with open(port_file, "w") as pf:
    pf.write(str(srv.server_address[1]))
srv.serve_forever()
PY
R2_PID=$!
for _ in $(seq 1 50); do [ -s "$T/r2.port" ] && break; sleep 0.05; done
R2_URL="http://127.0.0.1:$(cat "$T/r2.port")"

mkdir -p "$T/r2/lake/proj" "$T/r2/pnpm/proj" "$T/r2/bundle/proj"
cp "$T/lake.tar.gz" "$T/r2/lake/proj/$LAKE_DIGEST"
cp "$T/pnpm.tar.gz" "$T/r2/pnpm/proj/$PNPM_DIGEST"
cp "$T/init.bundle" "$T/r2/bundle/proj/$BUNDLE_DIGEST"
printf '{"scope":"bundle/proj","digest":"%s","commit":"%s","branch":"main"}
'   "$BUNDLE_DIGEST" "$INIT_COMMIT" > "$T/r2/bundle/proj/latest.json"

# Use real git/curl/sha256sum/tar/python3 in PATH alongside stub lung-serve
cat > "$T/bin/lung-serve" <<'SERVE'
#!/bin/sh
exit 0
SERVE
chmod +x "$T/bin/lung-serve"
REAL_GIT=$(command -v git)
rm -f "$T/bin/git"

rc=0; env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T/home" TMPDIR="$T/tmp"   LUNG_HOME="$T/home/.lung" LUNG_KEEP_RUN="$T/home/.lung/kept"   LUNG_DISABLE_HEALTH_SERVER=1   LUNG_WORKER_MODE=once   LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung"   LUNG_BROKER_URL="https://broker.example"   LUNG_BROKER_TOKEN="tok123"   LUNG_CACHE_ENDPOINT="$R2_URL"   LUNG_CACHE_TOKEN="r2-tok"   LUNG_LAKE_CACHE_SCOPE="lake/proj"   LUNG_LAKE_CACHE_DIGEST="$LAKE_DIGEST"   LUNG_LAKE_CACHE_DIR="$T/restore-lake"   LUNG_PNPM_CACHE_SCOPE="pnpm/proj"   LUNG_PNPM_CACHE_DIGEST="$PNPM_DIGEST"   LUNG_PNPM_CACHE_DIR="$T/restore-pnpm"   LUNG_BUNDLE_SCOPE="bundle/proj"   LUNG_BUNDLE_BRANCH="main"   LUNG_REPO_URL="file://$T/upstream.git"   LUNG_REPO_DIR="$T/work-repo"   "$EP" > "$T/out" 2> "$T/err" || rc=$?

[ "$rc" = 0 ] &&
  [ -f "$T/restore-lake/Test.olean" ] &&
  [ -f "$T/restore-pnpm/store.idx" ] &&
  [ "$("$REAL_GIT" -C "$T/work-repo" rev-parse HEAD)" = "$TIP_COMMIT" ] &&
  ran_case || { kill "$R2_PID" 2>/dev/null || true; fail "R2 cache/bundle restore failed (rc=$rc, err=$(cat "$T/err"))"; }

# Verify bundle pointer was atomically refreshed to TIP_COMMIT (>50 commits behind)
NEW_BUNDLE_COMMIT=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["commit"])' "$T/r2/bundle/proj/latest.json")
[ "$NEW_BUNDLE_COMMIT" = "$TIP_COMMIT" ] && ran_case || { kill "$R2_PID" 2>/dev/null || true; fail "bundle was not refreshed to tip (got $NEW_BUNDLE_COMMIT, want $TIP_COMMIT)"; }

# Verify tampered Lake archive is refused (digestMismatch) and fail-open git clone fallback works when R2 bundle is corrupt
printf 'tampered-bytes
' > "$T/r2/lake/proj/$LAKE_DIGEST"
printf 'corrupt-bundle
' > "$T/r2/bundle/proj/$BUNDLE_DIGEST"
rm -rf "$T/restore-lake2" "$T/work-repo2"
rc=0; env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T/home" TMPDIR="$T/tmp"   LUNG_HOME="$T/home/.lung" LUNG_KEEP_RUN="$T/home/.lung/kept"   LUNG_DISABLE_HEALTH_SERVER=1   LUNG_WORKER_MODE=once   LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung"   LUNG_BROKER_URL="https://broker.example"   LUNG_BROKER_TOKEN="tok123"   LUNG_CACHE_ENDPOINT="$R2_URL"   LUNG_LAKE_CACHE_SCOPE="lake/proj"   LUNG_LAKE_CACHE_DIGEST="$LAKE_DIGEST"   LUNG_LAKE_CACHE_DIR="$T/restore-lake2"   LUNG_BUNDLE_SCOPE="bundle/proj"   LUNG_BUNDLE_BRANCH="main"   LUNG_REPO_URL="file://$T/upstream.git"   LUNG_REPO_DIR="$T/work-repo2"   "$EP" > "$T/out" 2> "$T/err" || rc=$?

[ "$rc" = 0 ] &&
  [ ! -f "$T/restore-lake2/Test.olean" ] &&
  grep -q "digestMismatch" "$T/err" &&
  [ "$("$REAL_GIT" -C "$T/work-repo2" rev-parse HEAD)" = "$TIP_COMMIT" ] &&
  ran_case || { kill "$R2_PID" 2>/dev/null || true; fail "tamper refusal or fail-open clone fallback failed (rc=$rc, err=$(cat "$T/err"))"; }

kill "$R2_PID" 2>/dev/null || true
wait "$R2_PID" 2>/dev/null || true

ran_done test_cloud_worker
echo "cloud/worker: pinned linux/amd64 container image + zero-host.json entrypoint + wrangler config + LungWorkerContainer DO: ok"
