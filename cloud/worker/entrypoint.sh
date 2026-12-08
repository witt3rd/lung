#!/usr/bin/env bash
# cloud/worker/entrypoint.sh — Cloud Factory S3 worker entrypoint.
#
# Boots with ONLY:
#   - Postgres URL (LUNG_POSTGRES_URL or DATABASE_URL; TLS required by default)
#   - Broker URL + token (LUNG_BROKER_URL + LUNG_BROKER_TOKEN)
#
# Zero Doppler, zero host.json, zero project/machine/secret literals.
# Runs lung-serve / lung-work / lung-steward against managed Postgres (Supabase),
# and supports graceful drain/shutdown on SIGTERM/SIGINT for rolling updates.
export LC_ALL=C
set -euo pipefail

die() {
  echo "lung-entrypoint: $*" >&2
  exit 2
}

log() {
  printf '%s lung-entrypoint: %s\n' "$(date -u +%FT%TZ)" "$*" >&2
}

# ---------------------------------------------------------------------------
# 1. Fail-closed validation of required boot inputs (DB URL + Broker URL/token)
# ---------------------------------------------------------------------------
PG_URL="${LUNG_POSTGRES_URL:-${DATABASE_URL:-}}"
[ -n "$PG_URL" ] || die "missing Postgres URL: set LUNG_POSTGRES_URL or DATABASE_URL"

BROKER_URL="${LUNG_BROKER_URL:-}"
BROKER_TOKEN="${LUNG_BROKER_TOKEN:-}"
[ -n "$BROKER_URL" ] || die "missing Broker URL: set LUNG_BROKER_URL"
[ -n "$BROKER_TOKEN" ] || die "missing Broker token: set LUNG_BROKER_TOKEN"

# Parse Postgres URL into libpq environment variables expected by lung-serve/lung-work/lung-steward/psql
# without leaking credentials into argv or logs.
parse_pg_url() {
  python3 - "$1" <<'PY'
import sys, urllib.parse, shlex

raw = sys.argv[1]
u = urllib.parse.urlparse(raw)
if u.scheme not in ("postgres", "postgresql"):
    sys.stderr.write(f"unsupported Postgres URL scheme: {u.scheme!r}\n")
    sys.exit(2)
if not u.hostname:
    sys.stderr.write("Postgres URL missing hostname\n")
    sys.exit(2)
db = (u.path or "").lstrip("/")
if not db:
    sys.stderr.write("Postgres URL missing database name\n")
    sys.exit(2)
user = urllib.parse.unquote(u.username or "")
if not user:
    sys.stderr.write("Postgres URL missing username\n")
    sys.exit(2)
port = str(u.port or 5432)
password = urllib.parse.unquote(u.password or "")
qs = urllib.parse.parse_qs(u.query)
sslmode = (qs.get("sslmode") or [""])[0] or "require"

pairs = {
    "PGHOST": u.hostname,
    "PGPORT": port,
    "PGDATABASE": db,
    "PGUSER": user,
    "PGSSLMODE": sslmode,
    "LUNG_POOL_HOST": u.hostname,
    "LUNG_POOL_PORT": port,
    "LUNG_POOL_DB": db,
    "LUNG_POOL_USER": user,
}
if password:
    pairs["PGPASSWORD"] = password

for k, v in pairs.items():
    print(f"export {k}={shlex.quote(v)}")
PY
}

eval "$(parse_pg_url "$PG_URL")"

export LUNG_HOME="${LUNG_HOME:-${HOME}/.lung}"
export LUNG_KEEP_RUN="${LUNG_KEEP_RUN:-${LUNG_HOME}/kept}"
export LUNG_HOST="${LUNG_HOST:-$(hostname -s)}"
export LUNG_JAIL_MODE="${LUNG_JAIL_MODE:-container}"
export LUNG_BROKER_URL="$BROKER_URL"
export LUNG_BROKER_TOKEN="$BROKER_TOKEN"
export PGCONNECT_TIMEOUT="${PGCONNECT_TIMEOUT:-5}"
export PYTHONDONTWRITEBYTECODE=1

# Ensure zero host.json is required or consulted
unset LUNG_HOST_PROFILE || true

mkdir -p "$LUNG_HOME/runs" "$LUNG_KEEP_RUN" "${TMPDIR:-/tmp/lung-work}"

# ---------------------------------------------------------------------------
# 2. Verify required binaries exist
# ---------------------------------------------------------------------------
MODE="${LUNG_WORKER_MODE:-serve}"
case "$MODE" in
  serve|work|steward|once|health) ;;
  *) die "unknown LUNG_WORKER_MODE: $MODE (expected serve|work|steward|once|health)" ;;
esac

for bin in psql git node pnpm lean lake; do
  command -v "$bin" >/dev/null 2>&1 || die "required tool not found on PATH: $bin"
done

case "$MODE" in
  serve|once)
    for bin in lung-serve lung-work lung-steward; do
      command -v "$bin" >/dev/null 2>&1 || die "required binary not found on PATH: $bin"
    done
    ;;
  work)
    command -v lung-work >/dev/null 2>&1 || die "required binary not found on PATH: lung-work"
    ;;
  steward)
    command -v lung-steward >/dev/null 2>&1 || die "required binary not found on PATH: lung-steward"
    ;;
esac

# ---------------------------------------------------------------------------
# 2a. Credential Broker per-run lifecycle (R2 / ClickHouse mint + OR revoke)
# ---------------------------------------------------------------------------
BROKER_BASE="${BROKER_URL%/}"
BROKER_TIMEOUT_S="${LUNG_BROKER_TIMEOUT_S:-15}"
OPENROUTER_REVOKED=0

broker_post() {
  local path="$1" body="$2" out_file="$3"
  curl -fsS --connect-timeout 5 --max-time "$BROKER_TIMEOUT_S" \
    -X POST \
    -H "Authorization: Bearer $BROKER_TOKEN" \
    -H "Content-Type: application/json" \
    -d "$body" \
    -o "$out_file" \
    "${BROKER_BASE}${path}" 2>/dev/null
}

mint_r2_credentials() {
  local run_id="$1" project="$2"
  local req_json resp_tmp exports
  req_json=$(python3 - "$run_id" "$project" <<'PY'
import json, os, sys
payload = {"run_id": sys.argv[1], "project": sys.argv[2]}
if os.environ.get("LUNG_R2_BUCKET"):
    payload["bucket"] = os.environ["LUNG_R2_BUCKET"]
if os.environ.get("LUNG_R2_PERMISSION"):
    payload["permission"] = os.environ["LUNG_R2_PERMISSION"]
if os.environ.get("LUNG_R2_TTL_S", "").isdigit():
    payload["ttl_seconds"] = int(os.environ["LUNG_R2_TTL_S"])
print(json.dumps(payload))
PY
  )
  resp_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/broker-r2.XXXXXX.json")
  if ! broker_post "/v1/r2/mint" "$req_json" "$resp_tmp"; then
    rm -f "$resp_tmp"
    log "warning: broker /v1/r2/mint failed for run_id=${run_id} project=${project}; continuing without minted R2 creds"
    return 0
  fi
  if exports=$(python3 - "$resp_tmp" <<'PY'
import json, shlex, sys
d = json.load(open(sys.argv[1]))
if not d.get("ok"):
    sys.exit(1)
ak = d.get("access_key_id", "")
sk = d.get("secret_access_key", "")
st = d.get("session_token", "")
if not (ak and sk and st):
    sys.exit(1)
pairs = {
    "LUNG_R2_ACCESS_KEY_ID": ak,
    "LUNG_R2_SECRET_ACCESS_KEY": sk,
    "LUNG_R2_SESSION_TOKEN": st,
    "AWS_ACCESS_KEY_ID": ak,
    "AWS_SECRET_ACCESS_KEY": sk,
    "AWS_SESSION_TOKEN": st,
}
if d.get("bucket"):
    pairs["LUNG_R2_BUCKET"] = str(d["bucket"])
if d.get("expires_at"):
    pairs["LUNG_R2_EXPIRES_AT"] = str(d["expires_at"])
for k, v in pairs.items():
    print(f"export {k}={shlex.quote(v)}")
PY
  ); then
    eval "$exports"
    log "minted per-run R2 credentials (run_id=${run_id}, project=${project}, bucket=${LUNG_R2_BUCKET:-unknown})"
  else
    log "warning: broker /v1/r2/mint returned invalid payload for run_id=${run_id}"
  fi
  rm -f "$resp_tmp"
}

mint_clickhouse_credentials() {
  local run_id="$1" project="$2"
  local req_json resp_tmp exports
  req_json=$(python3 - "$run_id" "$project" <<'PY'
import json, os, sys
payload = {"run_id": sys.argv[1], "project": sys.argv[2], "privileges": ["INSERT"]}
if os.environ.get("LUNG_CLICKHOUSE_ENDPOINT"):
    payload["endpoint"] = os.environ["LUNG_CLICKHOUSE_ENDPOINT"]
if os.environ.get("LUNG_CLICKHOUSE_DATABASE"):
    payload["database"] = os.environ["LUNG_CLICKHOUSE_DATABASE"]
if os.environ.get("LUNG_CLICKHOUSE_TABLE"):
    payload["table"] = os.environ["LUNG_CLICKHOUSE_TABLE"]
if os.environ.get("LUNG_CLICKHOUSE_TTL_S", "").isdigit():
    payload["ttl_seconds"] = int(os.environ["LUNG_CLICKHOUSE_TTL_S"])
print(json.dumps(payload))
PY
  )
  resp_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/broker-ch.XXXXXX.json")
  if ! broker_post "/v1/clickhouse/mint" "$req_json" "$resp_tmp"; then
    rm -f "$resp_tmp"
    log "warning: broker /v1/clickhouse/mint failed for run_id=${run_id} project=${project}; continuing without minted ClickHouse creds"
    return 0
  fi
  if exports=$(python3 - "$resp_tmp" <<'PY'
import json, shlex, sys
d = json.load(open(sys.argv[1]))
if not d.get("ok"):
    sys.exit(1)
ep = d.get("endpoint", "")
user = d.get("username", "")
pw = d.get("password", "")
if not (ep and user and pw):
    sys.exit(1)
pairs = {
    "LUNG_CLICKHOUSE_ENDPOINT": ep,
    "LUNG_CLICKHOUSE_USER": user,
    "LUNG_CLICKHOUSE_PASSWORD": pw,
    "CLICKHOUSE_URL": ep,
    "CLICKHOUSE_USER": user,
    "CLICKHOUSE_PASSWORD": pw,
}
if d.get("database"):
    pairs["LUNG_CLICKHOUSE_DATABASE"] = str(d["database"])
if d.get("table"):
    pairs["LUNG_CLICKHOUSE_TABLE"] = str(d["table"])
if d.get("expires_at"):
    pairs["LUNG_CLICKHOUSE_EXPIRES_AT"] = str(d["expires_at"])
for k, v in pairs.items():
    print(f"export {k}={shlex.quote(v)}")
PY
  ); then
    eval "$exports"
    log "minted per-run ClickHouse INSERT credentials (run_id=${run_id}, project=${project}, endpoint=${LUNG_CLICKHOUSE_ENDPOINT:-unknown})"
  else
    log "warning: broker /v1/clickhouse/mint returned invalid payload for run_id=${run_id}"
  fi
  rm -f "$resp_tmp"
}

mint_run_credentials() {
  local run_id="${LUNG_RUN_ID:-}"
  local project="${LUNG_PROJECT:-}"
  [ -n "$run_id" ] && [ -n "$project" ] || return 0
  mint_r2_credentials "$run_id" "$project"
  mint_clickhouse_credentials "$run_id" "$project"
}

revoke_openrouter_key() {
  [ "$OPENROUTER_REVOKED" = "0" ] || return 0
  local key_hash="${LUNG_OPENROUTER_KEY_HASH:-}"
  if [ -z "$key_hash" ] && [ -n "${LUNG_OPENROUTER_KEY_HASH_FILE:-}" ] && [ -f "${LUNG_OPENROUTER_KEY_HASH_FILE}" ]; then
    key_hash=$(tr -d '[:space:]' < "$LUNG_OPENROUTER_KEY_HASH_FILE" 2>/dev/null || true)
  fi
  [ -n "$key_hash" ] || return 0
  OPENROUTER_REVOKED=1
  local req_json resp_tmp
  req_json=$(python3 -c 'import json, sys; print(json.dumps({"key_hash": sys.argv[1]}))' "$key_hash")
  resp_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/broker-or-revoke.XXXXXX.json")
  if broker_post "/v1/openrouter/revoke" "$req_json" "$resp_tmp"; then
    log "revoked OpenRouter key (${key_hash})"
  else
    log "warning: failed to revoke OpenRouter key (${key_hash})"
  fi
  rm -f "$resp_tmp"
}

# ---------------------------------------------------------------------------
# 2b. LungSpec.CachePort (R2 content-addressed cache + self-refreshing bundle)
# ---------------------------------------------------------------------------
CACHE_ENDPOINT="${LUNG_CACHE_ENDPOINT:-${LUNG_R2_ENDPOINT:-}}"
CACHE_ENDPOINT="${CACHE_ENDPOINT%/}"
CACHE_TOKEN="${LUNG_CACHE_TOKEN:-${LUNG_R2_TOKEN:-}}"
CACHE_READ_ONLY="${LUNG_CACHE_READ_ONLY:-0}"
CACHE_TIMEOUT_S="${LUNG_CACHE_TIMEOUT_S:-30}"
BUNDLE_REFRESH_BEHIND="${LUNG_BUNDLE_REFRESH_BEHIND:-50}"

case "$BUNDLE_REFRESH_BEHIND" in
  ''|*[!0-9]*) die "invalid LUNG_BUNDLE_REFRESH_BEHIND: $BUNDLE_REFRESH_BEHIND (expected non-negative integer)" ;;
esac

cache_url() {
  local scope="$1" digest="$2"
  printf '%s/%s/%s' "$CACHE_ENDPOINT" "${scope#/}" "$digest"
}

cache_key_valid() {
  local scope="$1" digest="$2"
  [ -n "$scope" ] && [ -n "$digest" ] || return 1
  case "$scope" in *..*) return 1 ;; esac
  case "$digest" in */*|*..*) return 1 ;; esac
  return 0
}

cache_curl() {
  local -a auth_args=()
  if [ -n "$CACHE_TOKEN" ]; then
    auth_args=(-H "Authorization: Bearer $CACHE_TOKEN")
  fi
  curl -fsS --connect-timeout 5 --max-time "$CACHE_TIMEOUT_S" "${auth_args[@]}" "$@"
}

# CachePort.existsKey: returns 0 if present, 1 if absent, 2 if unreachable/invalid
cache_exists() {
  local scope="$1" digest="$2"
  [ -n "$CACHE_ENDPOINT" ] || return 2
  cache_key_valid "$scope" "$digest" || return 2
  local code
  local -a auth_args=()
  if [ -n "$CACHE_TOKEN" ]; then
    auth_args=(-H "Authorization: Bearer $CACHE_TOKEN")
  fi
  code=$(curl -sS -o /dev/null -w '%{http_code}' --connect-timeout 5 --max-time "$CACHE_TIMEOUT_S"     -I "${auth_args[@]}" "$(cache_url "$scope" "$digest")" 2>/dev/null) || return 2
  case "$code" in
    200) return 0 ;;
    404) return 1 ;;
    *) return 2 ;;
  esac
}

# CachePort.get: downloads (scope, digest) to dest and verifies sha256 == digest.
# Refuses tampered/corrupt bytes (digestMismatch) and deletes partial files.
cache_get() {
  local scope="$1" digest="$2" dest="$3"
  [ -n "$CACHE_ENDPOINT" ] || return 2
  cache_key_valid "$scope" "$digest" || {
    log "cache_get: invalidKey (empty or unsafe scope/digest)"
    return 2
  }
  local tmp actual
  tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/cache-get.XXXXXX")
  if ! cache_curl -o "$tmp" "$(cache_url "$scope" "$digest")" 2>/dev/null; then
    rm -f "$tmp"
    return 1
  fi
  actual=$(sha256sum "$tmp" | awk '{print $1}')
  if [ "$actual" != "$digest" ]; then
    rm -f "$tmp"
    log "cache_get: digestMismatch for ${scope}/${digest} (actual=${actual})"
    return 3
  fi
  mv -f "$tmp" "$dest"
  return 0
}

# CachePort.put: verifies sha256(src) == digest, enforces readOnly, and uploads idempotently.
cache_put() {
  local scope="$1" digest="$2" src="$3"
  [ -n "$CACHE_ENDPOINT" ] || return 2
  cache_key_valid "$scope" "$digest" || {
    log "cache_put: invalidKey (empty or unsafe scope/digest)"
    return 2
  }
  [ -f "$src" ] || return 2
  local actual
  actual=$(sha256sum "$src" | awk '{print $1}')
  if [ "$actual" != "$digest" ]; then
    log "cache_put: digestMismatch for ${scope}/${digest} (actual=${actual})"
    return 3
  fi
  if [ "$CACHE_READ_ONLY" = "1" ]; then
    log "cache_put: unauthorized (read-only cache for scope=${scope})"
    return 4
  fi
  if cache_exists "$scope" "$digest"; then
    return 0
  fi
  cache_curl -X PUT -T "$src"     -H "Content-Type: application/octet-stream"     -H "If-None-Match: *"     -H "X-Cache-Digest: $digest"     "$(cache_url "$scope" "$digest")" >/dev/null 2>&1 || return 1
  return 0
}

restore_archive_cache() {
  local label="$1" scope="$2" digest="$3" target_dir="$4"
  [ -n "$CACHE_ENDPOINT" ] && [ -n "$scope" ] && [ -n "$digest" ] && [ -n "$target_dir" ] || return 0
  local tmp_tar
  tmp_tar=$(mktemp "${TMPDIR:-/tmp/lung-work}/cache-${label}.XXXXXX.tar.gz")
  if cache_get "$scope" "$digest" "$tmp_tar"; then
    mkdir -p "$target_dir"
    if tar -xzf "$tmp_tar" -C "$target_dir" 2>/dev/null; then
      log "restored ${label} cache (${scope}/${digest} -> ${target_dir})"
    else
      log "warning: failed to extract ${label} cache (${scope}/${digest}); continuing cold"
    fi
  else
    log "warning: ${label} cache miss or unreachable (${scope}/${digest}); continuing cold"
  fi
  rm -f "$tmp_tar"
}

restore_git_bundle() {
  local repo_url="${LUNG_REPO_URL:-}"
  local repo_dir="${LUNG_REPO_DIR:-}"
  local bundle_scope="${LUNG_BUNDLE_SCOPE:-}"
  local branch="${LUNG_BUNDLE_BRANCH:-main}"

  [ -n "$repo_dir" ] || return 0
  if [ -d "$repo_dir/.git" ]; then
    if [ -n "$repo_url" ]; then
      git -C "$repo_dir" fetch -q origin "$branch" 2>/dev/null ||         log "warning: git fetch failed for ${repo_dir}; using existing checkout"
    fi
    return 0
  fi

  mkdir -p "$(dirname "$repo_dir")"
  local restored=0
  if [ -n "$CACHE_ENDPOINT" ] && [ -n "$bundle_scope" ]; then
    local ptr_tmp bundle_tmp tmp_repo digest=""
    ptr_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/bundle-ptr.XXXXXX.json")
    bundle_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/bundle-blob.XXXXXX.bundle")
    tmp_repo=$(mktemp -d "${TMPDIR:-/tmp/lung-work}/bundle-repo.XXXXXX")
    rm -rf "$tmp_repo"
    if cache_curl -o "$ptr_tmp" "${CACHE_ENDPOINT}/${bundle_scope#/}/latest.json" 2>/dev/null; then
      digest=$(python3 -c '
import json, sys
try:
    d = json.load(open(sys.argv[1]))
    v = d.get("digest", "")
    if isinstance(v, str) and v:
        print(v)
except Exception:
    pass
' "$ptr_tmp" 2>/dev/null || true)
    fi
    if [ -n "$digest" ] && cache_get "$bundle_scope" "$digest" "$bundle_tmp"; then
      if git clone -q "$bundle_tmp" "$tmp_repo" 2>/dev/null; then
        if [ -n "$repo_url" ]; then
          git -C "$tmp_repo" remote set-url origin "$repo_url" 2>/dev/null || true
          git -C "$tmp_repo" fetch -q origin "$branch" 2>/dev/null || true
          git -C "$tmp_repo" checkout -q -B "$branch" "origin/$branch" 2>/dev/null || true
        fi
        mv "$tmp_repo" "$repo_dir"
        restored=1
        log "restored git bundle (${bundle_scope}/${digest} -> ${repo_dir})"
      else
        rm -rf "$tmp_repo"
        log "warning: git clone from bundle failed; falling back to remote clone"
      fi
    else
      log "warning: git bundle unavailable or failed digest check (${bundle_scope}); falling back to remote clone"
    fi
    rm -f "$ptr_tmp" "$bundle_tmp"
  fi

  if [ "$restored" = "0" ] && [ -n "$repo_url" ]; then
    if git clone -q --branch "$branch" "$repo_url" "$repo_dir" 2>/dev/null; then
      log "cloned repository via fail-open fallback (${repo_dir})"
    else
      log "warning: fail-open git clone failed for ${repo_url}"
    fi
  fi
}

refresh_git_bundle_if_needed() {
  local repo_dir="${LUNG_REPO_DIR:-}"
  local bundle_scope="${LUNG_BUNDLE_SCOPE:-}"
  local branch="${LUNG_BUNDLE_BRANCH:-main}"

  [ -n "$CACHE_ENDPOINT" ] && [ -n "$bundle_scope" ] && [ -d "$repo_dir/.git" ] || return 0
  [ "$CACHE_READ_ONLY" != "1" ] || return 0

  if git -C "$repo_dir" remote get-url origin >/dev/null 2>&1; then
    git -C "$repo_dir" fetch -q origin "$branch" 2>/dev/null || return 0
  fi

  local head_ref="origin/${branch}"
  if ! git -C "$repo_dir" rev-parse --verify "$head_ref" >/dev/null 2>&1; then
    head_ref="HEAD"
  fi
  local target_commit
  target_commit=$(git -C "$repo_dir" rev-parse "$head_ref" 2>/dev/null) || return 0

  local hdr_tmp ptr_tmp bundle_commit="" etag=""
  hdr_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/bundle-hdr.XXXXXX")
  ptr_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/bundle-ptr.XXXXXX.json")
  if cache_curl -D "$hdr_tmp" -o "$ptr_tmp" "${CACHE_ENDPOINT}/${bundle_scope#/}/latest.json" 2>/dev/null; then
    bundle_commit=$(python3 -c '
import json, sys
try:
    d = json.load(open(sys.argv[1]))
    v = d.get("commit", "")
    if isinstance(v, str):
        print(v)
except Exception:
    pass
' "$ptr_tmp" 2>/dev/null || true)
    etag=$(awk 'BEGIN{IGNORECASE=1} /^etag:/ {gsub(/\r/, "", $2); print $2; exit}' "$hdr_tmp")
  fi
  rm -f "$hdr_tmp" "$ptr_tmp"

  local needs_refresh=0
  if [ -z "$bundle_commit" ]; then
    needs_refresh=1
  elif [ "$bundle_commit" = "$target_commit" ]; then
    needs_refresh=0
  elif git -C "$repo_dir" merge-base --is-ancestor "$bundle_commit" "$target_commit" 2>/dev/null; then
    local behind
    behind=$(git -C "$repo_dir" rev-list --count "${bundle_commit}..${target_commit}" 2>/dev/null || echo 0)
    if [ "$behind" -gt "$BUNDLE_REFRESH_BEHIND" ]; then
      needs_refresh=1
    fi
  else
    needs_refresh=1
  fi

  [ "$needs_refresh" = "1" ] || return 0

  local bundle_tmp new_ptr
  bundle_tmp=$(mktemp "${TMPDIR:-/tmp/lung-work}/bundle-new.XXXXXX.bundle")
  new_ptr=$(mktemp "${TMPDIR:-/tmp/lung-work}/bundle-new.XXXXXX.json")
  if ! git -C "$repo_dir" bundle create "$bundle_tmp" "$head_ref" 2>/dev/null; then
    rm -f "$bundle_tmp" "$new_ptr"
    log "warning: failed to create git bundle for ${repo_dir}"
    return 0
  fi
  local new_digest
  new_digest=$(sha256sum "$bundle_tmp" | awk '{print $1}')

  if ! cache_put "$bundle_scope" "$new_digest" "$bundle_tmp"; then
    rm -f "$bundle_tmp" "$new_ptr"
    log "warning: failed to upload git bundle ${bundle_scope}/${new_digest}"
    return 0
  fi
  rm -f "$bundle_tmp"

  python3 - "$new_ptr" "$bundle_scope" "$new_digest" "$target_commit" "$branch" <<'PY'
import json, sys, datetime
out, scope, digest, commit, branch = sys.argv[1:6]
with open(out, "w") as f:
    json.dump({
        "scope": scope,
        "digest": digest,
        "commit": commit,
        "branch": branch,
        "updated_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }, f)
PY

  local -a cas_args=(-H "Content-Type: application/json")
  if [ -n "$etag" ]; then
    cas_args+=(-H "If-Match: $etag")
  else
    cas_args+=(-H "If-None-Match: *")
  fi
  if cache_curl -X PUT -T "$new_ptr" "${cas_args[@]}" "${CACHE_ENDPOINT}/${bundle_scope#/}/latest.json" >/dev/null 2>&1; then
    log "refreshed git bundle (${bundle_scope}/${new_digest} at ${target_commit})"
  else
    log "warning: atomic bundle pointer update skipped or raced (${bundle_scope})"
  fi
  rm -f "$new_ptr"
}

hydrate_caches() {
  restore_archive_cache "lake" "${LUNG_LAKE_CACHE_SCOPE:-}" "${LUNG_LAKE_CACHE_DIGEST:-}" "${LUNG_LAKE_CACHE_DIR:-}"
  restore_archive_cache "pnpm" "${LUNG_PNPM_CACHE_SCOPE:-}" "${LUNG_PNPM_CACHE_DIGEST:-}" "${LUNG_PNPM_CACHE_DIR:-}"
  if [ -n "${LUNG_PNPM_CACHE_DIR:-}" ] && [ -d "${LUNG_PNPM_CACHE_DIR:-}" ]; then
    export PNPM_STORE_PATH="$LUNG_PNPM_CACHE_DIR"
  fi
  restore_git_bundle
}

# ---------------------------------------------------------------------------
# 3. Minimal HTTP readiness/health server for Cloudflare Containers
# ---------------------------------------------------------------------------
HEALTH_PORT="${LUNG_HEALTH_PORT:-8080}"
HEALTH_PID=""
DRAINING=0

start_health_server() {
  [ "${LUNG_DISABLE_HEALTH_SERVER:-0}" = "0" ] || return 0
  node -e '
    const http = require("node:http");
    const port = Number(process.env.LUNG_HEALTH_PORT || 8080);
    let draining = false;
    process.on("SIGUSR1", () => { draining = true; });
    const srv = http.createServer((req, res) => {
      if (req.url === "/healthz" || req.url === "/") {
        res.writeHead(draining ? 503 : 200, { "content-type": "application/json" });
        res.end(JSON.stringify({
          ok: !draining,
          draining,
          host: process.env.LUNG_HOST || "",
          image_tag: process.env.LUNG_IMAGE_TAG || "",
          commit: process.env.LUNG_COMMIT || ""
        }));
        return;
      }
      res.writeHead(404);
      res.end();
    });
    srv.listen(port, "0.0.0.0");
  ' &
  HEALTH_PID=$!
}

# ---------------------------------------------------------------------------
# 4. Graceful rolling-update drain (SIGTERM / SIGINT)
# ---------------------------------------------------------------------------
CHILD_PID=""

on_exit() {
  if [ "${MODE:-}" != "health" ]; then
    revoke_openrouter_key
  fi
}

shutdown() {
  trap - TERM INT
  DRAINING=1
  log "draining (image_tag=${LUNG_IMAGE_TAG:-unknown})"
  touch "$LUNG_HOME/pool.off"
  if [ -n "$HEALTH_PID" ] && kill -0 "$HEALTH_PID" 2>/dev/null; then
    kill -USR1 "$HEALTH_PID" 2>/dev/null || true
  fi
  if [ -n "$CHILD_PID" ] && kill -0 "$CHILD_PID" 2>/dev/null; then
    kill -TERM "$CHILD_PID" 2>/dev/null || true
    wait "$CHILD_PID" 2>/dev/null || true
  fi
  if [ -n "$HEALTH_PID" ] && kill -0 "$HEALTH_PID" 2>/dev/null; then
    kill -TERM "$HEALTH_PID" 2>/dev/null || true
    wait "$HEALTH_PID" 2>/dev/null || true
  fi
  revoke_openrouter_key
  exit 0
}
trap shutdown TERM INT
trap on_exit EXIT

# ---------------------------------------------------------------------------
# 5. Dispatch mode
# ---------------------------------------------------------------------------
QUEUE="${LUNG_QUEUE:-pool}"
LEASE_S="${LUNG_POOL_LEASE:-120}"
BEAT_S="${LUNG_POOL_BEAT:-30}"
POLL_S="${LUNG_POLL_INTERVAL_S:-20}"

case "$MODE" in
  health)
    # Probe DB connectivity (fail closed if unreachable)
    psql -X -qtA -c "select 1" >/dev/null || die "Postgres unreachable"
    echo "ok"
    ;;
  work)
    mint_run_credentials
    hydrate_caches
    rc=0
    lung-work "$@" || rc=$?
    refresh_git_bundle_if_needed
    exit "$rc"
    ;;
  steward)
    mint_run_credentials
    hydrate_caches
    rc=0
    lung-steward "$@" || rc=$?
    exit "$rc"
    ;;
  once)
    mint_run_credentials
    hydrate_caches
    # Single lung-serve tick against Postgres (@db loads host profile from lung.host_profiles)
    rc=0
    lung-serve @db "$QUEUE" "$LEASE_S" "$BEAT_S" || rc=$?
    refresh_git_bundle_if_needed
    exit "$rc"
    ;;
  serve)
    mint_run_credentials
    hydrate_caches
    start_health_server
    log "starting serve loop (host=${LUNG_HOST}, queue=${QUEUE}, image_tag=${LUNG_IMAGE_TAG:-unknown})"
    while [ "$DRAINING" = "0" ]; do
      lung-serve @db "$QUEUE" "$LEASE_S" "$BEAT_S" &
      CHILD_PID=$!
      wait "$CHILD_PID" || rc=$?
      CHILD_PID=""
      [ "$DRAINING" = "0" ] || break
      refresh_git_bundle_if_needed
      sleep "$POLL_S" &
      CHILD_PID=$!
      wait "$CHILD_PID" || true
      CHILD_PID=""
    done
    shutdown
    ;;
esac
