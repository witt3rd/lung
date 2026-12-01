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
  exit 0
}
trap shutdown TERM INT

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
    exec lung-work "$@"
    ;;
  steward)
    exec lung-steward "$@"
    ;;
  once)
    # Single lung-serve tick against Postgres (@db loads host profile from lung.host_profiles)
    exec lung-serve @db "$QUEUE" "$LEASE_S" "$BEAT_S"
    ;;
  serve)
    start_health_server
    log "starting serve loop (host=${LUNG_HOST}, queue=${QUEUE}, image_tag=${LUNG_IMAGE_TAG:-unknown})"
    while [ "$DRAINING" = "0" ]; do
      lung-serve @db "$QUEUE" "$LEASE_S" "$BEAT_S" &
      CHILD_PID=$!
      wait "$CHILD_PID" || rc=$?
      CHILD_PID=""
      [ "$DRAINING" = "0" ] || break
      sleep "$POLL_S" &
      CHILD_PID=$!
      wait "$CHILD_PID" || true
      CHILD_PID=""
    done
    shutdown
    ;;
esac
