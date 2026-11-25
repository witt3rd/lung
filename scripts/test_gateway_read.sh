#!/usr/bin/env bash
# Offline process-boundary test of the read-only local gateway (`gateway/server.ts`) wrapping `lung-queue`:
# - Starts the gateway on localhost port 0 (random free port) backed by `.lake/build/bin/lung-queue` with a mock `psql`.
# - Verifies `GET /healthz`, `GET /v1/views/fleet.v1`, `GET /v1/views/register.v1`, `GET /v1/views/decisions.v1`, `GET /v1/views/providers.v1`.
# - Verifies CORS headers for localhost UI dev and 405 on non-GET methods.
# - Verifies fail-closed 503 when the backing store (`psql`) is unreachable (exit 2 -> lung-queue exit 3).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-gateway-test.XXXXXX")
SRV_PID=""
cleanup() {
  trap - EXIT INT TERM HUP
  [ -n "$SRV_PID" ] && kill "$SRV_PID" 2>/dev/null || true
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() { echo "tier1: gateway_read: $1" >&2; [ ! -f "$T/srv.err" ] || sed 's/^/     | /' "$T/srv.err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home" "$T/charters"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat)
case "\$q" in
  *"session_user"*) echo "ok reader" ;;
  *lung.snapshot*) cat "$T/snapshot" ;;
  *lung.outcomes*) cat "$T/outcomes" ;;
  *"from lung.goals"*) cat "$T/goals" ;;
  *"from lung.initiatives"*) cat "$T/initiatives" ;;
  *"from lung.asks"*) cat "$T/asks" ;;
  *"from lung.project_providers"*) cat "$T/providers" ;;
  *"from lung.project_model_routes"*) cat "$T/routes" ;;
esac
PSQL
chmod +x "$T/bin/psql"

printf '{"msg_id":1,"gen":0,"visible":true,"exhausted":false,"host":null,"enq_at":1000,"vt_at":1000,"db_now":2000,"body":{"id":"a","deps":[],"keys":[],"class":"impl","needs":["lean"],"project":"p","retries":1,"priority":5,"intent":"first"}}
' > "$T/snapshot"
printf '{"msg_id":10,"id":"d","gen":1,"host":"h1","at":1000,"body":{"outcome":"landed","kind":"verified","landedSha":"abc1234","project":"p","spentPico":5,"wallS":7}}
' > "$T/outcomes"
echo '{"project":"p","repoUrl":"u","version":1}' > "$T/charters/p.json"
echo '{"slug":"P0","title":"Fleet healthy","priority":0}' > "$T/goals"
echo '{"slug":"I-01","goal_slug":"P0","title":"First","status":"active","next_step":"do1","waits_on":"(none)","priority":0}' > "$T/initiatives"
echo '{"ask_id":"A-1","question":"Approve?","reason_code":"clarification","status":"open","priority_rank":0}' > "$T/asks"
printf '{"project_id":"00000000-0000-7000-8000-000000000001","project":"p","provider_ref":"api-1","provider_kind":"api-adapter","priority":0,"credential_source":"scope","credential_ref":"p-api","allowance_id":"p-usd","adapter":{},"version":1}
' > "$T/providers"
printf '{"project_id":"00000000-0000-7000-8000-000000000001","model_class":"everyday","hop_order":0,"provider_ref":"api-1","model_id":"m-1","reasoning":null,"cache_word":null,"is_default":true,"version":1}
' > "$T/routes"

jq -n '{id:"h1", queue:{host:"x", port:6000, db:"d"}, fleet_bucket_seconds:100000000000}' > "$T/profile.json"

start_gateway() {
  local psql_bin=$1
  env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T" LUNG_HOME="$T/home"     LUNG_HOST_PROFILE="$T/profile.json" LUNG_CHARTERS_DIR="$T/charters"     LUNG_POOL_PSQL="$psql_bin" LUNG_QUEUE_BIN="$Q"     LUNG_GATEWAY_PORT=0 LUNG_GATEWAY_TENANT=loamis     node --experimental-strip-types gateway/server.ts > "$T/srv.out" 2> "$T/srv.err" &
  SRV_PID=$!
  for _ in $(seq 100); do grep -q '^PORT ' "$T/srv.out" && break; sleep 0.05; done
  PORT=$(sed -n 's/^PORT //p' "$T/srv.out")
  [ -n "$PORT" ] || fail "gateway did not print PORT"
}

stop_gateway() {
  [ -n "$SRV_PID" ] && kill "$SRV_PID" 2>/dev/null && wait "$SRV_PID" 2>/dev/null || true
  SRV_PID=""
}

start_gateway "$T/bin/psql"

# 1. /healthz
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/healthz")
[ "$code" = 200 ] && jq -e '.ok == true and .status == "ok"' "$T/body" >/dev/null && ran_case || fail "/healthz failed ($code)"

# 2. CORS headers on localhost origin
cors=$(curl -sS -D - -o /dev/null -H "Origin: http://localhost:5173" "http://127.0.0.1:$PORT/healthz" | grep -i '^access-control-allow-origin:' | tr -d '')
echo "$cors" | grep -qi 'http://localhost:5173' && ran_case || fail "CORS header missing for localhost:5173 ($cors)"

# 3. /v1/views/fleet.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1")
[ "$code" = 200 ] && jq -e '.view == "fleet.v1" and .tenant == "loamis" and .freshness == "live" and (.data.sections.queue | length) == 2' "$T/body" >/dev/null && ran_case || fail "fleet.v1 failed ($code): $(cat "$T/body")"

# 4. /v1/views/register.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1")
[ "$code" = 200 ] && jq -e '.view == "register.v1" and .freshness == "live" and (.data.goals | length) == 1 and (.data.initiatives | length) == 1 and (.data.open_asks | length) == 1' "$T/body" >/dev/null && ran_case || fail "register.v1 failed ($code): $(cat "$T/body")"

# 5. /v1/views/decisions.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions.v1")
[ "$code" = 200 ] && jq -e '.view == "decisions.v1" and .freshness == "live" and .data.open_asks[0].ask_id == "A-1"' "$T/body" >/dev/null && ran_case || fail "decisions.v1 failed ($code): $(cat "$T/body")"

# 6. /v1/views/providers.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/providers.v1")
[ "$code" = 200 ] && jq -e '.view == "providers.v1" and .freshness == "live" and .data.projects[0].project == "p"' "$T/body" >/dev/null && ran_case || fail "providers.v1 failed ($code): $(cat "$T/body")"

# 7. Read-only: POST refused with 405
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/fleet.v1")
[ "$code" = 405 ] && ran_case || fail "POST was not refused with 405 ($code)"

stop_gateway

# 8. Fail-closed 503 when DB is unreachable
printf '#!/bin/sh
cat > /dev/null; exit 2
' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
start_gateway "$T/bin/psql.down"

for ep in /healthz /v1/views/fleet.v1 /v1/views/register.v1 /v1/views/decisions.v1 /v1/views/providers.v1; do
  code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT$ep")
  [ "$code" = 503 ] || fail "unreachable DB on $ep did not return 503 (got $code)"
done
ran_case

stop_gateway
ran_done test_gateway_read
