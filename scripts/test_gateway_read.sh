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
  *"from lung.decisions"*) cat "$T/decisions" ;;
  *"from lung.project_providers"*) cat "$T/providers" ;;
  *"from lung.project_model_routes"*) cat "$T/routes" ;;
  *"lung.cancel("*) cat "$T/cancel_ans" ;;
  *"begin;"*) cat "$T/sql_log" >/dev/null 2>&1 || true; echo "COMMIT" ;;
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
printf '{"decision_id":"00000000-0000-7000-8000-000000000080","decision_number":80,"scope_type":"project","scope_id":"00000000-0000-7000-8000-000000000001","areas":["state-db"],"title":"State lives in DB","status":"accepted","decided_at":"2026-11-24T00:00:00Z","decided_by":"00000000-0000-7000-8000-000000002001","sections":{"context":"c","decision":"d","consequences":"q","open_questions":"","alternatives_considered":""},"design_doc_refs":[]}
{"decision_id":"00000000-0000-7000-8000-000000000081","decision_number":81,"scope_type":"project","scope_id":"00000000-0000-7000-8000-000000000001","areas":["gateway"],"title":"No feature flags","status":"proposed","decided_at":null,"decided_by":null,"sections":{"context":"c","decision":"d","consequences":"q","open_questions":"","alternatives_considered":""},"design_doc_refs":[]}
{"decision_id":"00000000-0000-7000-8000-000000000082","decision_number":82,"scope_type":"project","scope_id":"00000000-0000-7000-8000-000000000001","areas":["migrations"],"title":"Adopt pgroll","status":"accepted","decided_at":"2026-11-25T00:00:00Z","decided_by":"00000000-0000-7000-8000-000000002001","sections":{"context":"c","decision":"d","consequences":"q","open_questions":"","alternatives_considered":""},"design_doc_refs":[]}
' > "$T/decisions"
echo "t" > "$T/cancel_ans"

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
cors=$(curl -sS -D - -o /dev/null -H "Origin: http://localhost:5173" "http://127.0.0.1:$PORT/healthz" | grep -i '^access-control-allow-origin:' | tr -d '
')
echo "$cors" | grep -qi 'http://localhost:5173' && ran_case || fail "CORS header missing for localhost:5173 ($cors)"

# 3. /v1/views/fleet.v1 (backwards-compatible + pagination + filtering)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1")
[ "$code" = 200 ] && jq -e '.view == "fleet.v1" and .tenant == "loamis" and .freshness == "live" and (.data.sections.queue | length) == 2 and .data.total == 2 and .data.limit == 20 and .data.offset == 0 and (.data.items | length) == 2 and (.data.summary.portfolio | length) == 1' "$T/body" >/dev/null && ran_case || fail "fleet.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1?limit=1&offset=1&status=landed&q=d")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.limit == 1 and .data.offset == 1 and (.data.items | length) == 0' "$T/body" >/dev/null && ran_case || fail "fleet.v1 pagination/filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1?status=ready")
[ "$code" = 200 ] && jq -e '.data.total == 1 and (.data.items | length) == 1 and .data.items[0].row.id == "a"' "$T/body" >/dev/null && ran_case || fail "fleet.v1 status filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1?limit=abc")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "fleet.v1 invalid limit did not return 400 ($code)"

# 4. /v1/views/register.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1")
[ "$code" = 200 ] && jq -e '.view == "register.v1" and .freshness == "live" and (.data.goals | length) == 1 and (.data.initiatives | length) == 1 and (.data.open_asks | length) == 1' "$T/body" >/dev/null && ran_case || fail "register.v1 failed ($code): $(cat "$T/body")"

# 5. /v1/views/decisions.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions.v1")
[ "$code" = 200 ] && jq -e '.view == "decisions.v1" and .freshness == "live" and .data.open_asks[0].ask_id == "A-1"' "$T/body" >/dev/null && ran_case || fail "decisions.v1 failed ($code): $(cat "$T/body")"

# 6. /v1/views/providers.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/providers.v1")
[ "$code" = 200 ] && jq -e '.view == "providers.v1" and .freshness == "live" and .data.projects[0].project == "p"' "$T/body" >/dev/null && ran_case || fail "providers.v1 failed ($code): $(cat "$T/body")"

# 6b. /v1/views/decisions-log.v1 (backwards-compatible + pagination + filtering)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1")
[ "$code" = 200 ] && jq -e '.view == "decisions-log.v1" and .freshness == "live" and .data.decisions[0].decision_number == 80 and .data.total == 3 and .data.limit == 20 and .data.offset == 0 and (.data.items | length) == 3' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1?limit=1&offset=1&status=accepted")
[ "$code" = 200 ] && jq -e '.data.total == 2 and .data.limit == 1 and .data.offset == 1 and (.data.items | length) == 1 and .data.items[0].decision_number == 82' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 pagination failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1?q=GATEWAY")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.items[0].decision_number == 81' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 q filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1?q=82")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.items[0].decision_number == 82' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 number filter failed ($code): $(cat "$T/body")"

# 6c. /v1/views/today.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/today.v1")
[ "$code" = 200 ] && jq -e '.view == "today.v1" and .tenant == "loamis" and .freshness == "live" and .data.kpis.fleet.active == 0 and .data.kpis.fleet.idle_paused == 0 and .data.kpis.needs_you == 1 and (.data.kpis.spend_24h_usd | startswith("$")) and (.data.needs_attention | length) >= 1 and .data.needs_attention[0].kind == "ask" and .data.needs_attention[0].id == "A-1" and (.data.in_flight | length) == 0' "$T/body" >/dev/null && ran_case || fail "today.v1 failed ($code): $(cat "$T/body")"

# 6d. Short read cache: cached within 5s, bypassed with ?refresh=1, invalidated by POST /v1/commands/*
echo '{"slug":"P0","title":"Updated cached","priority":0}' > "$T/goals"
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1")
[ "$code" = 200 ] && jq -e '.data.goals[0].title == "Fleet healthy"' "$T/body" >/dev/null && ran_case || fail "expected cached register.v1 response ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1?refresh=1")
[ "$code" = 200 ] && jq -e '.data.goals[0].title == "Updated cached"' "$T/body" >/dev/null && ran_case || fail "expected ?refresh=1 to bypass cache ($code): $(cat "$T/body")"

echo '{"slug":"P0","title":"After command","priority":0}' > "$T/goals"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"a"}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 200 ] || fail "POST /v1/commands/cancel for cache invalidation failed ($code)"
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1")
[ "$code" = 200 ] && jq -e '.data.goals[0].title == "After command"' "$T/body" >/dev/null && ran_case || fail "expected POST /v1/commands/* to invalidate cache ($code): $(cat "$T/body")"
echo '{"slug":"P0","title":"Fleet healthy","priority":0}' > "$T/goals"

# 7. Read-only views refuse POST with 405
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/fleet.v1")
[ "$code" = 405 ] && ran_case || fail "POST on view was not refused with 405 ($code)"

# 7b. POST /v1/commands/cancel (valid, empty id -> 400, not found -> 409)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"a"}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 200 ] && jq -e '.ok == true and .id == "a" and .queue == "pool"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/cancel failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":""}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 400 ] && ran_case || fail "empty cancel id did not return 400 ($code)"

echo "f" > "$T/cancel_ans"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"missing"}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 409 ] && ran_case || fail "missing cancel id did not return 409 ($code)"
echo "t" > "$T/cancel_ans"

# 7c. POST /v1/commands/providers-import (valid -> 200 providers.v1, invalid -> 400)
cat > "$T/prov_import.json" <<'JSON'
{"version":1,"projects":{"p":{"providers":[{"ref":"api-1","kind":"api-adapter","credential":{"source":"scope","ref":"p-api"},"allowance":{"id":"p-usd","unit":"credits","grant":{"unlimited":true},"period":"none","source":"counted","overage":"refused","check":["claim"]}}],"models":{"fast":[{"providerRef":"api-1","model":"m-1"}],"everyday":[{"providerRef":"api-1","model":"m-1"}],"frontier":[{"providerRef":"api-1","model":"m-1"}],"routeDefault":"everyday"},"limits":{"fusePico":100,"wallSeconds":60}}}}
JSON
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" --data-binary @"$T/prov_import.json" "http://127.0.0.1:$PORT/v1/commands/providers-import")
[ "$code" = 200 ] && jq -e '.view == "providers.v1" and .data.projects[0].project == "p"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/providers-import failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"version":1,"projects":{}}' "http://127.0.0.1:$PORT/v1/commands/providers-import")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "invalid providers-import did not return 400 ($code): $(cat "$T/body")"

stop_gateway

# 8. Fail-closed 503 when DB is unreachable
printf '#!/bin/sh
cat > /dev/null; exit 2
' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
start_gateway "$T/bin/psql.down"

for ep in /healthz /v1/views/fleet.v1 /v1/views/today.v1 /v1/views/register.v1 /v1/views/decisions.v1 /v1/views/decisions-log.v1 /v1/views/providers.v1; do
  code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT$ep")
  [ "$code" = 503 ] || fail "unreachable DB on $ep did not return 503 (got $code)"
done
ran_case

stop_gateway
ran_done test_gateway_read
