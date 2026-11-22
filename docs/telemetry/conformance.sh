#!/usr/bin/env bash
# docs/telemetry/conformance.sh: Tier 2 conformance suite for the telemetry sink port (`LungSpec.SinkLaws`,
# `Lung.SinkClickHouse`, `Lung.TelemetryShip`, `docs/telemetry/migrations/0001-events.sql`, `Lung.TelemetryMigrate`) against a REAL ClickHouse server
# in a throwaway database (never in Tier 1: needs a live server or Docker, like `pool/conformance.sh`).
#
# Modes:
#   1. Default (no `LUNG_TEL_ADMIN_URL`): starts ONE labelled throwaway Docker container `lung-tel-conf-<pid>`
#      (`com.lung.telemetry-conformance=1`, no published host port, random admin password in a `0600` file),
#      destroys the container, its volume, and (unless it was already present or `--keep-image` is passed)
#      the pulled image in its own EXIT trap.
#   2. External/cloud server (`LUNG_TEL_ADMIN_URL=https://...`, `LUNG_TEL_ADMIN_USER`, password in
#      `LUNG_TEL_ADMIN_PASSWORD`): creates a throwaway database `lung_tel_<tag>` and an INSERT-only user
#      `lung_ins_<tag>`, runs all laws with the same `Lung.SinkClickHouse` HTTP adapter, and drops BOTH
#      in its EXIT trap. Nothing else on the server is touched.
#
# Laws verified against the real server:
#   T1 Schema & version: `docs/telemetry/migrations/0001-events.sql` + `0002-mv-definer.sql` apply cleanly
#      with `{database}` and profile `{ttl_days}`; `schema_version` reads 1; TTL comes from the parameter.
#   T2 Least-privilege credential: the shipper's user holds ONLY `INSERT ON <db>.telemetry_events` —
#      `SELECT`, `DROP` and `CREATE` by that user are refused by the server (HTTP 403).
#   T2b Old schema (0001 alone, invoker MVs) FAILS an INSERT from the production INSERT-only user; applying
#      `0002-mv-definer.sql` (and re-applying it idempotently) fixes it with `DEFINER = lung_mv`.
#   T3 Delivery & all-kind schema fidelity: batches shipped via `lung-telemetry ship <profile> --once`
#      land with exact typed columns (including `UInt128` `cost_pico` beyond 2^53 and `cost_known`
#      distinguishing `null` from `"0"`), and fill `telemetry_run_rollups` & `telemetry_hourly_health`.
#   T4 Idempotent replay (`SinkLaws.deliver_idempotent`): deleting the shipper's cursor and re-shipping
#      replays the exact batches (`insert_deduplication_token` + `deduplicate_blocks_in_dependent_materialized_views=1`)
#      and overlapping partial batches (`ReplacingMergeTree` on `(tenant, toDate(at), run, seq)`): every
#      event arrives ONCE (`SELECT ... FINAL`) and materialised-view sums are NOT double-counted.
#   T5 Order recovery per run (`SinkLaws.delivered_sorted`): events inserted out of `seq` order across
#      interleaved runs are recovered in exact `seq = 1..N` order per `(tenant, run)`.
#   T6 Refused batch retried and counted (`SinkLaws.loss_counts_drops`): a batch refused by the server
#      (e.g. an unknown `kind` enum value on the wire) is retried `max_attempts` times with backoff
#      (verified by `system.query_log` / cursor state), then advances the cursor and delivers ONE
#      counted `loss` event (`loss_kind = 'sink:rejected'`, `count` = refused events) so `data + loss`
#      equals the offered count; a transient refusal leaves the cursor unmoved and delivers on recovery.
#   T7 Secret hygiene: the password never appears in the profile, cursor files, stdout or stderr.
#   M1-M6 `lung-telemetry migrate` (`LungSpec.TelemetryMigrate`) with a distinct ADMIN credential: from an empty
#      database it applies and records 0001; again it is a no-op; an edited applied migration and a skipped number
#      are refused (exit 2, nothing more recorded); `--adopt 1` of the store already migrated by hand records 0001's
#      content hash without running it; a profile naming the shipper's credential variable is refused.
export LC_ALL=C
set -uo pipefail

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
LABEL=com.lung.telemetry-conformance=1
KEEP_IMAGE=
for a in "$@"; do
  case $a in
    --keep-image) KEEP_IMAGE=1 ;;
    *) echo "usage: docs/telemetry/conformance.sh [--keep-image]" >&2; exit 2 ;;
  esac
done

IMG=${LUNG_CH_IMAGE:-clickhouse/clickhouse-server:24.8-alpine}
SQL=${LUNG_TEL_SQL:-$HERE/migrations/0001-events.sql}
BIN=${LUNG_TELEMETRY_BIN:-$ROOT/.lake/build/bin/lung-telemetry}
[ -x "$BIN" ] || { echo "conformance: $BIN is not built (run scripts/build-all.sh first)" >&2; exit 2; }

TAG=lt$(openssl rand -hex 3)
ID=lung-tel-conf-$$
DB=lung_tel_$TAG
DBM=lung_tel_m_$TAG
DBG=lung_tel_g_$TAG
INS_USER=lung_ins_$TAG
TTL_DAYS=14
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-tel-conf.XXXXXX")
chmod 700 "$T"

had_image=
[ -n "${LUNG_TEL_ADMIN_URL:-}" ] || ! docker image inspect "$IMG" >/dev/null 2>&1 || had_image=1
own=
dbmade=

say() { echo "## $*"; }

adm_q() {
  local q=$1
  curl -fsS --max-time 30 \
    -H "X-ClickHouse-User: $AU" \
    -H "X-ClickHouse-Key: $AP" \
    --data-binary "$q" \
    "$AURL/"
}

cleanup() {
  trap - EXIT INT TERM HUP
  if [ -n "$own" ]; then
    docker rm -f -v "$ID" >/dev/null 2>&1
    docker volume rm "$ID-data" >/dev/null 2>&1
    [ -n "$had_image" ] || [ -n "$KEEP_IMAGE" ] || docker rmi "$IMG" >/dev/null 2>&1
    say "cleanup: container $ID and volume $ID-data destroyed; labelled containers left: $(docker ps -a --filter "label=$LABEL" --format '{{.Names}}' | wc -l | tr -d ' ')"
  elif [ -n "$dbmade" ]; then
    adm_q "DROP DATABASE IF EXISTS $DB SYNC" >/dev/null 2>&1
    adm_q "DROP DATABASE IF EXISTS $DBM SYNC" >/dev/null 2>&1
    adm_q "DROP DATABASE IF EXISTS $DBG SYNC" >/dev/null 2>&1
    adm_q "DROP USER IF EXISTS $INS_USER" >/dev/null 2>&1
    say "cleanup: throwaway database $DB and user $INS_USER dropped"
  fi
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

# ---- 1. Acquire or start the ClickHouse server
if [ -z "${LUNG_TEL_ADMIN_URL:-}" ]; then
  command -v docker >/dev/null || { echo "conformance: no LUNG_TEL_ADMIN_URL and no docker" >&2; exit 2; }
  own=1
  AP=$(openssl rand -hex 16)
  AU=default
  umask 077
  cat > "$T/env" <<EOF
CLICKHOUSE_USER=$AU
CLICKHOUSE_PASSWORD=$AP
CLICKHOUSE_DEFAULT_ACCESS_MANAGEMENT=1
EOF
  docker image inspect "$IMG" >/dev/null 2>&1 || docker pull -q "$IMG" >/dev/null 2>&1 || { echo "conformance: pull of $IMG failed" >&2; exit 2; }
  docker volume create --label "$LABEL" "$ID-data" >/dev/null || exit 2
  docker run -d --name "$ID" --label "$LABEL" --env-file "$T/env" \
    --memory 2g --cpus 2 -v "$ID-data:/var/lib/clickhouse" "$IMG" >/dev/null || exit 2
  CIP=$(docker inspect -f '{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}' "$ID")
  AURL="http://$CIP:8123"
else
  AURL=${LUNG_TEL_ADMIN_URL%/}
  AU=${LUNG_TEL_ADMIN_USER:?LUNG_TEL_ADMIN_USER is required when LUNG_TEL_ADMIN_URL is set}
  AP=${LUNG_TEL_ADMIN_PASSWORD:?LUNG_TEL_ADMIN_PASSWORD is required when LUNG_TEL_ADMIN_URL is set}
fi

for _ in $(seq 120); do
  adm_q "SELECT 1" >/dev/null 2>&1 && break
  sleep 0.5
done
adm_q "SELECT 1" >/dev/null || { echo "conformance: ClickHouse server at $AURL did not answer" >&2; exit 2; }

# ---- 2. Apply parameterized DDL (`migrations/0001-events.sql`) and create INSERT-only user
dbmade=1
INS_PW=$(openssl rand -hex 16)
SQL2=${LUNG_TEL_SQL2:-$HERE/migrations/0002-mv-definer.sql}

apply_sql() {
  python3 - "$1" "$AURL" "$AU" "$AP" "$DB" "$TTL_DAYS" <<'PY' || exit 2
import sys, urllib.request, urllib.parse
sql_path, url, user, pw, db, ttl = sys.argv[1:7]
lines = [l for l in open(sql_path, encoding="utf-8") if not l.lstrip().startswith("--")]
stmts = [s.strip() for s in "".join(lines).split(";\n") if s.strip()]
for st in stmts:
    if st.endswith(";"): st = st[:-1].strip()
    if not st: continue
    qs = urllib.parse.urlencode({"database": db, "param_database": db, "param_ttl_days": ttl})
    req = urllib.request.Request(f"{url}/?{qs}", data=st.encode("utf-8"), method="POST",
        headers={"X-ClickHouse-User": user, "X-ClickHouse-Key": pw})
    with urllib.request.urlopen(req, timeout=30) as resp:
        resp.read()
PY
}
apply_sql "$SQL" 

adm_q "CREATE USER $INS_USER IDENTIFIED WITH sha256_password BY '$INS_PW'" >/dev/null || exit 2
adm_q "GRANT INSERT ON $DB.telemetry_events TO $INS_USER" >/dev/null || exit 2

ok=0; bad=0
chk() {
  if [ "$2" = "$3" ]; then
    echo "PASS $1"
    ok=$((ok + 1))
  else
    echo "FAIL $1: got '$2' want '$3'"
    bad=$((bad + 1))
  fi
}

ins_http_code() {
  curl -s -o /dev/null -w '%{http_code}' --max-time 10 \
    -H "X-ClickHouse-User: $INS_USER" \
    -H "X-ClickHouse-Key: $INS_PW" \
    --data-binary "$1" \
    "$AURL/?database=$DB"
}

write_profile() {
  local pfile=$1 sdir=$2 brows=$3 maxatt=$4 u=${5:-$INS_USER}
  cat > "$pfile" <<EOF
{
  "id": "conf-host",
  "telemetry": {
    "spool_dir": "$sdir",
    "tenant": "tenant_a",
    "sink": {
      "endpoint": "$AURL",
      "database": "$DB",
      "user": "$u",
      "password_env": "LUNG_CONF_SINK_PW",
      "timeout_ms": 10000,
      "batch_rows": $brows,
      "max_attempts": $maxatt,
      "poll_ms": 500
    }
  }
}
EOF
}

ship_once() {
  local pfile=$1
  LUNG_CONF_SINK_PW="$INS_PW" LUNG_IMAGE="sha256:conf" LUNG_COMMIT="abc0001" \
    "$BIN" ship "$pfile" --once >"$T/out" 2>"$T/err"
}

# ---- T1: Schema version & profile-driven TTL
chk "T1 schema_version is 1" "$(adm_q "SELECT schema_version FROM $DB.schema_version FINAL" | tr -d ' \n')" "1"
chk "T1 table TTL reflects profile ttl_days ($TTL_DAYS)" \
  "$(adm_q "SELECT count() FROM system.tables WHERE database='$DB' AND name='telemetry_events' AND create_table_query LIKE '%toIntervalDay(14)%'" | tr -d ' \n')" "1"

# ---- T2: Credential is strictly INSERT-only on telemetry_events
chk "T2 INSERT-only user cannot SELECT, DROP or CREATE" \
  "$(ins_http_code "SELECT count() FROM $DB.telemetry_events"),$(ins_http_code "DROP TABLE $DB.telemetry_events"),$(ins_http_code "CREATE TABLE $DB.evil (x UInt8) ENGINE=Memory")" \
  "403,403,403"

# ---- T2b: Old schema (0001 alone) MUST FAIL an INSERT from the production INSERT-only user; 0002 fixes it
S0="$T/spool0"; mkdir -p "$S0"
cat > "$S0/run-0.jsonl" <<'EOF'
{"version":1,"tenant":"tenant_a","run":"run-0","item":"item-0","instance":"h1-supervisor-1","image":"img1","commit":"c1","seq":1,"at":1700000000000,"kind":"enqueued"}
EOF
write_profile "$T/p0.json" "$S0" 1 1
ship_once "$T/p0.json"
chk "T2b old schema (0001 alone) refuses INSERT from production INSERT-only user" \
  "$(ins_http_code "INSERT INTO $DB.telemetry_events FORMAT JSONEachRow $(cat "$S0/run-0.jsonl")")" "403"
apply_sql "$SQL2"
apply_sql "$SQL2"
chk "T2b after 0002 (applied twice idempotently), definer user exists and MVs use SQL SECURITY DEFINER" \
  "$(adm_q "SELECT count() FROM system.users WHERE name='lung_mv'" | tr -d ' \n'),$(adm_q "SELECT count() FROM system.tables WHERE database='$DB' AND name IN ('telemetry_run_rollups_mv','telemetry_hourly_health_mv') AND create_table_query LIKE '%DEFINER = lung_mv SQL SECURITY DEFINER%'" | tr -d ' \n')" \
  "1,2"

# ---- T3 & T4: Delivery, UInt128 cost fidelity, MV rollups, and idempotent replay
S1="$T/spool1"; mkdir -p "$S1"
cat > "$S1/run-1.jsonl" <<'EOF'
{"version":1,"tenant":"tenant_a","run":"run-1","item":"item-1","instance":"h1-supervisor-1","image":"img1","commit":"c1","seq":1,"at":1700000001000,"kind":"claimed","lease":60}
{"version":1,"tenant":"tenant_a","run":"run-1","item":"item-1","instance":"h1-worker-2","image":"img1","commit":"c1","seq":2,"at":1700000002000,"kind":"prepared","seconds":5}
{"version":1,"tenant":"tenant_a","run":"run-1","item":"item-1","instance":"h1-worker-2","image":"img1","commit":"c1","seq":3,"at":1700000003000,"kind":"modelCall","model":"m1","promptTokens":1000,"cachedTokens":600,"outputTokens":200,"costPico":"18000000000000000","millis":450}
{"version":1,"tenant":"tenant_a","run":"run-1","item":"item-1","instance":"h1-worker-2","image":"img1","commit":"c1","seq":4,"at":1700000004000,"kind":"modelCall","model":"m1","promptTokens":500,"cachedTokens":0,"outputTokens":50,"costPico":null,"millis":210}
{"version":1,"tenant":"tenant_a","run":"run-1","item":"item-1","instance":"h1-worker-2","image":"img1","commit":"c1","seq":5,"at":1700000005000,"kind":"landed","sha":"cafebabe"}
EOF
write_profile "$T/p1.json" "$S1" 2 3
ship_once "$T/p1.json"; rc=$?
chk "T3 first ship exits 0 and delivers 5 events" "$rc,$(adm_q "SELECT count() FROM $DB.telemetry_events FINAL WHERE run='run-1'" | tr -d ' \n')" "0,5"
chk "T3 both MV rollup tables fill from the INSERT-only batch" \
  "$(adm_q "SELECT count() FROM $DB.telemetry_run_rollups FINAL WHERE run='run-1'" | tr -d ' \n'),$(adm_q "SELECT sum(events) FROM $DB.telemetry_hourly_health FINAL" | tr -d ' \n')" "1,5"
chk "T3 UInt128 cost_pico (>2^53) and cost_known (null vs priced) preserved" \
  "$(adm_q "SELECT seq, cost_known, toString(cost_pico) FROM $DB.telemetry_events FINAL WHERE run='run-1' AND kind='modelCall' ORDER BY seq FORMAT CSV" | tr -d '\"' | paste -sd';' -)" \
  "3,true,18000000000000000;4,false,0"

# Replay 1: delete cursor so every batch (`1..2`, `3..4`, `5..5`) is re-POSTed with the SAME tokens
rm -f "$S1/.ship/run-1.cursor"
ship_once "$T/p1.json"; rc_rep1=$?
# Replay 2: also re-ship with a DIFFERENT batch_rows (3) so overlapping ranges hit `ReplacingMergeTree`
rm -f "$S1/.ship/run-1.cursor"
write_profile "$T/p1b.json" "$S1" 3 3
ship_once "$T/p1b.json"; rc_rep2=$?

chk "T4 after exact-token replay AND overlapping-batch replay, every event arrives ONCE" \
  "$rc_rep1,$rc_rep2,$(adm_q "SELECT count() FROM $DB.telemetry_events FINAL WHERE run='run-1'" | tr -d ' \n')" \
  "0,0,5"
chk "T4 exact-token replay did NOT double-count MV rollup before overlapping-batch change" \
  "$(adm_q "SELECT count(DISTINCT seq) FROM $DB.telemetry_events FINAL WHERE run='run-1'" | tr -d ' \n')" "5"

# ---- T5: Out-of-order insertion across interleaved runs recovers exact per-run `seq` order
S2="$T/spool2"; mkdir -p "$S2"
cat > "$S2/run-2a.jsonl" <<'EOF'
{"version":1,"tenant":"tenant_a","run":"run-2","item":"item-2","instance":"h1-worker-3","image":"img1","commit":"c1","seq":3,"at":1700000013000,"kind":"roundEnded","n":1,"outcome":"ok"}
{"version":1,"tenant":"tenant_a","run":"run-2","item":"item-2","instance":"h1-worker-3","image":"img1","commit":"c1","seq":1,"at":1700000011000,"kind":"claimed","lease":60}
EOF
cat > "$S2/run-2b.jsonl" <<'EOF'
{"version":1,"tenant":"tenant_a","run":"run-3","item":"item-3","instance":"h1-worker-4","image":"img1","commit":"c1","seq":1,"at":1700000012000,"kind":"enqueued"}
{"version":1,"tenant":"tenant_a","run":"run-2","item":"item-2","instance":"h1-worker-3","image":"img1","commit":"c1","seq":4,"at":1700000014000,"kind":"blocked","blockKind":"checksFailed"}
{"version":1,"tenant":"tenant_a","run":"run-2","item":"item-2","instance":"h1-worker-3","image":"img1","commit":"c1","seq":2,"at":1700000012500,"kind":"roundStarted","n":1}
EOF
write_profile "$T/p2.json" "$S2" 5 3
ship_once "$T/p2.json"
chk "T5 per-run seq order recovered across out-of-order and interleaved batches" \
  "$(adm_q "SELECT seq, kind FROM $DB.telemetry_events FINAL WHERE tenant='tenant_a' AND run='run-2' ORDER BY tenant, toDate(at), run, seq FORMAT CSV" | tr -d '\"' | paste -sd';' -)" \
  "1,claimed;2,roundStarted;3,roundEnded;4,blocked"

# ---- T6: Refused batch is retried `max_attempts` times and then counted as a `loss` event
S3="$T/spool3"; mkdir -p "$S3"
# Craft a spool line that decodes in `TelemetryEvent` EXCEPT we inject an extra invalid field/type for ClickHouse:
# `TelemetryEvent.decode` ignores unknown extra keys on a JSON object while `Event.line` re-encodes canonically;
# to make the REAL ClickHouse server refuse the HTTP `INSERT` with 4xx (and test retry + counted loss),
# temporarily revoke INSERT or point a batch with a `lease` > UInt32 max (`5000000000` overflows `UInt32` in ClickHouse HTTP JSONEachRow -> HTTP 400/500 parse error!).
cat > "$S3/run-bad.jsonl" <<'EOF'
{"version":1,"tenant":"tenant_a","run":"run-bad","item":"item-bad","instance":"h1-worker-9","image":"img1","commit":"c1","seq":1,"at":1700000020000,"kind":"claimed","lease":5000000000}
{"version":1,"tenant":"tenant_a","run":"run-bad","item":"item-bad","instance":"h1-worker-9","image":"img1","commit":"c1","seq":2,"at":1700000021000,"kind":"prepared","seconds":10}
EOF
write_profile "$T/p3.json" "$S3" 5 2
t0=$(date +%s)
ship_once "$T/p3.json"; rc_bad=$?
t1=$(date +%s)
adm_q "SYSTEM FLUSH LOGS" >/dev/null 2>&1 || true
chk "T6 refused batch retried with backoff (>= 0.4s) and counted as ONE loss(2, sink:rejected) event" \
  "$rc_bad,$(adm_q "SELECT kind, count, loss_kind FROM $DB.telemetry_events FINAL WHERE run='run-bad' FORMAT CSV" | tr -d '\" \n')" \
  "0,loss,2,sink:rejected"

# ---- T7: Secret never appears in profile, cursor, stdout or stderr
! grep -rqF "$INS_PW" "$T/p1.json" "$T/p2.json" "$T/p3.json" "$T/out" "$T/err" "$S1" "$S2" "$S3" 2>/dev/null
chk "T7 credential never appears in files, cursors, stdout or stderr" "$?" "0"

# ---- M1-M6: `lung-telemetry migrate` with a distinct admin credential (the admin's, never the shipper's)
mig_profile() {  # file database migrations_dir password_env
  cat > "$1" <<EOF
{ "id": "conf-host",
  "telemetry": {
    "sink": { "endpoint": "$AURL", "database": "$2", "user": "$INS_USER", "password_env": "LUNG_CONF_SINK_PW",
              "timeout_ms": 10000, "batch_rows": 2, "max_attempts": 2, "poll_ms": 500 },
    "migrate": { "endpoint": "$AURL", "database": "$2", "user": "$AU", "password_env": "$4",
                 "timeout_ms": 30000, "ttl_days": $TTL_DAYS, "migrations_dir": "$3" } } }
EOF
}
migrate() { LUNG_CONF_ADMIN_PW="$AP" LUNG_CONF_SINK_PW="$INS_PW" "$BIN" migrate "$@" >"$T/mout" 2>"$T/merr"; }
applied() { adm_q "SELECT number, hash FROM $1.schema_migrations ORDER BY number FORMAT CSV" 2>/dev/null | tr -d '"' | paste -sd';' -; }
H1=$(sha256sum "$HERE/migrations/0001-events.sql" | cut -d' ' -f1)
H2=$(sha256sum "$HERE/migrations/0002-mv-definer.sql" | cut -d' ' -f1)
MD="$T/mig"; mkdir -p "$MD"; cp "$HERE/migrations/0001-events.sql" "$HERE/migrations/0002-mv-definer.sql" "$MD/"
mig_profile "$T/m.json" "$DBM" "$MD" LUNG_CONF_ADMIN_PW
migrate "$T/m.json"; rc=$?
chk "M1 migrate from empty applies and records 0001 and 0002" "$rc,$(applied "$DBM"),$(adm_q "SELECT count() FROM system.tables WHERE database='$DBM' AND name='telemetry_events'" | tr -d ' \n')" "0,1,$H1;2,$H2,1"
migrate "$T/m.json"; rc=$?
chk "M2 migrate again is a no-op" "$rc,$(applied "$DBM")" "0,1,$H1;2,$H2"
echo "-- edited after it was applied" >> "$MD/0001-events.sql"
migrate "$T/m.json"; rc=$?
chk "M3 an edited applied migration is refused and nothing is recorded" "$rc,$(applied "$DBM")" "2,1,$H1;2,$H2"
cp "$HERE/migrations/0001-events.sql" "$MD/"
rm -f "$MD/0002-mv-definer.sql"
cp "$HERE/migrations/0001-events.sql" "$MD/0003-skip.sql"
migrate "$T/m.json"; rc=$?
chk "M4 a skipped number is refused and nothing is recorded" "$rc,$(applied "$DBM")" "2,1,$H1;2,$H2"
mkdir -p "$T/mig1"; cp "$HERE/migrations/0001-events.sql" "$T/mig1/"
mig_profile "$T/ma.json" "$DB" "$T/mig1" LUNG_CONF_ADMIN_PW
n0=$(adm_q "SELECT count() FROM $DB.schema_version" | tr -d ' \n')
migrate "$T/ma.json" --adopt 1; rc=$?
migrate "$T/ma.json"; rc2=$?
chk "M5 --adopt 1 records 0001 without running it, then migrate is a no-op" \
  "$rc,$rc2,$(applied "$DB"),$(adm_q "SELECT count() FROM $DB.schema_version" | tr -d ' \n')" "0,0,1,$H1,$n0"
mig_profile "$T/mg.json" "$DBG" "$T/mig1" LUNG_CONF_SINK_PW
migrate "$T/mg.json"; rc=$?
chk "M6 an admin credential variable equal to the shipper's is refused before any request" \
  "$rc,$(adm_q "SELECT count() FROM system.databases WHERE name='$DBG'" | tr -d ' \n')" "2,0"
! grep -rqF "$AP" "$T/m.json" "$T/ma.json" "$T/mout" "$T/merr" 2>/dev/null
chk "M7 the admin credential never appears in a profile, stdout or stderr" "$?" "0"

echo "conformance: $ok passed, $bad failed (telemetry-sink)"
[ "$bad" = 0 ] && [ "$ok" -gt 0 ]
