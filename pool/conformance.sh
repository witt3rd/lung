#!/usr/bin/env bash
# pool/conformance.sh: the PORT LAWS of the fleet work queue and inbox, run against a REAL Postgres + pgmq (no mocks), through the port's own verbs (pool/lung-q).
# Tier 2 on chef (scripts/tier2.sh step pool-conformance), and by hand. NOT Tier 1: it needs docker and a 700 MB image.
#   pool/conformance.sh [--plain] [--live] [--keep-image]          pool/lung-q against Postgres+pgmq (the git queue and its leg are deleted: the pool runs on pgmq)
# It creates its own throwaway database, roles and (when no server is named) its own labelled docker container, and destroys exactly those in its own trap, by name:
#   no LUNGQ_SERVER_HOST  ->  ONE container `lungq-conf-<pid>` (label com.lung.pool-conformance=1, a named volume of its own, a random password in a 0600 file, no published port),
#                              removed at the end with its volume, and the image only if this run pulled it. Needs docker.
#   LUNGQ_SERVER_HOST=... ->  that server (LUNGQ_SERVER_PORT 5432, LUNGQ_ADMIN_USER, password in LUNGQ_ADMIN_PASSWORD: a role that may create databases and roles, e.g. from Doppler):
#                              a database `lungq_<tag>` and roles `*_<tag>` are created in it and dropped at the end. Nothing else on that server is touched.
#   --plain: the server has no pgmq extension; install pool/sql/pgmq.sql (plain SQL) with a non-superuser owner, as on the fleet's pgvector Postgres.
#   --live:  run against a LIVE pool database with the fleet's own host logins (no superuser, no container): LUNGQ_LIVE_HOST, LUNGQ_LIVE_PORT, LUNGQ_LIVE_DB (lungpool), LUNGQ_LIVE_OWNER (lungpool_owner);
#            passwords from the environment (`doppler run -p fleet -c dev_work --`): LUNGPOOL_OWNER_PASSWORD and LUNGPOOL_<HOST>_PASSWORD for the hosts in LUNGQ_LIVE_ROLES (a=h_chef b=h_x c=h_et door=h_prince).
#            The laws run on two THROWAWAY inbox-shaped queues (inbox_<tag>p, inbox_<tag>i, inbox_<tag>z) that the trap purges and drops, with their rows in lung.sent/hold/outcome. Nothing else is touched.
# Laws are tagged by the capability they need; an implementation without it does not run them (printed as SKIP, never as PASS): lease (the visibility timeout), rowlocks (claims of
# different items do not collide), sender (the caller is a database login, not its own word), privileges (roles hold only their functions), restart (a server this run owns),
# wake (OPTIONAL: a send raises a hint on the channel lung_ready that a LISTENing session receives; a store that cannot notify does not run L18 and the poll is the safety net).
# pgmq has all six (restart when this run owns the server). LUNGQ_LUNG_SQL=FILE installs that file instead of pool/sql/lung.sql (to run the laws against a mutant of it).
# Output: PASS or FAIL per law, then `conformance: N passed, M failed, K skipped`. Exit 0 only if nothing failed and something ran. Credentials are never printed.
export LC_ALL=C
set -uo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LABEL=com.lung.pool-conformance=1
KEEP_IMAGE=; PLAIN=; LIVE=
for a in "$@"; do case $a in --keep-image) KEEP_IMAGE=1;; --plain) PLAIN=1;; --live) LIVE=1;; *) echo "usage: conformance.sh [--plain] [--live] [--keep-image]" >&2; exit 2;; esac; done
IMG=${LUNGQ_IMAGE:-$(cat "$HERE/$([ -n "$PLAIN" ] && echo PGIMAGE.plain || echo PGIMAGE)")}
LSQL=${LUNGQ_LUNG_SQL:-$HERE/sql/lung.sql}
TAG=lt$(openssl rand -hex 3); ID=lungq-conf-$$; DB=lungq_$TAG
T=$(mktemp -d "${TMPDIR:-/tmp}/lungq-conf.XXXXXX"); chmod 700 "$T"
had_image=; [ -n "$LIVE" ] || ! docker image inspect "$IMG" >/dev/null 2>&1 || had_image=1
own=; roles=(); dbmade=
say() { echo "## $*"; }
cleanup() {
  trap - EXIT INT TERM HUP
  if [ -n "$own" ]; then
    docker rm -f -v "$ID" >/dev/null 2>&1; docker volume rm "$ID-data" >/dev/null 2>&1
    [ -n "$had_image" ] || [ -n "${KEEP_IMAGE:-}" ] || docker rmi "$IMG" >/dev/null 2>&1
    say "cleanup: container $ID, its volume and $([ -n "$had_image" ] && echo 'no image (it was there before)' || echo 'the pulled image') destroyed; labelled containers left: $(docker ps -a --filter "label=$LABEL" --format '{{.Names}}' | wc -l)"
  elif [ -n "$LIVE" ] && [ -n "${QP:-}" ]; then
    for q in $QP $QI $QZ; do adm -c "select pgmq.purge_queue('$q'); select pgmq.drop_queue('$q'); delete from lung.hold where q='$q'; delete from lung.outcome where q='$q'; delete from lung.sent where q='$q'" >/dev/null 2>&1; done
    say "cleanup: the throwaway queues $QP $QI $QZ and their rows dropped from the live pool"
  elif [ -n "$dbmade" ]; then
    ADB=postgres adm -c "drop database if exists $DB with (force)" >/dev/null 2>&1
    for r in "${roles[@]}"; do ADB=postgres adm -c "drop role if exists $r" >/dev/null 2>&1; done
    say "cleanup: database $DB and ${#roles[@]} roles dropped from $LUNGQ_SERVER_HOST"
  fi
  rm -rf -- "$T"
}
trap cleanup EXIT; trap 'exit 143' INT TERM HUP

if [ -z "$LIVE" ]; then
# ---- the server
if [ -z "${LUNGQ_SERVER_HOST:-}" ]; then
  command -v docker >/dev/null || { echo "conformance: no LUNGQ_SERVER_HOST and no docker" >&2; exit 2; }
  own=1; pw=$(openssl rand -hex 16); umask 077; echo "POSTGRES_PASSWORD=$pw" > "$T/env"
  docker image inspect "$IMG" >/dev/null 2>&1 || docker pull -q "$IMG" >/dev/null 2>&1 || { echo "conformance: pull of $IMG failed" >&2; exit 2; }
  docker volume create --label "$LABEL" "$ID-data" >/dev/null || exit 2
  docker run -d --name "$ID" --label "$LABEL" --env-file "$T/env" --memory 1g --cpus 2 --shm-size 128m -v "$ID-data:/var/lib/postgresql/data" "$IMG" >/dev/null || exit 2
  for _ in $(seq 120); do docker exec "$ID" psql -U postgres -qtAc 'select 1' >/dev/null 2>&1 && break; sleep 0.5; done
  SH=$(docker inspect -f '{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}' "$ID"); SP=5432; AU=postgres; AP=$pw
else SH=$LUNGQ_SERVER_HOST; SP=${LUNGQ_SERVER_PORT:-5432}; AU=${LUNGQ_ADMIN_USER:?LUNGQ_ADMIN_USER}; AP=${LUNGQ_ADMIN_PASSWORD:?LUNGQ_ADMIN_PASSWORD}; fi
: > "$T/pgpass"; chmod 600 "$T/pgpass"; echo "$SH:$SP:*:$AU:$AP" >> "$T/pgpass"
adm() { PGPASSFILE=$T/pgpass psql -X -qtA -h "$SH" -p "$SP" -U "$AU" -d "${ADB:-postgres}" -v ON_ERROR_STOP=1 "$@"; }
for _ in $(seq 60); do adm -c 'select 1' >/dev/null 2>&1 && break; sleep 0.5; done
adm -c 'select 1' >/dev/null || { echo "conformance: the server does not answer" >&2; exit 2; }

# ---- the throwaway database and roles: one login role per host, each in its group; passwords random, in the 0600 pgpass, never printed
dbmade=1; GH=lg_host_$TAG; GD=lg_door_$TAG; GA=lg_admin_$TAG; GV=lg_view_$TAG
adm -c "create database $DB" >/dev/null || exit 2
ADB=$DB; export ADB
if [ -z "$PLAIN" ]; then adm -c 'create extension pgmq' >/dev/null || exit 2
  adm -f "$LSQL" >/dev/null || exit 2
else   # pgmq as PLAIN SQL (pool/sql/pgmq.sql, no extension: the server image is not touched): installed, with lung's layer, by a database owner that is NOT a superuser
  OWN=lg_own_$TAG; roles+=("$OWN"); op=$(openssl rand -hex 12); echo "*:*:*:$OWN:$op" >> "$T/pgpass"
  ADB=postgres adm -c "drop database $DB with (force)" >/dev/null; ADB=postgres adm -c "create role $OWN login password '$op'" >/dev/null || exit 2; ADB=postgres adm -c "create database $DB owner $OWN" >/dev/null || exit 2
  adm -c "select count(*) from pg_available_extensions where name='pgmq'" | grep -qx 0 || { echo "conformance: --plain needs a server WITHOUT the pgmq extension" >&2; exit 2; }
  OU=$AU; AU=$OWN; adm -f "$HERE/sql/pgmq.sql" >/dev/null || exit 2; adm -f "$LSQL" >/dev/null || exit 2; AU=$OU
fi
adm -v host_grp=$GH -v door_grp=$GD -v admin_grp=$GA -v view_grp=$GV -f "$HERE/sql/grants.sql" >/dev/null || exit 2
roles=("$GH" "$GD" "$GA" "$GV")
mkrole() { local r=h_$TAG$1 p; p=$(openssl rand -hex 12); roles+=("$r"); echo "*:*:*:$r:$p" >> "$T/pgpass"; printf "create role %s login password '%s' in role %s;" "$r" "$p" "$2" | adm -f - >/dev/null || exit 2; }
for h in a b c; do mkrole $h "$GH"; done; mkrole door "$GD"; mkrole adm "$GA"
fi
if [ -n "$LIVE" ]; then
  SH=${LUNGQ_LIVE_HOST:?LUNGQ_LIVE_HOST}; SP=${LUNGQ_LIVE_PORT:-5432}; DB=${LUNGQ_LIVE_DB:-lungpool}; OWN=${LUNGQ_LIVE_OWNER:-lungpool_owner}; ADB=$DB; export ADB
  LROLES=${LUNGQ_LIVE_ROLES:-"a=h_chef b=h_x c=h_et door=h_prince"}; : > "$T/pgpass"; chmod 600 "$T/pgpass"
  pwv() { local v=LUNGPOOL_$(tr a-z A-Z <<<"${1#h_}")_PASSWORD; echo "${!v:?$v is not in the environment}"; }
  echo "$SH:$SP:*:$OWN:${LUNGPOOL_OWNER_PASSWORD:?LUNGPOOL_OWNER_PASSWORD is not in the environment}" >> "$T/pgpass"
  for kv in $LROLES; do echo "$SH:$SP:*:${kv#*=}:$(pwv "${kv#*=}")" >> "$T/pgpass"; done
  AU=$OWN
  adm() { PGPASSFILE=$T/pgpass psql -X -qtA -h "$SH" -p "$SP" -U "$OWN" -d "$DB" -v ON_ERROR_STOP=1 "$@"; }
  adm -c 'select 1' >/dev/null || { echo "conformance: the live pool does not answer" >&2; exit 2; }
fi
QP=pool; QI=inbox_t; QZ=inbox_zz
if [ -n "$LIVE" ]; then QP=inbox_${TAG}p; QI=inbox_${TAG}i; QZ=inbox_${TAG}z; fi
# the port: LUNG_Q is the implementation under test; `as NAME verb args` = that host, `adm_q` = the admin role
LUNG_Q=${LUNG_Q:-$HERE/lung-q}
rolename() { if [ -n "$LIVE" ]; then if [ "$1" = adm ]; then echo "$OWN"; else for kv in $LROLES; do [ "${kv%%=*}" = "$1" ] && echo "${kv#*=}"; done; fi; else echo "h_$TAG$1"; fi; }
as() { local n=$1; shift; LUNG_HOME=$T LUNG_POOL_HOST=$SH LUNG_POOL_PORT=$SP LUNG_POOL_DB=$DB LUNG_POOL_USER=$(rolename "$n") PGPASSFILE=$T/pgpass "$LUNG_Q" "$@"; }
[ -z "$LIVE" ] || { as adm open "$QP" && as adm open "$QI" && as adm open "$QZ"; } || { echo "conformance: the throwaway queues could not be opened" >&2; exit 2; }
[ -n "$LIVE" ] || { as adm open "$QP"; as adm open "$QI"; }
rc() { "$@" >/dev/null 2>&1; echo $?; }
raw() { local n=$1; shift; PGPASSFILE=$T/pgpass psql -X -qtA -h "$SH" -p "$SP" -U "$(rolename "$n")" -d "$DB" "$@" 2>&1; }
RA=$(rolename a); RD=$(rolename door); HA=${RA#h_}; HB=$(rolename b); HB=${HB#h_}; HD=${RD#h_}; HM=$(rolename adm); HM=${HM#h_}
ok=0; bad=0; skip=0
chk() { if [ "$2" = "$3" ]; then echo "PASS $1"; ok=$((ok+1)); else echo "FAIL $1: got '$2' want '$3'"; bad=$((bad+1)); fi; }
CAPS="lease rowlocks sender privileges"; [ -z "$own" ] || CAPS="$CAPS restart"; [ -n "$LIVE" ] || CAPS="$CAPS doorrole"
need() { case " $CAPS " in *" $1 "*) return 0;; esac; echo "SKIP $2 (needs $1)"; skip=$((skip+1)); return 1; }
jq_() { jq -r "$@"; }
say "implementation under test: $LUNG_Q$(echo "; server $(adm -c 'show server_version'), pgmq $([ -n "$PLAIN" ] && echo "as plain SQL, no extension (owner not a superuser: $(adm -c "select rolsuper from pg_roles where rolname='$OWN'"))" || adm -c "select extversion from pg_extension where extname='pgmq'"); database $DB")"

# L24: two sessions with the same fixed-host login compete for different
# assignments. Run before other laws so a head claim has a known candidate.
if [ -z "$LIVE" ]; then
  mkrole lan "$GH"
  lan=$(rolename lan); lan=${lan#h_}
  fixed() { adm -c "update lung.capacity_pools set $1 where pool_id='$lan'" >/dev/null || exit 2; }
  adm -c "insert into lung.capacity_pools(pool_id,kind,max_slots,last_heartbeat_at) values ('$lan','fixed',1,now())" >/dev/null || exit 2
  for id in slot1 slot2; do as door send pool "$id" '{"retries":1}' >/dev/null || exit 2; done
  fixed 'draining=true'
  chk 'L24 draining host cannot take the head' "$(rc as lan claim pool - 60)" 10
  fixed 'draining=false,enabled=false'
  chk 'L24 disabled host cannot take an item by name' "$(rc as lan claim pool slot1 60)" 10
  fixed 'enabled=true,last_heartbeat_at=null'
  chk 'L24 missing heartbeat cannot authorize a claim' "$(rc as lan claim pool slot2 60)" 10
  fixed 'last_heartbeat_at=now()'
  for id in slot1 slot2; do
    (as lan claim pool "$id" 60 >"$T/$id.claim"; echo $? >"$T/$id.rc") &
  done; wait
  chk 'L24 last fixed slot: one winner, one capacity refusal' "$(sort -n "$T"/slot*.rc | paste -sd,)" '0,10'
  first=$(jq -ser 'select(length==1) | .[0].msg_id' "$T"/slot*.claim) || exit 2
  chk 'L24 head refused when full' "$(rc as lan claim pool - 60)" 10
  chk 'L24 refusal consumes no delivery and leaves the losing item visible' \
    "$(as lan snapshot pool | jq -sr 'map(select(.visible and .gen==0)) | length')" 1
  as door send inbox_t mail '{}' >/dev/null || exit 2
  mail=$(as lan claim inbox_t - 60 | jq -er .msg_id) || exit 2
  chk 'L24 a full host can still receive and ack inbox mail' "$(rc as lan finish inbox_t "$mail" 1 '{}')" 0
  as lan finish pool "$first" 1 '{}' || exit 2
  last=$(as lan claim pool - 60 | jq -er 'select(.gen==1) | .msg_id') || exit 2
  chk 'L24 finish releases the slot to the other message' "$([ "$last" != "$first" ] && echo yes)" yes
  # Expiry alone cannot fund a different job, but redelivery of this same
  # message is still fenced by generation. More slots permit independent work.
  as adm release pool "$last" || exit 2
  as door send pool slot3 '{}' >/dev/null || exit 2
  chk 'L24 unsettled slot is not reusable for unrelated work' "$(rc as lan claim pool slot3 60)" 10
  chk 'L24 redelivery replaces its previous generation' "$(as lan claim pool - 60 | jq -r '.msg_id,.gen' | paste -sd,)" "$last,2"
  fixed 'max_slots=2'
  other=$(as lan claim pool slot3 60 | jq -er .msg_id) || exit 2
  chk 'L24 second slot admits distinct work; stale finish cannot release the first' "$(rc as lan finish pool "$last" 1 '{}'),$(rc as lan finish pool "$other" 1 '{}')" '10,0'
  as lan finish pool "$last" 2 '{}' || exit 2
fi
# ---- L1-L2 send
m1=$(as door send $QP i1 '{"retries":1}')
chk "L1 send: the first send of an id returns a msg id" "$(grep -Ec '^[0-9]+$' <<<"$m1")" 1
chk "L1 send: the same id again is refused (exit 10), also from another host" "$(rc as door send $QP i1 '{}'),$(rc as a send $QP i1 '{}')" "10,10"
if need sender "L2 the sender is the login role, not a field the sender wrote"; then
  chk "L2 the sender is the login role, not a field the sender wrote: a body claiming another origin keeps the real one" "$(as door send $QP i2 '{"from":"mallory","retries":1}' >/dev/null; adm -c "select sender from lung.sent where id='i2'"),$(adm -c "select headers->>'from' from pgmq.q_$QP where message->>'id'='i2'")" "$RD,$HD"
else as door send $QP i2 '{"retries":1}' >/dev/null; fi
# ---- L3-L4 claim
c=$(as a claim $QP i1 60); chk "L3 claim by id: a winner, delivery number 1, the body carries the id, the msg id is the one send returned" "$(jq_ '.gen,.body.id,(.msg_id|tostring)' <<<"$c" | paste -sd,)" "1,i1,$m1"
chk "L3 a live claim blocks every other host (exit 10)" "$(rc as b claim $QP i1 60),$(rc as c claim $QP i1 60)" "10,10"
chk "L3 the snapshot names the holder and says not claimable" "$(as b snapshot $QP | jq -r 'select(.body.id=="i1") | .host+"/"+(.visible|tostring)')" "$HA/false"
as door send $QP i3 '{}' >/dev/null; as door send $QP i4 '{}' >/dev/null
chk "L4 claim by id gives THAT item, not the head (i2 and i3 are older than i4)" "$(as b claim $QP i4 60 | jq -r .body.id)" i4
chk "L4 the older items are untouched: the head claim gives the oldest visible (i2)" "$(as b claim $QP - 60 | jq -r .body.id)" i2
# ---- L7-L8 fenced finish (every implementation): only the holder, with its delivery number, finishes; a retry is accepted again; one outcome; the id is never sendable again
as door send $QP fz '{}' >/dev/null; fz=$(as a claim $QP fz 60); mf=$(jq -r .msg_id <<<"$fz")
chk "L7 another host cannot finish a message it does not hold; the holder cannot finish with a wrong delivery number" "$(rc as c finish $QP "$mf" 1 '{"outcome":"done"}'),$(rc as a finish $QP "$mf" 7 '{"outcome":"done"}')" "10,10"
chk "L7 the holder finishes; a retry after a lost reply is accepted again" "$(rc as a finish $QP "$mf" 1 '{"outcome":"done","sha":"abc"}'),$(rc as a finish $QP "$mf" 1 '{"outcome":"done","sha":"abc"}')" "0,0"
chk "L7 the body keeps the typed outcome a worker reports (outcome, kind): the pool stores TYPED data, never a report line" "$(as door send $QP ko '{}' >/dev/null; mk=$(as a claim $QP ko 60 | jq -r .msg_id); as a finish $QP "$mk" 1 '{"outcome":"blocked","kind":"missingInput"}' >/dev/null; as a outcomes $QP | jq -r 'select(.body.kind=="missingInput" and .body.outcome=="blocked") | .body.outcome+"/"+.body.kind')" "blocked/missingInput"
chk "L8 one outcome row, naming the item and the holder; the item is gone from the snapshot; its id can never be sent again; nothing can renew it" "$(as c outcomes $QP | jq -r 'select(.body.sha=="abc") | .id+"/"+.host+(.gen|tostring)'),$(as c snapshot $QP | jq -r 'select(.body.id=="fz")' | wc -l),$(rc as door send $QP fz '{}'),$(rc as a renew $QP "$mf" 1 60)" "fz/${HA}1,0,10,10"
# ---- L9 delay
as door send $QP dl '{}' 2 >/dev/null
chk "L9 delay hides an item until due" "$(rc as a claim $QP dl 30),$(sleep 2.3; rc as a claim $QP dl 30)" "10,0"
# ---- L5-L6, L10-L11: the lease (pgmq's visibility timeout)
if need lease "L5-L6 and L10-L11: expiry, takeover, the zombie fence, exhaustion, a killed holder"; then
  as door send $QP lz '{"retries":3}' >/dev/null; as a claim $QP lz 2 >/dev/null; sleep 2.5
  t=$(as b claim $QP lz 60); chk "L5 after the lease ends another host takes it, with delivery number 2 (no reaper, no administrator ran)" "$(jq -r .gen <<<"$t")" 2
  chk "L5 the snapshot now names the new holder" "$(as c snapshot $QP | jq -r 'select(.body.id=="lz") | .host')" "$HB"
  mz=$(jq -r .msg_id <<<"$t")
  chk "L6 the zombie (delivery 1) cannot renew or finish" "$(rc as a renew $QP "$mz" 1 60),$(rc as a finish $QP "$mz" 1 '{"outcome":"done"}')" "10,10"
  chk "L6 the live holder renews; a wrong number is refused; another host with the right number is refused" "$(rc as b renew $QP "$mz" 2 60),$(rc as b renew $QP "$mz" 9 60),$(rc as c renew $QP "$mz" 2 60)" "0,10,10"
  chk "L6 the live holder finishes at delivery 2; the zombie still cannot" "$(rc as b finish $QP "$mz" 2 '{"outcome":"done"}'),$(rc as a finish $QP "$mz" 1 '{"outcome":"done"}')" "0,10"
  as door send $QP rn '{}' >/dev/null; r1=$(as a claim $QP rn 2 | jq -r .msg_id); sleep 1.5
  chk "L5 a renewal that arrives before expiry keeps the item, and one after expiry but before anyone took it still succeeds" "$(rc as a renew $QP "$r1" 1 2),$(sleep 2.5; rc as a renew $QP "$r1" 1 30)" "0,0"
  as door send $QP ex '{"retries":1}' >/dev/null; as a claim $QP ex 1 >/dev/null; sleep 1.3; as b claim $QP ex 1 >/dev/null; sleep 1.3
  chk "L10 an item delivered retries+1 times is exhausted: the snapshot says so, nobody can claim it, and nothing was written" "$(as c snapshot $QP | jq -r 'select(.body.id=="ex") | .gen,.exhausted' | paste -sd,),$(rc as c claim $QP ex 30),$(as c outcomes $QP | jq -r 'select(.body.outcome=="exhausted")' | wc -l)" "2,true,10,0"
  # a killed holder: the process that claimed is SIGKILLed; the next host gets the item about when the lease ends
  as door send $QP kl '{"retries":3}' >/dev/null
  ( as a claim $QP kl 4 >/dev/null; exec sleep 600 ) & kp=$!; sleep 1; tk=$(date +%s.%N); kill -KILL "$kp" 2>/dev/null; wait "$kp" 2>/dev/null
  got=; while [ -z "$got" ] && [ "$(awk -v a="$tk" -v b="$(date +%s.%N)" 'BEGIN{print (b-a<10)}')" = 1 ]; do got=$(as b claim $QP kl 30 2>/dev/null | jq -r .gen); [ -n "$got" ] || sleep 0.2; done
  el=$(awk -v a="$tk" -v b="$(date +%s.%N)" 'BEGIN{printf "%.1f", b-a}')
  chk "L11 a holder killed with SIGKILL (lease 4 s): another host has the item at delivery 2, ${el} s after the kill (within the lease)" "$got,$(awk -v e="$el" 'BEGIN{print (e>=1.5 && e<=5.5)}')" "2,1"
  # ---- L19 reap: an item that lost its lease on every delivery is finished by the queue as a typed block (kind runFailed), by the next claim, once, never while held, never a finished one
  # mkx ID LEASE: delivered retries+1 times (the first lease is forced back by the admin), the last lease LEASE seconds; every claim below reaps what has lapsed, so a batch is built inside one lease
  mkx() { local m; as door send $QP "$1" '{"retries":1}' >/dev/null; m=$(as a claim $QP "$1" 600 | jq -r .msg_id); as adm release $QP "$m" >/dev/null; as b claim $QP "$1" "$2" >/dev/null; }
  as door send $QP nf '{"retries":1}' >/dev/null; mn=$(as a claim $QP nf 60 | jq -r .msg_id); as a finish $QP "$mn" 1 '{"outcome":"done","sha":"nf1"}' >/dev/null
  mkx rp 4; mkx hd 600; as door send $QP rtrig '{}' >/dev/null; sleep 4.5
  chk "L19 before any claim the exhausted item is still in the snapshot with no outcome (nothing runs on a timer)" "$(as c snapshot $QP | jq -r 'select(.body.id=="rp") | .exhausted'),$(as c outcomes $QP | jq -r 'select(.id=="rp") | .id' | wc -l | tr -d ' ')" "true,0"
  rt=$(rc as c claim $QP rtrig 30)
  chk "L19 after the next claim of the queue the item is ABSENT from the snapshot, and the claim itself (a pending, not exhausted item) still wins" "$rt,$(as c snapshot $QP | jq -r 'select(.body.id=="rp") | .msg_id' | wc -l | tr -d ' ')" 0,0
  chk "L19 and PRESENT in outcomes as ONE blocked runFailed, host the last holder, delivery 2, rounds 0, calls 0" "$(as c outcomes $QP | jq -r 'select(.id=="rp") | .body.outcome+"/"+.body.kind+"/"+.host+"/"+(.gen|tostring)+"/"+(.body.rounds|tostring)+"/"+(.body.calls|tostring)'),$(as c outcomes $QP | jq -r 'select(.id=="rp") | .id' | wc -l | tr -d ' ')" "blocked/runFailed/$HB/2/0/0,1"
  chk "L19 the reaped row carries its typed cause (RunFailedCause leaseLapsed): the delivery count and the last holder, no words" "$(as c outcomes $QP | jq -r 'select(.id=="rp") | .body.cause | .cause+"/"+(.deliveries|tostring)+"/"+.holder+"/"+(.retryOf|tostring)')" "leaseLapsed/2/$HB/null"
  chk "L19 the L10 item (exhausted earlier, reaped by a claim) is a blocked runFailed too, and nobody can claim it" "$(as c outcomes $QP | jq -r 'select(.id=="ex") | .body.kind'),$(rc as c claim $QP ex 30)" "runFailed,10"
  chk "L19 an item that is HELD (live lease, delivered more than its retries) is never reaped" "$(as c snapshot $QP | jq -r 'select(.body.id=="hd") | .host+"/"+(.visible|tostring)+"/"+(.exhausted|tostring)'),$(as c outcomes $QP | jq -r 'select(.id=="hd") | .id' | wc -l | tr -d ' ')" "$HB/false/false,0"
  chk "L19 an item that finished normally is untouched: its outcome is still done, one row" "$(as c outcomes $QP | jq -r 'select(.id=="nf") | .body.outcome+"/"+.body.sha'),$(as c outcomes $QP | jq -r 'select(.id=="nf") | .id' | wc -l | tr -d ' ')" "done/nf1,1"
  mkx rq 3; mkx rr 3; sleep 3.5
  raw a -c "select lung.reap('$QP')" > "$T/ra" & raw b -c "select lung.reap('$QP')" > "$T/rb" & wait
  chk "L19 two hosts reaping at once both succeed and write ONE outcome per item: the counts add up to 2, each item has one row, and the table has one runFailed per reaped item (ex, rp, rq, rr)" "$(cat "$T/ra" "$T/rb" | grep -Ecx '[0-9]+'),$(cat "$T/ra" "$T/rb" | grep -Ex '[0-9]+' | awk '{s+=$1} END{print s+0}'),$(as c outcomes $QP | jq -r 'select(.id=="rq" or .id=="rr") | .id' | wc -l | tr -d ' '),$(adm -c "select count(*) from lung.outcome where q='$QP' and body->>'kind'='runFailed'")" "2,2,2,4"
  chk "L19 reaping again writes nothing (idempotent), and the held item is still held and unreaped" "$(raw a -c "select lung.reap('$QP')"),$(as c outcomes $QP | jq -r 'select(.id=="hd") | .id' | wc -l | tr -d ' ')" "0,0"
fi
# ---- L12 races: one item, many hosts, one winner ; different items, no needless loser
n=16; wins=0; rounds=3
for round in $(seq $rounds); do
  as door send $QP hot$round '{}' >/dev/null; rm -f "$T"/race.*
  for i in $(seq $n); do ( as $(echo a b c | cut -d' ' -f$((i%3+1))) claim $QP hot$round 30 >/dev/null 2>&1; echo $? > "$T/race.$i" ) & done; wait
  [ "$(grep -lx 0 "$T"/race.* | wc -l)" = 1 ] && wins=$((wins+1))
done
chk "L12 $n hosts claim one item at once: exactly one winner, every round ($rounds rounds)" "$wins" "$rounds"
if need rowlocks "L12 sixteen hosts claim sixteen different items at once: sixteen winners"; then
  for i in $(seq 16); do as door send $QP d$i '{}' >/dev/null; done; rm -f "$T"/race.*
  for i in $(seq 16); do ( as $(echo a b c | cut -d' ' -f$((i%3+1))) claim $QP d$i 30 >/dev/null 2>&1; echo $? > "$T/race.$i" ) & done; wait
  chk "L12 sixteen hosts claim sixteen different items at once: sixteen winners (no needless loser)" "$(grep -lx 0 "$T"/race.* | wc -l)" 16
fi
# ---- L13 inbox: send order, one lease each
for m in a b c; do as door send $QI "m$m" "{\"say\":\"$m\"}" >/dev/null; done
chk "L13 an inbox is a queue read in send order, one claim each" "$(for _ in 1 2 3; do as a claim $QI - 60 | jq -r .body.say; done | paste -sd,),$(rc as b claim $QI - 60)" "a,b,c,10"
# ---- L14 withdraw a pending item (every implementation)
as door send $QP cp '{}' >/dev/null
chk "L14 a pending item is withdrawn: it is never claimable again, its outcome says cancelled, and a second withdrawal is refused" "$(rc as adm cancel $QP cp),$(rc as a claim $QP cp 30),$(as a outcomes $QP | jq -r 'select(.body.outcome=="cancelled") | .body.outcome'),$(rc as adm cancel $QP cp)" "0,10,cancelled,10"
if need privileges "L14-L15 only the admin withdraws a held item or manages queues; a host holds the six functions and nothing else"; then
  as door send $QP cx '{}' >/dev/null; hold=$(as a claim $QP cx 60); mh=$(jq -r .msg_id <<<"$hold")
  chk "L14 a host cannot cancel, release, open or close (refused, exit 2)" "$(rc as a cancel $QP cx),$(rc as a release $QP 1),$(rc as a open $QZ),$(rc as a close $QI)" "2,2,2,2"
  chk "L14 the admin withdraws an item that is held; the holder's finish is then refused; the outcome says cancelled" "$(rc as adm cancel $QP cx),$(rc as a finish $QP "$mh" 1 '{"outcome":"done"}'),$(as a outcomes $QP | jq -r 'select(.body.id=="cx" or .msg_id=='"$mh"') | .body.outcome')" "0,10,cancelled"
  chk "L14 the admin forces a lease back (one administrative verb); the next claim has delivery number 2" "$(as door send $QP fr '{}' >/dev/null; m=$(as a claim $QP fr 600 | jq -r .msg_id); as adm release $QP "$m" >/dev/null; as b claim $QP fr 30 | jq -r .gen)" 2
  chk "L14 open an inbox; it takes sends; close refuses while it holds a message and succeeds when empty" "$(rc as adm open $QZ),$(rc as door send $QZ z1 '{}'),$(rc as adm close $QZ),$(as adm claim $QZ - 5 >/dev/null; m=$(as adm snapshot $QZ | jq -r .msg_id); as adm finish $QZ "$m" 1 '{"outcome":"done"}' >/dev/null; rc as adm close $QZ)" "0,0,10,0"
  chk "L14 an unknown queue is an error, and a queue name outside the allowed shapes cannot be opened" "$(rc as a claim nosuch - 5),$(rc as adm open 'bad;drop')" "2,2"
  chk "L15 a host role cannot read lung's tables, pgmq's tables or call pgmq directly" "$(raw a -c 'select 1 from lung.sent' | grep -c 'permission denied'),$(raw a -c "select 1 from pgmq.q_$QP" | grep -c 'permission denied'),$(raw a -c "select pgmq.read('$QP',1,1)" | grep -c 'permission denied'),$(raw a -c "select pgmq.delete('$QP',1)" | grep -c 'permission denied')" "1,1,1,1"
  if need doorrole "L15 the producer role can send and nothing else"; then chk "L15 the producer role can send and nothing else" "$(rc as door send $QP pd1 '{}'),$(rc as door claim $QP pd1 5),$(rc as door snapshot $QP)" "0,2,2"; fi
  chk "L15 the host role cannot call the admin functions or the helper that names the caller" "$(raw a -c "select lung.cancel('$QP','x')" | grep -c 'permission denied'),$(raw a -c 'select lung.host()' | grep -c 'permission denied')" "1,1"
fi
# ---- L16 the store goes away: fail-stop and loud (every implementation)
r=$(LUNG_HOME=$T LUNG_POOL_HOST=$SH LUNG_POOL_PORT=1 LUNG_POOL_DB=$DB LUNG_POOL_USER=$RA PGPASSFILE=$T/pgpass PGCONNECT_TIMEOUT=2 "$LUNG_Q" claim $QP x 5 2>&1 >/dev/null; echo "rc=$?")
chk "L16 an unreachable store: exit 3 and one line saying so (nothing started, no local spool)" "$(grep -c 'queue unreachable' <<<"$r"),$(sed -n 's/^rc=//p' <<<"$r")" "1,3"
if need restart "L17 durability across a server restart"; then
  as door send $QP dur1 '{}' >/dev/null; as door send $QP dur2 '{}' >/dev/null; as a claim $QP dur2 600 >/dev/null
  docker restart -t 5 "$ID" >/dev/null || exit 2
  # Docker can reassign the bridge address on restart. Rebind to the same
  # disposable container before opening another connection, never the old IP.
  SH=$(docker inspect -f '{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}' "$ID") || exit 2
  [ -n "$SH" ] || exit 2
  echo "$SH:$SP:*:$AU:$AP" >> "$T/pgpass"
  for _ in $(seq 120); do adm -c 'select 1' >/dev/null 2>&1 && break; sleep 0.5; done
  chk "L17 after a restart the pending item is claimable, the held one is still held (its lease survived), and the outcomes are intact" "$(rc as b claim $QP dur1 30),$(rc as b claim $QP dur2 30),$(as b outcomes $QP | wc -l | tr -d ' ')" "0,10,$(adm -c "select count(*) from lung.outcome where q='$QP'")"
fi
# ---- L21 lung.meta schema_version: every role can call lung.schema_version(), host/door cannot read lung.meta directly, and re-running lung.sql is idempotent and monotonic upward
sv_a=$(raw a -c 'select lung.schema_version()')
sv_adm=$(adm -c 'select lung.schema_version()')
chk "L21 lung.schema_version() returns a positive integer to host and admin roles" "$(grep -Ec '^[1-9][0-9]*$' <<<"$sv_a"),$sv_a" "1,$sv_adm"
if need privileges "L21 lung.schema_version() grants and lung.meta direct-select isolation"; then
  if need doorrole "L21 door role can call lung.schema_version()"; then
    sv_door=$(raw door -c 'select lung.schema_version()')
    chk "L21 door role can call lung.schema_version()" "$sv_door" "$sv_adm"
  fi
  chk "L21 host role cannot select directly from lung.meta" "$(raw a -c 'select schema_version from lung.meta' | grep -c 'permission denied')" 1
fi
if [ -z "$LIVE" ]; then
  adm -c "update lung.meta set schema_version = greatest(schema_version, 99) where id = 1" >/dev/null
  adm -f "$LSQL" >/dev/null
  sv_after=$(adm -c 'select lung.schema_version()')
  chk "L21 re-applying lung.sql is idempotent and never lowers schema_version" "$sv_after,$(adm -c 'select count(*) from lung.meta')" "99,1"
  adm -c "update lung.meta set schema_version = $sv_adm where id = 1" >/dev/null
fi
# ---- L22 report-only transport (disposable DB only). A wake is a hint, not the
# report: two finishes for one caller coalesce, but both receipts must survive.
if [ -z "$LIVE" ]; then
  for dest in alpha beta; do as adm open "inbox_$dest" || exit 2; done
  for assignment in alpha:1 beta:1 alpha:2; do
    dest=${assignment%:*}
    item=$(jq -cn --arg to "$dest" '{reply_to:$to,revision:"fixture-v1",task_kind:"research"}')
    # Lose both acknowledgments: only the original item and receipt count.
    as door send pool "$assignment" "$item" >/dev/null || exit 2
    chk "L22 $assignment submission replay" "$(rc as door send pool "$assignment" "$item")" 10
    lease=$(as a claim pool "$assignment" 60) || exit 2
    msg=$(jq -er .msg_id <<<"$lease"); gen=$(jq -er .gen <<<"$lease")
    report=$(jq -c '{outcome:"finding",revision:.body.revision,locator:.body.id}' <<<"$lease")
    as a finish pool "$msg" "$gen" "$report" >/dev/null || exit 2
    chk "L22 $assignment finish replay" "$(rc as a finish pool "$msg" "$gen" "$report")" 0
  done
  for dest in alpha beta; do
    wake=$(as b claim "inbox_$dest" - 60) || exit 2
    chk "L22 $dest wake binds the first finished item, not the report" \
      "$(jq -r '.body | [.kind,.to,.item_id,.outcome_kind,has("locator")]|join(",")' <<<"$wake")" \
      "outcome_wake,$dest,$dest:1,finding,false"
    chk "L22 $dest exactly one pending wake" "$(rc as b claim "inbox_$dest" - 60)" 10
  done
  receipts=$(as c outcomes pool | jq -sr --arg host "$HA" '
    [.[] | select(.body.outcome=="finding" and .body.revision=="fixture-v1" and
      .body.locator==.id and .host==$host and .gen==1)] | map(.id) | sort | join(",")')
  chk 'L22 independent reader recovers every finding exactly once despite coalescing' "$receipts" 'alpha:1,alpha:2,beta:1'
fi
# L23: carry a compiled reviewer's signed-journal result through a real queue and
# a dedicated reply inbox. Only in our own disposable container. No live models.
# The harness stands in for a trusted supervisor, NOT a production grant.
if [ -n "$own" ] && [ -x "$HERE/../.lake/build/bin/lung-agent" ]; then
  review_lease() (
    set -eo pipefail
    cd "$HERE/.."
    source scripts/mock-serve.sh
    local lease=$1 question='fixture@v1:R7: preview only. Can we publish?'
    local T="$T/$2"
    mkdir -p "$T/work"
    MOCK_BODIES="$T/requests" mock_serve '{"replies":[{"tool_calls":[{"name":"report_findings","arguments":{"findings":[{"declaration":"fixture@v1:R7","severity":"note","why":"Preview cannot authorize publication."}]}}]}]}'
    trap 'kill "$srv" 2>/dev/null || :; wait "$srv" || :' EXIT
    reviewer() { env -i PATH="$PATH" HOME="$T/work" LUNG_HOME="$T/reviewer" LUNG_WORKDIR="$T/work" \
      LUNG_JOURNAL="$T/child.j" LUNG_NO_PYTHON=1 LUNG_JAIL_WORK_RO=1 LUNG_CALLS_PER_HOUR=1000 \
      LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY=x LUNG_MODEL=mock \
      timeout 30 .lake/build/bin/lung-agent "$@"; }
    reviewer --no-orient --no-skills --reviewer "$(jq -er .body.intent <<<"$lease")" >"$T/agent.log" 2>&1
    jq -e --arg q "$question" 'any(.messages[]; .content==$q) and
      [.tools[].function.name]==["recall","report_findings"]' "$T/requests/1.json" >/dev/null
    [[ ! -e $T/requests/2.json ]] || exit 1
    reviewer review "$T/child.j" | jq -ce --argjson lease "$lease" '
      select(.verdict=="notes" and .findings[0].declaration=="fixture@v1:R7") |
      {outcome:"finding",review:.,revision:$lease.body.revision}'
  )
  finding_roundtrip() (
    set -eo pipefail
    as adm open inbox_reader
    local task lease msg gen receipt wake
    task='{"reply_to":"reader","revision":"fixture-v1","intent":"fixture@v1:R7: preview only. Can we publish?"}'
    as door send pool review1 "$task" >/dev/null
    lease=$(as a claim pool review1 60)
    msg=$(jq -er .msg_id <<<"$lease"); gen=$(jq -er .gen <<<"$lease")
    receipt=$(review_lease "$lease" first)
    as a finish pool "$msg" "$gen" "$receipt" >/dev/null
    as a finish pool "$msg" "$gen" "$receipt" >/dev/null
    wake=$(as b claim inbox_reader - 60)
    jq -e '.body.to=="reader" and .body.item_id=="review1" and .body.outcome_kind=="finding"' <<<"$wake" >/dev/null
    as b outcomes pool | jq -se --argjson wake "$wake" --argjson msg "$msg" --argjson r "$receipt" '
      [ .[] | select(.id==$wake.body.item_id and .msg_id==$msg and .gen==$wake.body.gen) | .body ] == [$r]' >/dev/null
    as b finish inbox_reader "$(jq -er .msg_id <<<"$wake")" "$(jq -er .gen <<<"$wake")" '{"outcome":"acked"}' >/dev/null
  )
  finding_roundtrip
  chk 'L23 reviewer finding survives a lost finish acknowledgment and reaches the reply inbox without a commit' "$?" 0
else
  echo 'SKIP L23 reviewer round trip (needs disposable container and built lung-agent)'; skip=$((skip+1))
fi
# ---- L20 goals_overview: goal/initiative/unassigned rollup from queued/active/finished messages (disposable DB only)
if [ -z "$LIVE" ]; then
  # Keep plan and scope tables under the queue function owner even in plain mode.
  AU=${OWN:-$AU} adm -f "$HERE/sql/plan.sql" >/dev/null || { echo "FAIL L20 plan.sql apply"; bad=$((bad+1)); }
  # The goals_overview query references key_results even with zero metric rows.
  jq -er '.operations[].sql.up' "$HERE/migrations/0008_key_results.json" | adm -f - >/dev/null || exit 2
  adm >/dev/null <<'SQL'
    insert into lung.goals (goal_id, project_id, slug, title, priority) values
      ('00000000-0000-7000-8000-000000009001', '00000000-0000-7000-8000-000000009000', 'g-rel', 'Reliability', 1),
      ('00000000-0000-7000-8000-000000009002', '00000000-0000-7000-8000-000000009000', 'unassigned', 'Unassigned', 99);
    insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title) values
      ('00000000-0000-7000-8000-000000009011', '00000000-0000-7000-8000-000000009000', '00000000-0000-7000-8000-000000009001', 'i-dur', 'Durable Queue');
SQL
  # Queue-local totals must not include pending work left by the earlier laws.
  QG=inbox_goals
  as adm open "$QG" || exit 2
  as door send "$QG" go1 '{"goal":"g-rel"}' >/dev/null
  as door send "$QG" go2 '{"initiative":"i-dur"}' >/dev/null
  as door send "$QG" go3 '{}' >/dev/null
  as a claim "$QG" go2 60 >/dev/null
  mg1=$(as a claim "$QG" go1 60 | jq -r .msg_id)
  as a finish "$QG" "$mg1" 1 '{"outcome":"landed","spentPico":"42000"}' >/dev/null
  as door send "$QG" go4 '{"goal":"g-rel"}' >/dev/null
  ov=$(adm -c "select lung.goals_overview('$QG')::text")
  got_ov=$(python3 -c 'import json,sys
d = {g["slug"]: g["allocation"] for g in json.loads(sys.argv[1])["goals"]}
gr, gu = d.get("g-rel", {}), d.get("unassigned", {})
print(f"{gr.get("active_workers")},{gr.get("queued_items")},{gr.get("spend_7d_pico")},{gu.get("queued_items")}")' "$ov")
  chk "L20 goals_overview rolls up goal/initiative tags and unassigned items" "$got_ov" "1,1,42000,1"

  # L25: siblings on different logins contend on the shared ancestor. Left
  # reaches root twice; depends_on must NOT make outside a root member.
  jq -er '.operations[].sql.up' "$HERE/migrations/0006_fractal_scopes.json" | AU=${OWN:-$AU} adm -f - >/dev/null || exit 2
  adm >/dev/null <<'SQL' || exit 2
    insert into lung.scopes (scope_id,kind,slug,title,project_id,slot_cap)
    select md5(k)::uuid, case when k in ('top','mid') then 'portfolio' else 'project' end,
           k,k,case when k not in ('top','mid') then md5(k)::uuid end,case when k='top' then 1 end
    from unnest(array['top','mid','left','right','outside']) k;
    insert into lung.scope_edges(parent_scope_id,child_scope_id,edge_kind)
    select md5(p)::uuid,md5(c)::uuid,t from (values ('top','mid','contains'),('mid','left','contains'),
      ('top','left','contains'),('top','right','contains'),('top','outside','depends_on')) v(p,c,t);
SQL
  rid=$(adm -c "select md5('right')::uuid")
  as door send pool left1 '{"project":"left"}' >/dev/null || exit 2
  as door send pool right1 "{\"project_id\":\"$rid\"}" >/dev/null || exit 2
  for pair in a:left1 b:right1; do
    (as "${pair%:*}" claim pool "${pair#*:}" 60 >"$T/$pair.lease"; echo $? >"$T/$pair.status") &
  done; wait
  chk 'L25 two logins, one shared slot' "$(sort -n "$T"/*.status | paste -sd,)" '0,10'
  losing=$(as c snapshot pool | jq -sr '[.[]|select(.body.id=="left1" or .body.id=="right1")|select(.visible and .gen==0)|.body.id] | .[]')
  [[ $losing == left1 || $losing == right1 ]] || { echo 'FAIL L25 expected one untouched loser'; exit 1; }
  chk 'L25 loser remains visible without consuming a delivery' "$(rc as c claim pool "$losing" 60)" 10
  as door send pool outsider '{"project":"outside"}' >/dev/null || exit 2
  chk 'L25 unrelated dependency can run despite saturation' "$(rc as c claim pool outsider 60)" 0
  adm -c "update lung.scopes set slot_cap=2 where slug='top'" >/dev/null || exit 2
  chk 'L25 second slot usable across a diamond' "$(rc as c claim pool "$losing" 60)" 0
  as door send pool third '{"project":"right"}' >/dev/null || exit 2
  chk 'L25 both siblings count towards parent occupancy' "$(rc as b claim pool third 60)" 10
  adm -c "update lung.scopes set slot_cap=3 where slug='top'" >/dev/null || exit 2
  chk 'L25 diamond counts left only once; third slot usable' "$(rc as b claim pool third 60)" 0
  adm -c "update lung.scopes set slot_cap=null where slug='top'; update lung.scopes set status='archived' where slug='mid'" >/dev/null || exit 2
  as door send pool fourth '{"project":"left"}' >/dev/null || exit 2
  chk 'L25 an inactive ancestor blocks even with another active path' "$(rc as b claim pool fourth 60)" 10
  as door send pool mismatch "{\"project\":\"outside\",\"project_id\":\"$rid\"}" >/dev/null || exit 2
  chk 'L25 conflicting project identity refused' "$(rc as c claim pool mismatch 60)" 10
  as door send pool unknown '{"project":"unregistered"}' >/dev/null || exit 2
  chk 'L25 unresolved project cannot claim against an empty chain' "$(rc as c claim pool unknown 60)" 10

  # L26: dedicated producer logins can request an issued assignment only. The
  # owner provisions the binding; neither producer has ordinary send rights.
  AU=${OWN:-$AU} adm -f "$HERE/sql/projects.sql" >/dev/null || exit 2
  jq -er '.operations[].sql.up' "$HERE"/migrations/{0015_auth_principals,0061_engagement_submission,0062_engagement_result,0064_delegate_finding}.json |
    AU=${OWN:-$AU} adm -f - >/dev/null || exit 2
  group=lg_eng_$TAG
  adm -c "create role $group nologin; grant usage on schema lung_engagement to $group; grant execute on function lung_engagement.submit(uuid),lung_engagement.result(uuid,uuid) to $group" >/dev/null || exit 2
  roles+=("$group"); mkrole captain "$group"; mkrole peer "$group"
  adm -v captain="$(rolename captain)" >/dev/null <<'SQL' || exit 2
    insert into lung.projects(project_id,slug,name,problem_statement) values(md5('right')::uuid,'right','test','fixture');
    insert into lung.principals(principal_id,tenant_id,kind,status,display_name)
      values(md5('actor')::uuid,md5('tenant')::uuid,'agent','active','fixture');
    insert into lung.scope_memberships(tenant_id,principal_id,scope_id,role)
      values(md5('tenant')::uuid,md5('actor')::uuid,md5('right')::uuid,'operator');
    insert into lung_engagement.engagements values(md5('eng')::uuid,:'captain'::regrole::oid,md5('tenant')::uuid,
      md5('actor')::uuid,md5('right')::uuid,'reader',now()+interval '1 hour');
    insert into lung.items(item_id,project_id,slug,title,status)
      select md5(k)::uuid,md5('right')::uuid,k,k,'ready' from unnest(array['bound','stale','collision','wrongrev','cancelled','malformed']) k;
    insert into lung_engagement.assignments select item_id,md5('eng')::uuid,version,
      '{"intent":"fixture@v1:R7: preview only. Can we publish?","done_when":"checked","deps":[],"keys":[],"class":"impl","needs":[],"retries":1,"priority":1,"deliverable":"finding","revision":"fixture-v1"}'::jsonb
      from lung.items where project_id=md5('right')::uuid;
SQL
  submit() {
    if [[ ${LUNG_Q##*/} == lung-queue ]]; then as "$1" submit-assignment "$2"; else
      raw "$1" -v item="$2" -f - <<<"select lung_engagement.submit(:'item'::uuid);"
    fi
  }
  item=$(adm -c "select md5('bound')::uuid")
  if [[ ${LUNG_Q##*/} == lung-queue ]]; then
    chk 'L26 native command refuses extra scope arguments' "$(rc as captain submit-assignment "$item" other)" 2
    chk 'L26 unrelated producer gets a typed refusal' "$(rc as peer submit-assignment "$item")" 10
  fi
  chk 'L26 unrelated producer gets no receipt' "$(submit peer "$item")" ''
  chk 'L26 restricted producer has no arbitrary pool send' "$(rc as captain send pool extra '{}')" 2
  submit captain "$item" >"$T/sub1" & one=$!
  submit captain "$item" >"$T/sub2" & two=$!
  wait "$one" && wait "$two" || exit 2
  sub=$(<"$T/sub1")
  [[ $sub =~ ^[0-9]+$ ]] || exit 2
  chk 'L26 concurrent submissions converge on one receipt' "$(<"$T/sub2")" "$sub"
  chk 'L26 peer cannot recover another producer receipt' "$(submit peer "$item")" ''
  chk 'L26 replay returns original receipt' "$(submit captain "$item")" "$sub"
  chk 'L26 scope and sender are authoritative' "$(adm -c "select count(*) from lung_engagement.submissions where msg_id=$sub and sender='$(rolename captain)' and envelope->>'funding_scope'='$rid' and envelope->>'reply_to'='reader'")" 1
  adm -c "update pgmq.q_pool set message=message || '{\"intent\":\"different\"}'::jsonb where msg_id=$sub" >/dev/null || exit 2
  chk 'L26 substituted packet cannot be claimed' "$(rc as b claim pool "$item" 60)" 10
  adm -c "update pgmq.q_pool set message=(select envelope from lung_engagement.submissions where msg_id=$sub) where msg_id=$sub" >/dev/null || exit 2
  adm -c "update lung.scope_memberships set role='viewer' where principal_id=md5('actor')::uuid" >/dev/null || exit 2
  chk 'L26 withdrawn authority prevents claim' "$(rc as b claim pool "$item" 60)" 10
  adm -c "update lung.scope_memberships set role='operator' where principal_id=md5('actor')::uuid" >/dev/null || exit 2
  bound_lease=$(as b claim pool "$item" 60) || exit 2
  chk 'L26 first authorized delivery retains its generation' "$(jq -r .gen <<<"$bound_lease")" 1
  stale=$(adm -c "select md5('stale')::uuid")
  adm -c "update lung.items set version=version+1 where item_id='$stale'" >/dev/null || exit 2
  chk 'L26 changed work version gets no receipt' "$(submit captain "$stale")" ''
  collision=$(adm -c "select md5('collision')::uuid")
  as door send pool "$collision" '{}' >/dev/null || exit 2
  chk 'L26 conflicting send cannot be mistaken for an engagement receipt' "$(submit captain "$collision")" ''
  chk 'L26 reserved item cannot be claimed without receipt' "$(rc as c claim pool "$collision" 60)" 10
  as door send pool unbound '{"engagement_id":"unissued"}' >/dev/null || exit 2
  chk 'L26 unbound engagement not accepted as ordinary work' "$(rc as c claim pool unbound 60)" 10
  as door send pool ordinary '{}' >/dev/null || exit 2
  chk 'L26 unrelated ordinary work still claimable' "$(rc as c claim pool ordinary 60)" 0

  # L27: reconcile by immutable coordinates, never by inbox notification count.
  result() {
    if [[ ${LUNG_Q##*/} == lung-queue ]]; then as "$1" assignment-result "$2" "$3"; else
      raw "$1" -v engagement="$2" -v item="$3" -f - <<<"select lung_engagement.result(:'engagement'::uuid, :'item'::uuid);"
    fi
  }
  eng=$(adm -c "select md5('eng')::uuid")
  chk 'L27 restricted producer cannot enumerate outcomes' "$(rc as captain outcomes pool)" 2
  chk 'L27 outstanding assignment is pending' "$(result captain "$eng" "$item" | jq -r .status)" pending
  report='{"outcome":"finding","revision":"fixture-v1","private":"omitted","review":{"verdict":"notes","findings":[{"declaration":"fixture@v1:R7","severity":"note","why":"Preview only"}]}}'
  if [[ -n $own && -x $HERE/../.lake/build/bin/lung-agent ]]; then
    report=$(review_lease "$bound_lease" bound | jq -ce '.private="omitted"') || exit 2
  fi
  as b finish pool "$sub" 1 "$report" >/dev/null || exit 2
  got=$(result captain "$eng" "$item") || exit 2
  chk 'L27 projected result has matching origin and no raw outcome' "$(jq -r --arg e "$eng" --arg i "$item" '
    .engagement==$e and .item==$i and .status=="finding" and .revision=="fixture-v1" and
    .verdict=="notes" and .findings[0].declaration=="fixture@v1:R7" and (has("private")|not)' <<<"$got")" true
  chk 'L27 another process can read the same result' "$(result captain "$eng" "$item")" "$got"
  chk 'L27 wrong login gets no result' "$(result peer "$eng" "$item")" ''
  chk 'L27 wrong engagement gets no result' "$(result captain "$rid" "$item")" ''

  # L28: real chat -> native stdio finding port -> scoped PostgreSQL read.
  # Only the model is scripted. Neither process gets an administrator login.
  if [[ -n $own && ${LUNG_Q##*/} == lung-queue && -x $HERE/../.lake/build/bin/lung-agent ]]; then
    chat_finding() (
      set -eo pipefail
      local user=$1 expected=$2 bin dir cfg
      bin=$(realpath "$LUNG_Q"); dir="$T/chat-$user"
      cd "$HERE/.."; source scripts/mock-serve.sh
      mkdir -p "$dir/work"
      umask 077
      awk -F: -v u="$(rolename "$user")" '$4==u' "$T/pgpass" >"$dir/pass"
      cfg=$(jq -cn --arg bin "$bin" --arg e "$eng" --arg i "$item" --arg h "$SH" --arg port "$SP" \
        --arg db "$DB" --arg u "$(rolename "$user")" --arg pw "$dir/pass" '
        [{name:"assignment",transport:"stdio",command:$bin,args:["finding-port",$e,$i],allowedTools:["finding"],
          env:{LUNG_POOL_HOST:$h,LUNG_POOL_PORT:$port,LUNG_POOL_USER:$u,LUNG_POOL_DB:$db,PGPASSFILE:$pw}}]')
      MOCK_BODIES="$dir/wire" mock_serve '{"replies":[{"tool_calls":[{"name":"mcp__assignment__finding","arguments":{}}]},"Read.","Resumed."]}'
      trap 'kill "$srv" 2>/dev/null || :; wait "$srv" || :' EXIT
      chat() { env -i PATH="$PATH" HOME="$dir" LUNG_HOME="$dir/home" LUNG_WORKDIR="$dir/work" \
        LUNG_JOURNAL="$dir/parent.j" LUNG_NO_PYTHON=1 LUNG_JAIL_WORK_RO=1 LUNG_MCP_SERVERS="$cfg" \
        LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY=x LUNG_MODEL=mock LUNG_CALLS_PER_HOUR=1000 \
        timeout 60 .lake/build/bin/lung-agent chat "$@" >"$dir/out" 2>&1; }
      chat 'Read the assigned finding.'
      if [[ $user == captain ]]; then
        # Same signed journal, fresh process each time. A refused replay must
        # reach neither the model nor the journal, and a legitimate retry works.
        local original=$cfg
        cp "$dir/parent.j" "$dir/before"
        refused_replay() {
          if chat "$@"; then echo 'expected finding replay refusal' >&2; exit 1; fi
          grep -q 'assignment finding unavailable for replay' "$dir/out" || exit 1
          cmp "$dir/before" "$dir/parent.j" || exit 1
          [[ ! -e $dir/wire/3.json ]] || exit 1
        }
        cfg='[]'
        refused_replay --continue "$dir/parent.j" --message 'No binding'
        refused_replay --recover "$dir/parent.j"
        cfg=$(jq -c --arg other "$rid" '.[0].args[1]=$other' <<<"$original")
        refused_replay --continue "$dir/parent.j" --message 'Different engagement'
        cfg=$(jq -c --arg u "$(rolename peer)" --arg pass "$T/chat-peer/pass" \
          '.[0].env.LUNG_POOL_USER=$u | .[0].env.PGPASSFILE=$pass' <<<"$original")
        refused_replay --continue "$dir/parent.j" --message 'Different login'
        cfg=$original
        # Same valid status, identity and revision but different evidence. An
        # identity-only check would let the stale text reach the next request.
        adm -c "update lung.outcome set body=jsonb_set(body,'{review,findings,0,why}',to_jsonb('changed'::text)) where q='pool' and msg_id=$sub" >/dev/null
        refused_replay --continue "$dir/parent.j" --message 'Evidence changed'
        adm -v original="$report" -f - <<<"update lung.outcome set body=:'original'::jsonb where q='pool' and msg_id=$sub" >/dev/null
        adm -c "update lung.principals set status='suspended' where principal_id=md5('actor')::uuid" >/dev/null
        refused_replay --continue "$dir/parent.j" --message 'Access withdrawn'
        adm -c "update lung.principals set status='active' where principal_id=md5('actor')::uuid" >/dev/null
      fi
      chat --continue "$dir/parent.j" --message 'What did they find?'
      jq -e '[.tools[].function.name]|sort==["mcp__assignment__finding","recall"]' "$dir/wire/1.json" >/dev/null
      for n in 2 3; do
        jq -e --argjson want "$expected" '[.messages[] | select(.role=="tool") | .content] as $texts |
          ($texts|length)==1 and (if $want==null then ($texts[0]|contains("assignment finding unavailable"))
          else ($texts[0]|fromjson)==$want end)' "$dir/wire/$n.json" >/dev/null
      done
    )
    invalid=$(as captain finding-port "$eng" "$item" <<'RPC'
{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"finding","arguments":{}}}
{"jsonrpc":"2.0","id":2,"method":"initialize","params":{"protocolVersion":"2024-11-05"}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"finding","arguments":{"item":"other"}}}
{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"submit-assignment","arguments":{}}}
RPC
    ) || exit 2
    chk 'L28 no early call, selector override or submission' "$(jq -sr 'map(select(.error and (has("result")|not)).id)|join(",")' <<<"$invalid")" '1,3,4'
    chat_finding peer null
    chk 'L28 separate login receives no finding, including on continuation' "$?" 0
    chat_finding captain "$got"
    chk 'L29 bound finding survives authorized continuation only; refused wakes reach no model' "$?" 0
  else
    echo 'SKIP L28 chat finding (needs own container, native lung-queue and lung-agent)'; skip=$((skip+1))
  fi
  adm -c "update lung.principals set status='suspended' where principal_id=md5('actor')::uuid" >/dev/null || exit 2
  chk 'L27 suspension withholds an already completed result' "$(result captain "$eng" "$item")" ''
  adm -c "update lung.principals set status='active' where principal_id=md5('actor')::uuid" >/dev/null || exit 2
  for scenario in wrongrev cancelled malformed; do
    key=$(adm -c "select md5('$scenario')::uuid")
    msg=$(submit captain "$key") || exit 2
    if [[ $scenario == cancelled ]]; then
      as adm cancel pool "$key" >/dev/null || exit 2
      chk 'L27 cancellation is terminal, not an empty review' "$(result captain "$eng" "$key" | jq -r .status)" no_finding
      continue
    fi
    as b claim pool "$key" 60 >/dev/null || exit 2
    if [[ $scenario == wrongrev ]]; then
      as b finish pool "$msg" 1 "${report/fixture-v1/fixture-v2}" >/dev/null || exit 2
      chk 'L27 changed revision is withheld even at SQL boundary' "$(result captain "$eng" "$key")" ''
    else
      as b finish pool "$msg" 1 "${report/notes/clean}" >/dev/null || exit 2
      if [[ ${LUNG_Q##*/} == lung-queue ]]; then
        chk 'L27 native reader rejects contradictory verdict' "$(rc result captain "$eng" "$key")" 2
      fi
    fi
  done

  # L30: the chat has only the narrow delegate and finding grants. A different
  # login runs the compiled dispatch supervisor, using the existing pool lease.
  if [[ -n $own && ${LUNG_Q##*/} == lung-queue && -x $HERE/../.lake/build/bin/lung-agent && -x $HERE/../.lake/build/bin/lung-dispatch ]]; then
    AU=${OWN:-$AU} adm -f "$HERE/sql/provider_config.sql" >/dev/null || exit 2
    jq -er '.operations[].sql.up' "$HERE"/migrations/{0011_limits_allowances,0065_finding_launch,0066_finding_funding,0067_project_finding}.json | AU=${OWN:-$AU} adm -f - >/dev/null || exit 2
    meter_group=lg_meter_$TAG
    adm -c "create role $meter_group nologin; grant usage on schema lung_engagement to $meter_group; grant execute on function lung_engagement.settle_finding(uuid,text,numeric) to $meter_group" >/dev/null || exit 2
    roles+=("$meter_group"); mkrole meter "$meter_group"; mkrole othermeter "$meter_group"
    review_group=lg_review_$TAG
    adm -c "create role $review_group nologin; grant usage on schema lung_engagement to $review_group; grant execute on function lung_engagement.take_finding(uuid),lung_engagement.progress_finding(uuid,bigint,int,jsonb) to $review_group" >/dev/null || exit 2
    roles+=("$review_group"); mkrole specialist "$review_group"; mkrole alternate "$review_group"
    bind_provider() {
      adm -v project="$1" -v model="$2" -v endpoint="http://127.0.0.1:$3/v1" >/dev/null <<'SQL'
        insert into lung.allowances(allowance_id,tenant_id,project_id,unit,grant_kind,grant_amount,period_kind,source_kind,overage_kind,cost_fn_spec)
          values ('budget-'||:'project',md5('tenant')::uuid,md5(:'project')::uuid,'money(USD)','balance',50000000000000,'none','counted','refused','{}') on conflict do nothing;
        insert into lung.project_providers(project_id,provider_ref,provider_kind,priority,credential_source,credential_ref,allowance_id,adapter)
          values(md5(:'project')::uuid,'primary','local',0,'broker','fixture-'||:'project','budget-'||:'project',jsonb_build_object('base_url',:'endpoint'))
          on conflict(project_id,provider_ref) do update set adapter=excluded.adapter,version=lung.project_providers.version+1;
        insert into lung.project_model_routes(project_id,model_class,hop_order,provider_ref,model_id,is_default)
          values(md5(:'project')::uuid,'review',0,'primary',:'model',true)
          on conflict(project_id,model_class,hop_order) do update set model_id=excluded.model_id,version=lung.project_model_routes.version+1;
SQL
    }
    delegate_roundtrip() (
      set -eo pipefail
      local bin dir key code cfg msg pid
      bin=$(realpath "$LUNG_Q"); dir="$T/delegate"
      cd "$HERE/.."; source scripts/mock-serve.sh
      adm -c "revoke execute on function lung_engagement.submit(uuid) from $group; grant execute on function lung_engagement.submit_finding(uuid,uuid) to $group" >/dev/null
      adm >/dev/null <<'SQL'
        insert into lung.allowances(allowance_id,tenant_id,project_id,unit,grant_kind,grant_amount,period_kind,source_kind,overage_kind,floor_amount,cost_fn_spec)
          values ('shared',md5('tenant')::uuid,md5('top')::uuid,'money(USD)','balance',100000000000000,'none','counted','refused',5000000000000,'{}');
        insert into lung.allowance_ledger(tenant_id,allowance_id,version,entry_kind,unit,amount,item_id,period_id)
          values (md5('tenant')::uuid,'shared',1,'settle','money(USD)',60000000000000,'spent','balance'),
                 (md5('tenant')::uuid,'shared',2,'reserve','money(USD)',25000000000000,'held','balance');
        insert into lung.items(item_id,project_id,slug,title,status)
          select md5(k)::uuid,md5('right')::uuid,k,k,'ready' from unnest(array['investigate','code','uncertain','withdrawn']) k;
        insert into lung_engagement.assignments
          select i.item_id,a.engagement_id,i.version,case when i.slug='code' then a.packet-'deliverable' else a.packet end
          from lung.items i cross join lung_engagement.assignments a
          where i.slug in ('investigate','code','uncertain','withdrawn') and a.item_id=md5('bound')::uuid;
SQL
      key=$(adm -c "select md5('investigate')::uuid"); code=$(adm -c "select md5('code')::uuid")
      [[ $(rc as captain submit-assignment "$key") == 2 ]]
      for pair in "$eng:$code" "$rid:$key"; do
        [[ -z $(raw captain -c "select lung_engagement.submit_finding('${pair%:*}','${pair#*:}')") ]]
      done
      mkdir -p "$dir/work"
      cfg=$(jq -cn --arg bin "$bin" --arg e "$eng" --arg i "$key" --arg h "$SH" --arg port "$SP" \
        --arg db "$DB" --arg u "$(rolename captain)" --arg pw "$T/chat-captain/pass" '
        ["delegate","finding"]|map({name:.,transport:"stdio",command:$bin,args:[(.+"-port"),$e,$i],allowedTools:[.],
          env:{LUNG_POOL_HOST:$h,LUNG_POOL_PORT:$port,LUNG_POOL_USER:$u,LUNG_POOL_DB:$db,PGPASSFILE:$pw}})')
      MOCK_BODIES="$dir/wire" mock_serve '{"cost":0.001,"replies":[
        {"tool_calls":[{"name":"mcp__delegate__delegate","arguments":{}}]},"Submitted.",
        {"tool_calls":[{"name":"mcp__finding__finding","arguments":{}}]},"Pending.",
        {"tool_calls":[{"name":"report_findings","arguments":{"findings":[{"declaration":"fixture@v1:R7","severity":"note","why":"Preview only"}]}}]},
        {"tool_calls":[{"name":"mcp__finding__finding","arguments":{}}]},"Received."]}'
      trap 'kill "$srv" 2>/dev/null || :; wait "$srv" || :' EXIT
      turn() { env -i PATH="$PATH" HOME="$dir" LUNG_HOME="$dir/home" LUNG_WORKDIR="$dir/work" \
        LUNG_JOURNAL="$dir/j" LUNG_NO_PYTHON=1 LUNG_JAIL_WORK_RO=1 LUNG_MCP_SERVERS="$cfg" \
        LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY=x LUNG_MODEL=mock LUNG_CALLS_PER_HOUR=1000 \
        timeout 60 .lake/build/bin/lung-agent chat "$@" >"$dir/out" 2>&1; }
      latest() { jq -ce '[.messages[]|select(.role=="tool")|.content|fromjson]|last' "$dir/wire/$1.json"; }
      turn 'Delegate the approved investigation.'
      msg=$(latest 2 | jq -er 'select(.status=="submitted")|.message')
      cat >"$dir/runner" <<SH
#!/bin/sh
set -eu
[ -z "\${PGPASSFILE:-}\${LUNG_POOL_USER:-}\${LUNG_MCP_SERVERS:-}" ]
[ "\$LUNG_ALLOWANCE_USD" = "\$LUNG_FUSE_USD" ]
[ "\$LUNG_PROJECT_ID:\$LUNG_CREDENTIAL_REF:\$LUNG_MODEL" = '$rid:fixture-right:mock' ]
[ "\$LUNG_BASE_URL" = 'http://127.0.0.1:$port/v1' ]
echo "\$LUNG_FUSE_USD" >> '$dir/starts'
[ ! -e '$dir/fail' ] || exit 19
for i in \$(seq 300); do [ ! -e '$dir/go' ] || break; sleep .05; done
[ -e '$dir/go' ] || exit 20
export LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000
exec '$PWD/.lake/build/bin/lung-agent' "\$@"
SH
      chmod +x "$dir/runner"
      supervise() { env -i PATH="$PATH" HOME="$dir" LUNG_POOL_HOST="$SH" LUNG_POOL_PORT="$SP" LUNG_POOL_DB="$DB" \
        LUNG_POOL_USER="$(rolename "$1")" PGPASSFILE="$T/pgpass" LUNG_FINDING_RUNNER="$dir/runner" \
        timeout 60 .lake/build/bin/lung-dispatch finding "$key"; }
      [[ $(rc supervise specialist) == 10 ]]
      adm -c "insert into lung_engagement.launches values('$key','$(rolename specialist)'::regrole::oid,now()+interval '45 seconds',10,250,25,500)" >/dev/null
      fund() { adm -c "insert into lung_engagement.funding values('$1','shared',$2,'$(rolename meter)'::regrole::oid)" >/dev/null; }
      settle() { raw "$1" -c "select lung_engagement.settle_finding('$key','fixture-receipt',$2)"; }
      [[ $(rc supervise specialist) == 10 && ! -e $dir/starts ]]
      [[ $(adm -c "select read_ct from pgmq.q_pool where msg_id=$msg") == 0 ]]
      bind_provider right mock "$port"
      fund "$key" 10000000000000
      adm -c "update lung.project_model_routes set model_id='substitute'" >/dev/null
      [[ $(rc supervise specialist) == 10 && ! -e $dir/starts ]]
      adm -c "update lung.project_model_routes set model_id='mock'; update lung.project_providers set credential_ref='different'" >/dev/null
      [[ $(rc supervise specialist) == 10 && ! -e $dir/starts ]]
      adm -c "update lung.project_providers set credential_ref='fixture-right'; update lung.allowances set grant_amount=1 where allowance_id='budget-right'" >/dev/null
      [[ $(rc supervise specialist) == 10 && ! -e $dir/starts ]]
      adm -c "update lung.allowances set grant_amount=50000000000000 where allowance_id='budget-right'" >/dev/null
      [[ $(rc supervise alternate) == 10 ]]
      # Exactly at the boundary. One more pico of protected floor must close
      # it. Missing or externally metered balances cannot use the counted path.
      for invalid in 'floor_amount=5000000000001' 'grant_amount=null' "source_kind='reported'"; do
        adm -c "update lung.allowances set $invalid where allowance_id='shared'" >/dev/null
        [[ $(rc supervise specialist) == 10 && ! -e $dir/starts ]]
        adm -c "update lung.allowances set floor_amount=5000000000000,grant_amount=100000000000000,source_kind='counted' where allowance_id='shared'" >/dev/null
      done
      [[ $(adm -c "select count(*) from lung.allowance_ledger where allowance_id='shared'") == 2 ]]
      supervise specialist 2>"$dir/events" & pid=$!
      for i in {1..150}; do grep -q '"event":"renewed"' "$dir/events" && break; sleep .05; done
      grep -q '"event":"renewed"' "$dir/events"
      [[ $(<"$dir/starts") == 10 && $(rc supervise specialist) == 10 ]]
      [[ $(settle meter 4000000000000) == f ]]
      [[ $(adm -c "select count(*) from lung_engagement.attempts where msg_id=$msg and gen=1") == 1 ]]
      turn --continue "$dir/j" --message 'Any result yet?'
      latest 4 | jq -e '.status=="pending"' >/dev/null
      touch "$dir/go"; wait "$pid"
      [[ $(rc supervise specialist) == 10 && $(wc -l <"$dir/starts") == 1 ]]
      jq -e '[.tools[].function.name]==["recall","report_findings"]' "$dir/wire/5.json" >/dev/null
      turn --continue "$dir/j" --message 'What did the reviewer find?'
      latest 7 | jq -e --arg i "$key" '.status=="finding" and .item==$i and .findings[0].why=="Preview only"' >/dev/null
      [[ $(adm -c "select count(*) from lung_engagement.submissions where item_id in ('$key','$code')") == 1 ]]
      # Completion is not billing. Only an independent final receipt releases
      # unused exposure. A retry cannot duplicate either ledger append.
      [[ $(settle othermeter 4000000000000) == f ]]
      [[ $(settle meter 4000000000000) == t && $(settle meter 4000000000000) == t ]]
      [[ $(settle meter 0) == f ]]
      for account in shared budget-right; do
        [[ $(adm -c "select string_agg(entry_kind||':'||amount,',' order by version) from lung.allowance_ledger where item_id='$key' and allowance_id='$account'") == 'reserve:10000000000000,settle:4000000000000,release:6000000000000' ]]
      done
      [[ $(adm -c "select count(*) from lung_engagement.charges where item_id='$key'") == 1 ]]
      # The first process disappears without a report. Even administrative
      # lease release must not turn a retry into a second launch.
      for scenario in uncertain withdrawn; do
        key=$(adm -c "select md5('$scenario')::uuid")
        msg=$(raw captain -c "select lung_engagement.submit_finding('$eng','$key')")
        adm -c "insert into lung_engagement.launches values('$key','$(rolename specialist)'::regrole::oid,now()+interval '45 seconds',10,250,25,500)" >/dev/null
        fund "$key" 1000000000000
        if [[ $scenario == uncertain ]]; then
          touch "$dir/fail"
          [[ $(rc supervise specialist) == 3 ]]
          as adm release pool "$msg" >/dev/null
          [[ $(rc supervise specialist) == 10 && $(wc -l <"$dir/starts") == 2 ]]
        else
          rm "$dir/go" "$dir/fail"
          supervise specialist 2>"$dir/revoked" & pid=$!
          for i in {1..150}; do [[ $(wc -l <"$dir/starts") == 3 ]] && break; sleep .05; done
          [[ $(wc -l <"$dir/starts") == 3 ]]
          adm -c "update lung.principals set status='suspended' where principal_id=md5('actor')::uuid" >/dev/null
          local exit_code=0; wait "$pid" || exit_code=$?
          [[ $exit_code == 3 ]] && grep -q '"event":"renewRefused"' "$dir/revoked" || exit 1
        fi
        [[ $(adm -c "select count(*) from lung.outcome where q='pool' and msg_id=$msg") == 0 ]]
        [[ $(adm -c "select string_agg(entry_kind,',') from lung.allowance_ledger where item_id='$key'") == reserve,reserve ]]
      done
      [[ ! -e $dir/wire/8.json ]]
    )
    delegate_roundtrip
    chk 'L30 funded supervisor starts once; final charge settles once; uncertain attempts stay reserved' "$?" 0

    # L31: two Captains, projects and launcher logins, one parent balance.
    # 100 - 64 settled - 27 held - 5 floor = 4 left. Both request all four.
    allowance_race() (
      set -eo pipefail
      adm -v peer="$(rolename peer)" >/dev/null <<'SQL'
        update lung.principals set status='active' where principal_id=md5('actor')::uuid;
        insert into lung.projects(project_id,slug,name,problem_statement) values(md5('sibling')::uuid,'sibling','test','fixture');
        insert into lung.scopes(scope_id,project_id,slug,title,kind) values(md5('sibling')::uuid,md5('sibling')::uuid,'sibling','test','project');
        insert into lung.scope_edges(parent_scope_id,child_scope_id) values(md5('top')::uuid,md5('sibling')::uuid);
        insert into lung.principals(principal_id,tenant_id,kind,status,display_name) values(md5('other')::uuid,md5('tenant')::uuid,'agent','active','fixture');
        insert into lung.scope_memberships(tenant_id,principal_id,scope_id,role) values(md5('tenant')::uuid,md5('other')::uuid,md5('sibling')::uuid,'operator');
        insert into lung_engagement.engagements values(md5('second')::uuid,:'peer'::regrole::oid,md5('tenant')::uuid,md5('other')::uuid,md5('sibling')::uuid,'beta',now()+interval '1 hour');
        insert into lung.items(item_id,project_id,slug,title,status) select md5('race-'||k)::uuid,md5(k)::uuid,k,k,'ready' from unnest(array['right','sibling']) k;
        insert into lung_engagement.assignments select i.item_id,e.engagement_id,i.version,a.packet
          from lung.items i join lung_engagement.engagements e using(project_id) cross join lung_engagement.assignments a
          where i.slug in ('right','sibling') and a.item_id=md5('bound')::uuid;
SQL
      local id actor project supervisor engagement
      bind_provider sibling mock-sibling 1
      for project in right sibling; do
        if [[ $project == right ]]; then actor=captain; supervisor=specialist; engagement=eng; else actor=peer; supervisor=alternate; engagement=second; fi
        id=$(adm -c "select md5('race-$project')::uuid")
        raw "$actor" -c "select lung_engagement.submit_finding(md5('$engagement')::uuid,'$id')" >/dev/null
        adm -c "insert into lung_engagement.launches values('$id','$(rolename "$supervisor")'::regrole::oid,now()+interval '1 minute',10,250,25,500); insert into lung_engagement.funding values('$id','shared',4000000000000,'$(rolename meter)'::regrole::oid)" >/dev/null
      done
      # Count actual process starts, not just issued tickets. Simulate a lost
      # worker so the winner must stay reserved while the other host competes.
      cat >"$T/metered-runner" <<SH
#!/bin/sh
set -eu
echo "\$LUNG_FUSE_USD" >> '$T/metered-starts'
exit 19
SH
      chmod +x "$T/metered-runner"
      race() {
        local code=0 uuid
        uuid=$(adm -c "select md5('race-$1')::uuid")
        env -i PATH="$PATH" HOME="$T" LUNG_POOL_HOST="$SH" LUNG_POOL_PORT="$SP" LUNG_POOL_DB="$DB" \
          LUNG_POOL_USER="$(rolename "$2")" PGPASSFILE="$T/pgpass" LUNG_FINDING_RUNNER="$T/metered-runner" \
          timeout 60 "$HERE/../.lake/build/bin/lung-dispatch" finding "$uuid" 2>"$T/$1.events" || code=$?
        echo "$code" >"$T/$1.exit"
      }
      race right specialist & one=$!
      race sibling alternate & two=$!
      wait "$one"; wait "$two"
      [[ $(sort -n "$T/right.exit" "$T/sibling.exit" | paste -sd,) == 3,10 ]]
      [[ $(<"$T/metered-starts") == 4 ]]
      [[ $(adm -c "select count(*) from lung.allowance_ledger where allowance_id='shared' and entry_kind='reserve' and amount=4000000000000") == 1 ]]
      [[ $(adm -c "select count(*) from lung.allowance_ledger where allowance_id in ('budget-right','budget-sibling') and entry_kind='reserve' and amount=4000000000000") == 1 ]]
      [[ $(adm -c "select count(*) from pgmq.q_pool where message->>'id' in (md5('race-right')::uuid::text,md5('race-sibling')::uuid::text) and read_ct=0") == 1 ]]
    )
    allowance_race
    chk 'L31 two projects race for the final shared allowance; one launcher starts' "$?" 0

    # L32: two actual reviewer processes on one host, separate mock recipients.
    # The inherited client model, endpoint and token must reach neither provider.
    project_routes() (
      set -eo pipefail
      cd "$HERE/.."; source scripts/mock-serve.sh
      local p actor supervisor id cfg pid spec
      local -a servers=() jobs=()
      trap 'for pid in "${servers[@]}"; do kill "$pid" 2>/dev/null || :; wait "$pid" || :; done' EXIT
      adm -c "insert into lung.allowance_ledger(tenant_id,allowance_id,version,entry_kind,unit,amount)
        select md5('tenant')::uuid,'shared',max(version)+1,'topup','money(USD)',2000000000000 from lung.allowance_ledger where allowance_id='shared'" >/dev/null
      cat >"$T/project-runner" <<SH
#!/bin/sh
set -eu
[ -z "\${LUNG_API_KEY:-}\${OPENROUTER_API_KEY:-}\${PGPASSFILE:-}" ]
[ "\$LUNG_CREDENTIAL_SOURCE:\$LUNG_MODEL_CLASS:\$LUNG_PROVIDER_REF" = broker:review:primary ]
# Local recipient fixture exercises the agent's file input, not production TLS.
umask 077
export LUNG_CREDENTIAL_FILE="\$LUNG_WORKDIR/credential.key"
case "\$LUNG_CREDENTIAL_REF" in
  fixture-right) printf '%s' synthetic-right >"\$LUNG_CREDENTIAL_FILE" ;;
  fixture-sibling) printf '%s' synthetic-sibling >"\$LUNG_CREDENTIAL_FILE" ;;
  *) exit 1 ;;
esac
# The invented models have no catalog entries. Supply their fixture window.
export LUNG_CALLS_PER_HOUR=1000 LUNG_WINDOW=32768
exec '$PWD/.lake/build/bin/lung-agent' "\$@"
SH
      chmod +x "$T/project-runner"
      # Build one approved source packet from a local, deliberately dirty
      # repository. No fixture content is taken from this checkout.
      local repo="$T/source" dispatch="$PWD/.lake/build/bin/lung-dispatch" rev fragment
      git init -q "$repo"
      mkdir "$repo/src"
      printf 'line one\nline two: λ\n' >"$repo/src/a file"
      printf 'not selected' >"$repo/src/other"
      ln -s other "$repo/src/link"
      printf '\377' >"$repo/binary"
      git -C "$repo" add .
      git -C "$repo" -c user.name=fixture -c user.email=fixture@example.invalid -c commit.gpgSign=false commit -qm fixture
      rev=$(git -C "$repo" rev-parse HEAD)
      printf 'uncommitted replacement' >"$repo/src/a file"
      prepare() (cd "$repo"; "$dispatch" finding-source "$@" <<<'Investigate the fixture.')
      for bad in src src/link 'src/*' ../outside missing binary; do
        [[ $(rc prepare "$rev" 'src/a file' "$bad") == 2 ]]
      done
      [[ $(rc prepare HEAD 'src/a file') == 2 ]]
      [[ $(rc "$dispatch" finding-source "$(git rev-parse HEAD)" spec/LungSpec/ProviderResolve.lean <<<'synthetic sk-placeholder-example-only') == 2 ]]
      fragment=$(prepare "$rev" 'src/a file')
      jq -e --arg rev "$rev" --arg blob "$(git -C "$repo" rev-parse "$rev:src/a file")" '
        .revision==$rev and (.intent|fromjson|.sources)==[{path:"src/a file",blob:$blob,text:"line one\nline two: λ\n"}]' <<<"$fragment" >/dev/null
      for p in right sibling; do
        spec='{"cost":0.001,"replies":[{"tool_calls":[{"name":"report_findings","arguments":{"findings":[{"declaration":"fixture@v1:R7","severity":"note","why":"Approved fixture"}]}}]}]}'
        MOCK_BODIES="$T/$p-wire" MOCK_REQUIRE_KEY="synthetic-$p" mock_serve "$spec"
        servers+=("$srv")
        bind_provider "$p" "mock-$p" "$port"
        if [[ $p == right ]]; then actor=captain; supervisor=specialist; cfg=eng; else actor=peer; supervisor=alternate; cfg=second; fi
        id=$(adm -c "select md5('route-$p')::uuid")
        adm -c "insert into lung.items(item_id,project_id,slug,title,status) values('$id',md5('$p')::uuid,'route-$p','fixture','ready');
          " >/dev/null
        adm -v fragment="$fragment" -v id="$id" -v cfg="$cfg" -v project="$p" >/dev/null <<'SQL'
          insert into lung_engagement.assignments select :'id'::uuid,md5(:'cfg')::uuid,1,
            packet || case when :'project'='right' then :'fragment'::jsonb else '{}'::jsonb end
            from lung_engagement.assignments where item_id=md5('bound')::uuid;
SQL
        raw "$actor" -c "select lung_engagement.submit_finding(md5('$cfg')::uuid,'$id')" >/dev/null
        adm -c "insert into lung_engagement.launches values('$id','$(rolename "$supervisor")'::regrole::oid,now()+interval '1 minute',10,250,25,500);
          insert into lung_engagement.funding values('$id','shared',1000000000000,'$(rolename meter)'::regrole::oid)" >/dev/null
        env -i PATH="$PATH" HOME="$T" LUNG_MODEL=wrong LUNG_API_KEY=wrong OPENROUTER_API_KEY=wrong LUNG_BASE_URL=http://127.0.0.1:1 \
          LUNG_POOL_HOST="$SH" LUNG_POOL_PORT="$SP" LUNG_POOL_DB="$DB" LUNG_POOL_USER="$(rolename "$supervisor")" \
          PGPASSFILE="$T/pgpass" LUNG_FINDING_RUNNER="$T/project-runner" timeout 60 .lake/build/bin/lung-dispatch finding "$id" 2>"$T/$p-log" & jobs+=("$!")
      done
      local failures=0
      for pid in "${jobs[@]}"; do wait "$pid" || failures=$((failures+1)); done
      [[ $failures == 0 ]] || exit 1
      jq -e --argjson expected "$fragment" 'any(.. | strings; (try fromjson catch null)==$expected)' "$T/right-wire/1.json" >/dev/null
      jq -e --arg rev "$rev" 'tostring|contains($rev)|not' "$T/sibling-wire/1.json" >/dev/null
      for p in right sibling; do
        jq -e --arg m "mock-$p" '.model==$m and (tostring|contains("synthetic-")|not)' "$T/$p-wire/1.json" >/dev/null
        [[ ! -e $T/$p-wire/2.json ]]
        [[ $(adm -c "select string_agg(allowance_id,',' order by allowance_id) from lung.allowance_ledger where item_id=md5('route-$p')::uuid::text") == "budget-$p,shared" ]]
      done
    )
    project_routes
    chk 'L32 two projects use distinct provider endpoints, models, fixture credentials and project balances' "$?" 0

    # L34: native source -> private draft -> owner decision -> one queue receipt.
    finding_request() (
      set -eo pipefail
      local dispatch="$HERE/../.lake/build/bin/lung-dispatch" key draft source receipt id a b
      key=$(adm -c "select md5('request')::uuid")
      source=$(cd "$T/source"; "$dispatch" finding-source "$(git rev-parse HEAD)" 'src/a file' <<<'Investigate the fixture.')
      request() { as "$1" request-finding chat "$key" audit "${2:-1}"; }
      [[ $(rc request peer <<<"$source") == 10 && $(rc request captain 2 <<<"$source") == 10 ]]
      [[ $(rc request captain <<<"$(jq '.+{project:"sibling"}' <<<"$source")") == 10 ]]
      board() { as captain investigations chat; }
      [[ $(board) == '[]' && $(rc as peer investigations chat) == 10 && $(rc as captain investigations copy) == 10 ]]
      draft=$(request captain <<<"$source")
      id=$(jq -er 'select(.status=="awaiting_approval" and (has("message")|not)) | .item' <<<"$draft")
      [[ $(request captain <<<"$source") == "$draft" ]]
      board | jq -e --arg key "$key" 'length==1 and .[0].request==$key and .[0].status=="awaiting_approval" and (tostring|contains("Investigate")|not)' >/dev/null
      [[ $(rc as captain cancel-investigation chat "$key") == 10 ]]
      [[ $(adm -c "select count(*) from lung.items where item_id='$id'") == 0 ]]
      [[ $(rc raw captain -v ON_ERROR_STOP=1 -c "insert into lung_engagement.finding_approvals(item_id,expires_at) values('$id',now()+interval '1 hour')") != 0 ]]
      adm -c "insert into lung_engagement.finding_approvals(item_id,expires_at) values('$id',now()+interval '1 hour')" >/dev/null
      [[ $(board | jq -r '.[0].status') == approved ]]
      [[ $(rc request captain <<<"$(jq '.intent="changed"' <<<"$source")") == 10 ]]
      adm -c "update lung.agent_profiles set read_only=false where profile_name='audit'" >/dev/null
      [[ $(rc request captain <<<"$source") == 10 ]]
      adm -c "update lung.agent_profiles set read_only=true where profile_name='audit'" >/dev/null
      request captain <<<"$source" >"$T/request1" & a=$!
      request captain <<<"$source" >"$T/request2" & b=$!
      wait "$a"; wait "$b"; cmp "$T/request1" "$T/request2"
      receipt=$(jq -er --arg id "$id" 'select(.item==$id and .status=="submitted") | .message' "$T/request1")
      [[ $(adm -c "select count(*) from pgmq.q_pool where msg_id=$receipt and message->>'id'='$id' and message->>'project'='right' and message->>'route_class'='review' and message->>'deliverable'='finding'") == 1 ]]
      [[ $(adm -c "select count(*) from pgmq.q_pool where message->>'id'='$id'") == 1 ]]
      [[ $(adm -c "select count(*) from lung_engagement.launches where item_id='$id'") == 0 ]]
      [[ $(as captain assignment-result "$(jq -r .engagement <<<"$draft")" "$id" | jq -r .status) == pending ]]
      # L35: stop a supervised fixture after its actual start. No model, no
      # independent charge until the meter reports; replay cannot restart it.
      board | jq -e '.[0] | .status=="queued" and .held_usd=="0" and .settled_usd==null' >/dev/null
      [[ $(rc as peer cancel-investigation chat "$key") == 10 && $(rc as captain cancel-investigation copy "$key") == 10 ]]
      [[ $(rc as captain cancel-investigation chat "$id") == 10 ]]
      adm -c "insert into lung.allowance_ledger(tenant_id,allowance_id,version,entry_kind,unit,amount)
        select md5('tenant')::uuid,'shared',max(version)+1,'topup','money(USD)',2000000000000 from lung.allowance_ledger where allowance_id='shared';
        insert into lung_engagement.launches values('$id','$(rolename specialist)'::regrole::oid,now()+interval '1 minute',10,250,25,500);
        insert into lung_engagement.funding values('$id','shared',125000000000,'$(rolename meter)'::regrole::oid)" >/dev/null
      cat >"$T/interrupt" <<SH
#!/bin/sh
trap 'touch "$T/stopped"; exit 1' TERM
touch '$T/started'
for i in \$(seq 300); do sleep .05; done
exit 1
SH
      chmod +x "$T/interrupt"
      supervise_request() { env -i PATH="$PATH" HOME="$T" LUNG_POOL_HOST="$SH" LUNG_POOL_PORT="$SP" LUNG_POOL_DB="$DB" \
        LUNG_POOL_USER="$(rolename specialist)" PGPASSFILE="$T/pgpass" LUNG_FINDING_RUNNER="$T/interrupt" timeout 35 "$dispatch" finding "$id"; }
      local pid stopped=0
      supervise_request 2>"$T/interrupt-log" & pid=$!
      for i in {1..150}; do [[ ! -e $T/started ]] || break; sleep .05; done
      [[ -e $T/started ]]
      board | jq -e '.[0] | .status=="leased" and .lease_host!=null and .held_usd=="0.125" and .settled_usd==null' >/dev/null
      as captain cancel-investigation chat "$key"
      as captain cancel-investigation chat "$key"
      wait "$pid" || stopped=$?
      [[ $stopped == 3 && -e $T/stopped && $(rc supervise_request) == 10 ]]
      board | jq -e '.[0] | .status=="cancelled" and .lease_host==null and .held_usd=="0.125" and .settled_usd==null' >/dev/null
      [[ $(raw meter -c "select lung_engagement.settle_finding('$id','interrupt-receipt',10000000000)") == t ]]
      board | jq -e '.[0] | .status=="cancelled" and .held_usd=="0" and .settled_usd=="0.01"' >/dev/null
      key=$(adm -c "select md5('expired')::uuid")
      id=$(request captain <<<"$source" | jq -er .item)
      adm -c "insert into lung_engagement.finding_approvals(item_id,expires_at) values('$id',now()-interval '1 second')" >/dev/null
      [[ $(request captain <<<"$source" | jq -r .status) == approval_expired ]]
      [[ $(adm -c "select count(*) from lung.items where item_id='$id'") == 0 ]]
      key=$(adm -c "select md5('withdrawn')::uuid")
      id=$(request captain <<<"$source" | jq -er .item)
      adm -c "insert into lung_engagement.finding_approvals(item_id,expires_at) values('$id',now()+interval '1 hour');
        insert into lung_engagement.captain_withdrawals(session_id) values('chat')" >/dev/null
      [[ $(rc request captain <<<"$source") == 10 ]]
      [[ $(adm -c "select count(*) from lung.items where item_id='$id'") == 0 ]]
    )

    # L33: a chat selector, even one with a matching actor, is not a grant.
    captain_roster() (
      set -eo pipefail
      jq -er '.operations[].sql.up' "$HERE"/migrations/{0012_identities_profiles,0027_chat_sessions,0068_captain_roster}.json |
        AU=${OWN:-$AU} adm -f - >/dev/null
      jq -er '.operations[].sql.up' "$HERE"/migrations/{0074_finding_requests,0076_investigations}.json | AU=${OWN:-$AU} adm -f - >/dev/null
      adm -c "grant execute on function lung_engagement.investigations(text),lung_engagement.cancel_investigation(text,uuid) to $group" >/dev/null
      adm -c "grant execute on function lung_engagement.specialists(text), lung_engagement.request_finding(text,uuid,text,bigint,jsonb) to $group" >/dev/null
      adm >/dev/null <<'SQL'
        insert into lung.chat_sessions(session_id,tenant_id,principal_id,project)
          select k,md5('tenant')::uuid,md5('actor')::uuid,'right' from unnest(array['chat','copy']) k;
        insert into lung_engagement.captain_sessions values('chat',md5('eng')::uuid);
        insert into lung.agent_profiles(profile_id,tenant_id,scope_type,scope_id,profile_name,default_class,read_only,tool_set,orientation_tpl)
          select md5(k)::uuid,md5(case when k='foreign' then 'else' else 'tenant' end)::uuid,'project',
            md5(case when k='other' then 'sibling' else 'right' end)::uuid,k,
            case when k='missing' then 'unrouted' else 'review' end,k<>'writer',
            case when k='extra' then array['recall','report_findings','shell'] else array['recall','report_findings'] end,'private fixture'
          from unnest(array['audit','other','writer','missing','foreign','extra']) k;
SQL
      [[ $(rc as peer specialists chat) == 10 && $(rc as captain specialists copy) == 10 ]]
      [[ $(rc as captain specialists chat sibling) == 2 ]]
      as captain specialists chat | jq -e '.=={"project":"right","specialists":[{"name":"audit","class":"review","version":1}]}' >/dev/null
      adm -c "update lung.chat_sessions set project='sibling' where session_id='chat'" >/dev/null
      [[ $(rc as captain specialists chat) == 10 ]]
      adm -c "update lung.chat_sessions set project='right'; update lung.agent_profiles set read_only=false where profile_name='audit'" >/dev/null
      as captain specialists chat | jq -e '.specialists==[]' >/dev/null
      adm -c "update lung.agent_profiles set read_only=true where profile_name='audit'" >/dev/null
      finding_request
      [[ $(rc as captain investigations chat) == 10 && $(rc as captain specialists chat) == 10 ]]
    )
    captain_roster
    chk 'L33–35 session roster, approval, replay, active cancellation and settlement' "$?" 0

    # L36. One enrolled chat, four fresh requests. The Captain never gets
    # the grant issuer, supervisor, meter or general queue credentials.
    rehearse() (
      set -eo pipefail
      cd "$HERE/.."; source scripts/mock-serve.sh
      local scenario=$1 dir="$T/pilot-$1" rev key id draft project profile version pid broker model server srv status=0 window=262144
      if [[ $scenario == oversized ]]; then window=32768; fi
      local dispatch="$PWD/.lake/build/bin/lung-dispatch"
      mkdir "$dir"
      trap 'for p in "${server:-}" "${srv:-}"; do if [[ -n $p ]]; then kill "$p" 2>/dev/null || :; wait "$p" || :; fi; done' EXIT
      trap 'echo "L36 $scenario: failed at line $LINENO" >&2; if [[ -e $dir/events ]]; then paste -sd, "$dir/events" >&2; fi' ERR
      rev=$(git rev-parse HEAD)
      project=$(adm -c "select md5('right')::uuid")
      key=$(adm -c "select md5('pilot-$scenario')::uuid")
      read -r profile version < <(as captain specialists pilot | jq -er '.specialists[] | select(.name=="audit") | "\(.name) \(.version)"')
      local files=(impl/Lung/{DispatchFinding,WorkMain}.lean spec/LungSpec/{FindingBroker,DispatchFinding,ProviderResolve}.lean cloud/broker/src/index.ts)
      "$dispatch" finding-source "$rev" "${files[@]}" >"$dir/source" <<<'Trace credential delivery to a finding reviewer. Cite path and lines. Distinguish the ordinary worker from the reviewer.'
      propose() { as captain request-finding pilot "$key" "$profile" "$version" <"$dir/source"; }
      observe() { as captain investigations pilot | jq -ec --arg k "$key" '.[]|select(.request==$k)'; }
      draft=$(propose)
      id=$(jq -er 'select(.status=="awaiting_approval")|.item' <<<"$draft")
      adm -c "insert into lung_engagement.finding_approvals(item_id,expires_at) values('$id',now()+interval '2 minutes')" >/dev/null
      propose | jq -e '.status=="submitted"' >/dev/null
      adm -c "insert into lung_engagement.launches values('$id','$(rolename specialist)'::regrole::oid,now()+interval '1 minute',10,250,25,500);
        insert into lung_engagement.funding values('$id','shared',125000000000,'$(rolename meter)'::regrole::oid)" >/dev/null
      openssl req -x509 -newkey rsa:2048 -nodes -days 1 -subj /CN=localhost -addext subjectAltName=IP:127.0.0.1 -keyout "$dir/tls-key" -out "$dir/cert" 2>/dev/null
      MOCK_BODIES="$dir/wire" mock_serve '{"cost":0.001,"replies":[{"tool_calls":[{"name":"report_findings","arguments":{"findings":[{"declaration":"spec/LungSpec/FindingBroker.lean:40","severity":"note","why":"Scripted delivery witness, not a source audit."}]}}]}]}'
      env -i PATH="$PATH" node --experimental-strip-types pool/finding-fixture.mjs "$dir" "$project" "$id" "$port" "$scenario" & server=$!
      for i in {1..150}; do [[ ! -s $dir/ports ]] || break; sleep .05; done
      read -r broker model <"$dir/ports"
      [[ $broker =~ ^[0-9]+$ && $model =~ ^[0-9]+$ ]]
      # No commercial inference: this trusted fixture redirects only the
      # model transport. It neither selects nor synthesizes the credential.
      cat >"$dir/runner" <<SH
#!/bin/sh
set -eu
[ -z "\${LUNG_API_KEY:-}\${OPENROUTER_API_KEY:-}\${PGPASSFILE:-}\${LUNG_FINDING_BROKER_TOKEN:-}" ]
echo runner >>'$dir/events'
[ "\$(stat -c %a "\$LUNG_CREDENTIAL_FILE")" = 600 ]
[ "\$LUNG_BASE_URL" = https://openrouter.ai/api/v1 ]
echo ready >>'$dir/events'
export LUNG_BASE_URL=http://127.0.0.1:$model/v1 LUNG_WINDOW=$window LUNG_CALLS_PER_HOUR=1000
exec '$PWD/.lake/build/bin/lung-agent' "\$@"
SH
      chmod +x "$dir/runner"
      run_pilot() { env -i PATH="$PATH" HOME="$dir" LUNG_POOL_HOST="$SH" LUNG_POOL_PORT="$SP" LUNG_POOL_DB="$DB" \
        LUNG_POOL_USER="$(rolename specialist)" PGPASSFILE="$T/pgpass" LUNG_FINDING_RUNNER="$dir/runner" \
        SSL_CERT_FILE="$dir/cert" LUNG_FINDING_BROKER_PROJECT="$project" LUNG_FINDING_BROKER_TOKEN=synthetic-supervisor \
        LUNG_FINDING_BROKER_URL="https://127.0.0.1:$broker" timeout 40 "$dispatch" finding "$id"; }
      if [[ $scenario == oversized ]]; then
        run_pilot 2>"$dir/log" || status=$?
        [[ $status == 3 && ! -e $dir/wire/1.json && $(paste -sd, "$dir/events") == mint,runner,ready,revoked ]]
        observe | jq -e '.status!="finding_reported" and .held_usd=="0.125" and .settled_usd==null' >/dev/null
        return
      fi
      run_pilot 2>"$dir/log" & pid=$!
      for i in {1..300}; do grep -qx authorized "$dir/events" 2>/dev/null && break; kill -0 "$pid" 2>/dev/null || break; sleep .05; done
      grep -qx authorized "$dir/events"
      observe | jq -e '.status=="leased" and .held_usd=="0.125"' >/dev/null
      if [[ $scenario == cancel ]]; then as captain cancel-investigation pilot "$key"; else kill -USR2 "$server"; fi
      wait "$pid" || status=$?
      [[ $(rc run_pilot) == 10 ]]
      local events=mint,runner,ready,authorized,revoked
      if [[ $scenario == lost ]]; then events+=,ack_lost; fi
      [[ $(paste -sd, "$dir/events") == "$events" ]]
      if [[ $scenario == cancel ]]; then
        [[ $status == 3 && ! -e $dir/wire/1.json ]]
        observe | jq -e '.status=="cancelled" and .held_usd=="0.125" and .settled_usd==null' >/dev/null
        return
      fi
      [[ $scenario:$status == normal:0 || $scenario:$status == lost:3 ]]
      jq -e --slurpfile src "$dir/source" '.model=="mock-right" and any(..|strings; (try fromjson catch null)==$src[0])' "$dir/wire/1.json" >/dev/null
      for path in "${files[@]}"; do
        cmp <(git show "$rev:$path") <(jq -jr --arg p "$path" '.intent|fromjson|.sources[]|select(.path==$p)|.text' "$dir/source")
      done
      # New queue processes recover using only the session and request ID.
      unset draft id
      local recovered
      recovered=$(observe)
      id=$(jq -er 'select(.status=="finding_reported" and .held_usd=="0.125")|.item' <<<"$recovered")
      as captain assignment-result "$(jq -r .engagement <<<"$recovered")" "$id" | jq -e --arg rev "$rev" '.status=="finding" and .revision==$rev and (.findings|length)==1' >/dev/null
      if [[ $scenario == normal ]]; then
        [[ $(raw meter -c "select lung_engagement.settle_finding('$id','pilot-receipt',1000000000)") == t ]]
        observe | jq -e '.held_usd=="0" and .settled_usd=="0.001"' >/dev/null
      fi
    )
    adm -c "insert into lung.chat_sessions(session_id,tenant_id,principal_id,project) values('pilot',md5('tenant')::uuid,md5('actor')::uuid,'right');
      insert into lung_engagement.captain_sessions values('pilot',md5('eng')::uuid);
      update lung.project_providers set provider_kind='openrouter',adapter=jsonb_build_object('base_url','https://openrouter.ai/api/v1'),version=version+1 where project_id=md5('right')::uuid" >/dev/null || exit 2
    for scenario in normal cancel lost oversized; do
      rehearse "$scenario"
      chk "L36 source to TLS broker, reviewer, recovery and revocation: $scenario" "$?" 0
    done
  else
    echo 'SKIP L30 (needs disposable container, native queue, agent and dispatcher)'; skip=$((skip+1))
  fi
fi
echo "conformance: $ok passed, $bad failed, $skip skipped ($(basename "$LUNG_Q"))"
[ "$bad" = 0 ] && [ "$ok" -gt 0 ]
