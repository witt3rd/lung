#!/usr/bin/env bash
# pool/conformance.sh: the PORT LAWS of the fleet work queue and inbox, run against a REAL Postgres + pgmq (no mocks), through the port's own verbs (pool/lung-q).
# Tier 2 on chef (scripts/tier2.sh step pool-conformance), and by hand. NOT Tier 1: it needs docker and a 700 MB image.
#   pool/conformance.sh [--keep-image]
# It creates its own throwaway database, roles and (when no server is named) its own labelled docker container, and destroys exactly those in its own trap, by name:
#   no LUNGQ_SERVER_HOST  ->  ONE container `lungq-conf-<pid>` (label com.lung.pool-conformance=1, a named volume of its own, a random password in a 0600 file, no published port),
#                              removed at the end with its volume, and the image only if this run pulled it. Needs docker.
#   LUNGQ_SERVER_HOST=... ->  that server (LUNGQ_SERVER_PORT 5432, LUNGQ_ADMIN_USER, password in LUNGQ_ADMIN_PASSWORD: a role that may create databases and roles, e.g. from Doppler):
#                              a database `lungq_<tag>` and roles `*_<tag>` are created in it and dropped at the end. Nothing else on that server is touched.
# Laws are tagged by the capability they need; an implementation without it does not run them (printed as SKIP, never as PASS): lease (the visibility timeout), privileges (database roles), restart (a server this run owns).
# Output: PASS or FAIL per law, then `conformance: N passed, M failed, K skipped`. Exit 0 only if nothing failed and something ran. Credentials are never printed.
export LC_ALL=C
set -uo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
IMG=${LUNGQ_IMAGE:-$(cat "$HERE/PGIMAGE")}
LABEL=com.lung.pool-conformance=1
TAG=lt$(openssl rand -hex 3); ID=lungq-conf-$$; DB=lungq_$TAG
T=$(mktemp -d "${TMPDIR:-/tmp}/lungq-conf.XXXXXX"); chmod 700 "$T"
had_image=; docker image inspect "$IMG" >/dev/null 2>&1 && had_image=1
own=; roles=(); dbmade=
say() { echo "## $*"; }
cleanup() {
  trap - EXIT INT TERM HUP
  if [ -n "$own" ]; then
    docker rm -f -v "$ID" >/dev/null 2>&1; docker volume rm "$ID-data" >/dev/null 2>&1
    [ -n "$had_image" ] || [ -n "${KEEP_IMAGE:-}" ] || docker rmi "$IMG" >/dev/null 2>&1
    say "cleanup: container $ID, its volume and $([ -n "$had_image" ] && echo 'no image (it was there before)' || echo 'the pulled image') destroyed; labelled containers left: $(docker ps -a --filter "label=$LABEL" --format '{{.Names}}' | wc -l)"
  elif [ -n "$dbmade" ]; then
    ADB=postgres adm -c "drop database if exists $DB with (force)" >/dev/null 2>&1
    for r in "${roles[@]}"; do ADB=postgres adm -c "drop role if exists $r" >/dev/null 2>&1; done
    say "cleanup: database $DB and ${#roles[@]} roles dropped from $LUNGQ_SERVER_HOST"
  fi
  rm -rf -- "$T"
}
trap cleanup EXIT; trap 'exit 143' INT TERM HUP
[ "${1:-}" != --keep-image ] || KEEP_IMAGE=1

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
adm -c 'create extension pgmq' >/dev/null || exit 2
adm -f "$HERE/sql/lung.sql" >/dev/null || exit 2
adm -v host_grp=$GH -v door_grp=$GD -v admin_grp=$GA -v view_grp=$GV -f "$HERE/sql/grants.sql" >/dev/null || exit 2
roles=("$GH" "$GD" "$GA" "$GV")
mkrole() { local r=h_$TAG$1 p; p=$(openssl rand -hex 12); roles+=("$r"); echo "*:*:*:$r:$p" >> "$T/pgpass"; printf "create role %s login password '%s' in role %s;" "$r" "$p" "$2" | adm -f - >/dev/null || exit 2; }
for h in a b c; do mkrole $h "$GH"; done; mkrole door "$GD"; mkrole adm "$GA"
adm -c "select pgmq.create('pool'); select pgmq.create('inbox_t')" >/dev/null || exit 2
# the port: LUNG_Q is the implementation under test; `as NAME verb args` = that host, `adm_q` = the admin role
LUNG_Q=${LUNG_Q:-$HERE/lung-q}
as() { local n=$1; shift; LUNG_HOME=$T LUNG_POOL_HOST=$SH LUNG_POOL_PORT=$SP LUNG_POOL_DB=$DB LUNG_POOL_USER=h_$TAG$n PGPASSFILE=$T/pgpass "$LUNG_Q" "$@"; }
rc() { "$@" >/dev/null 2>&1; echo $?; }
raw() { local n=$1; shift; PGPASSFILE=$T/pgpass psql -X -qtA -h "$SH" -p "$SP" -U h_$TAG$n -d "$DB" "$@" 2>&1; }
ok=0; bad=0; skip=0
chk() { if [ "$2" = "$3" ]; then echo "PASS $1"; ok=$((ok+1)); else echo "FAIL $1: got '$2' want '$3'"; bad=$((bad+1)); fi; }
CAPS="lease privileges"; [ -z "$own" ] || CAPS="$CAPS restart"
need() { case " $CAPS " in *" $1 "*) return 0;; esac; echo "SKIP $2 (needs $1)"; skip=$((skip+1)); return 1; }
jq_() { jq -r "$@"; }
say "implementation under test: $LUNG_Q; server $(adm -c 'show server_version'), pgmq $(adm -c "select extversion from pg_extension where extname='pgmq'"); database $DB"

# ---- L1-L2 send
chk "L1 send: the first send of an id returns its msg id" "$(as door send pool i1 '{"retries":1}')" 1
chk "L1 send: the same id again is refused (exit 10), also from another host" "$(rc as door send pool i1 '{}'),$(rc as a send pool i1 '{}')" "10,10"
chk "L2 the sender is the login role, not a field the sender wrote: a body claiming another origin keeps the real one" "$(as door send pool i2 '{"from":"mallory","retries":1}' >/dev/null; adm -c "select sender from lung.sent where id='i2'"),$(adm -c "select headers->>'from' from pgmq.q_pool where message->>'id'='i2'")" "h_${TAG}door,${TAG}door"
# ---- L3-L4 claim
c=$(as a claim pool i1 60); chk "L3 claim by id: a winner, delivery number 1, the body carries the id" "$(jq_ '.gen,.body.id' <<<"$c" | paste -sd,)" "1,i1"
chk "L3 a live claim blocks every other host (exit 10)" "$(rc as b claim pool i1 60),$(rc as c claim pool i1 60)" "10,10"
chk "L3 the snapshot names the holder and says not claimable" "$(as b snapshot pool | jq -r 'select(.body.id=="i1") | .host+"/"+(.visible|tostring)')" "${TAG}a/false"
as door send pool i3 '{}' >/dev/null; as door send pool i4 '{}' >/dev/null
chk "L4 claim by id gives THAT item, not the head (i2 and i3 are older than i4)" "$(as b claim pool i4 60 | jq -r .body.id)" i4
chk "L4 the older items are untouched: the head claim gives the oldest visible (i2)" "$(as b claim pool - 60 | jq -r .body.id)" i2
# ---- L5-L8 lease, fence, finish
if need lease "L5-L8 expiry, takeover, fencing"; then
  as door send pool lz '{"retries":3}' >/dev/null; as a claim pool lz 2 >/dev/null; sleep 2.5
  t=$(as b claim pool lz 60); chk "L5 after the lease ends another host takes it, with delivery number 2 (no reaper, no administrator ran)" "$(jq -r .gen <<<"$t")" 2
  chk "L5 the snapshot now names the new holder" "$(as c snapshot pool | jq -r 'select(.body.id=="lz") | .host')" "${TAG}b"
  mz=$(jq -r .msg_id <<<"$t")
  chk "L6 the zombie (delivery 1) cannot renew or finish" "$(rc as a renew pool "$mz" 1 60),$(rc as a finish pool "$mz" 1 '{"outcome":"done"}')" "10,10"
  chk "L6 the live holder renews; a wrong number is refused; another host with the right number is refused" "$(rc as b renew pool "$mz" 2 60),$(rc as b renew pool "$mz" 9 60),$(rc as c renew pool "$mz" 2 60)" "0,10,10"
  chk "L7 another host cannot finish a message it does not hold, even with the right number" "$(rc as c finish pool "$mz" 2 '{"outcome":"done"}')" 10
  chk "L7 the holder finishes; a retry after a lost reply is accepted again" "$(rc as b finish pool "$mz" 2 '{"outcome":"done","sha":"abc"}'),$(rc as b finish pool "$mz" 2 '{"outcome":"done","sha":"abc"}')" "0,0"
  chk "L8 one outcome row, by the holder, delivery 2; the item is gone from the snapshot; its id can never be sent again" "$(as c outcomes pool | jq -r 'select(.body.sha=="abc") | .host+(.gen|tostring)'),$(as c snapshot pool | jq -r 'select(.body.id=="lz")' | wc -l),$(rc as door send pool lz '{}')" "${TAG}b2,0,10"
  as door send pool rn '{}' >/dev/null; r1=$(as a claim pool rn 2 | jq -r .msg_id); sleep 1.5
  chk "L5 a renewal that arrives before expiry keeps the item, and one after expiry but before anyone took it still succeeds" "$(rc as a renew pool "$r1" 1 2),$(sleep 2.5; rc as a renew pool "$r1" 1 30)" "0,0"
  as door send pool dl '{}' 2 >/dev/null
  chk "L9 delay hides an item until due" "$(rc as a claim pool dl 30),$(sleep 2.3; rc as a claim pool dl 30)" "10,0"
  as door send pool ex '{"retries":1}' >/dev/null; as a claim pool ex 1 >/dev/null; sleep 1.3; as b claim pool ex 1 >/dev/null; sleep 1.3
  chk "L10 an item delivered retries+1 times is exhausted: the snapshot says so, nobody can claim it, and nothing was written" "$(as c snapshot pool | jq -r 'select(.body.id=="ex") | .gen,.exhausted' | paste -sd,),$(rc as c claim pool ex 30),$(as c outcomes pool | jq -r 'select(.body.outcome=="exhausted")' | wc -l)" "2,true,10,0"
  # a killed holder: the process that claimed is SIGKILLed; the next host gets the item about when the lease ends
  as door send pool kl '{"retries":3}' >/dev/null
  ( as a claim pool kl 4 >/dev/null; exec sleep 600 ) & kp=$!; sleep 1; tk=$(date +%s.%N); kill -KILL "$kp" 2>/dev/null; wait "$kp" 2>/dev/null
  got=; while [ -z "$got" ] && [ "$(awk -v a="$tk" -v b="$(date +%s.%N)" 'BEGIN{print (b-a<10)}')" = 1 ]; do got=$(as b claim pool kl 30 2>/dev/null | jq -r .gen); [ -n "$got" ] || sleep 0.2; done
  el=$(awk -v a="$tk" -v b="$(date +%s.%N)" 'BEGIN{printf "%.1f", b-a}')
  chk "L11 a holder killed with SIGKILL (lease 4 s): another host has the item at delivery 2, ${el} s after the kill (within the lease)" "$got,$(awk -v e="$el" 'BEGIN{print (e>=1.5 && e<=5.5)}')" "2,1"
fi
# ---- L12 races
as door send pool hot '{}' >/dev/null; wins=0
for round in 1 2 3; do
  as door send pool hot$round '{}' >/dev/null; rm -f "$T"/race.*
  for i in $(seq 16); do ( as $(echo a b c | cut -d' ' -f$((i%3+1))) claim pool hot$round 30 >/dev/null 2>&1; echo $? > "$T/race.$i" ) & done; wait
  [ "$(grep -lx 0 "$T"/race.* | wc -l)" = 1 ] && wins=$((wins+1))
done
chk "L12 sixteen hosts claim one item at once: exactly one winner, 3 rounds of 3" "$wins" 3
for i in $(seq 16); do as door send pool d$i '{}' >/dev/null; done; rm -f "$T"/race.*
for i in $(seq 16); do ( as $(echo a b c | cut -d' ' -f$((i%3+1))) claim pool d$i 30 >/dev/null 2>&1; echo $? > "$T/race.$i" ) & done; wait
chk "L12 sixteen hosts claim sixteen different items at once: sixteen winners (no needless loser)" "$(grep -lx 0 "$T"/race.* | wc -l)" 16
# ---- L13 inbox: send order, one lease each
for m in a b c; do as door send inbox_t "m$m" "{\"say\":\"$m\"}" >/dev/null; done
chk "L13 an inbox is a queue read in send order, one lease each" "$(for _ in 1 2 3; do as a claim inbox_t - 60 | jq -r .body.say; done | paste -sd,),$(rc as b claim inbox_t - 60)" "a,b,c,10"
# ---- L14 admin: withdraw an item; queue management
as door send pool cx '{}' >/dev/null; hold=$(as a claim pool cx 60); mh=$(jq -r .msg_id <<<"$hold")
if need privileges "L14 only the admin withdraws an item or manages queues"; then
  chk "L14 a host cannot cancel, release, open or close (refused, exit 2)" "$(rc as a cancel pool cx),$(rc as a release pool 1),$(rc as a open inbox_zz),$(rc as a close inbox_t)" "2,2,2,2"
  chk "L14 the admin withdraws an item that is held; the holder's finish is then refused; the outcome says cancelled" "$(rc as adm cancel pool cx),$(rc as a finish pool "$mh" 1 '{"outcome":"done"}'),$(as a outcomes pool | jq -r 'select(.body.outcome=="cancelled") | .host')" "0,10,${TAG}adm"
  chk "L14 the admin forces a lease back (one administrative verb); the next claim has delivery number 2" "$(as door send pool fr '{}' >/dev/null; m=$(as a claim pool fr 600 | jq -r .msg_id); as adm release pool "$m" >/dev/null; as b claim pool fr 30 | jq -r .gen)" 2
  chk "L14 open an inbox; it takes sends; close refuses while it holds a message and succeeds when empty" "$(rc as adm open inbox_zz),$(rc as door send inbox_zz z1 '{}'),$(rc as adm close inbox_zz),$(as adm claim inbox_zz - 5 >/dev/null; m=$(as adm snapshot inbox_zz | jq -r .msg_id); as adm finish inbox_zz "$m" 1 '{"outcome":"done"}' >/dev/null; rc as adm close inbox_zz)" "0,0,10,0"
  chk "L14 an unknown queue is an error, and a queue name outside the allowed shapes cannot be opened" "$(rc as a claim nosuch - 5),$(rc as adm open 'bad;drop')" "2,2"
  # ---- L15 privileges: a host's whole interface is the six functions
  chk "L15 a host role cannot read lung's tables, pgmq's tables or call pgmq directly" "$(raw a -c 'select 1 from lung.sent' | grep -c 'permission denied'),$(raw a -c 'select 1 from pgmq.q_pool' | grep -c 'permission denied'),$(raw a -c "select pgmq.read('pool',1,1)" | grep -c 'permission denied'),$(raw a -c "select pgmq.delete('pool',1)" | grep -c 'permission denied')" "1,1,1,1"
  chk "L15 the producer role can send and nothing else" "$(rc as door send pool pd1 '{}'),$(rc as door claim pool pd1 5),$(rc as door snapshot pool)" "0,2,2"
  chk "L15 the host role cannot call the admin functions or the helper that names the caller" "$(raw a -c "select lung.cancel('pool','x')" | grep -c 'permission denied'),$(raw a -c 'select lung.host()' | grep -c 'permission denied')" "1,1"
fi
# ---- L16 the database goes away: fail-stop and loud, then everything is as it was
r=$(LUNG_HOME=$T LUNG_POOL_HOST=$SH LUNG_POOL_PORT=1 LUNG_POOL_USER=h_${TAG}a PGPASSFILE=$T/pgpass PGCONNECT_TIMEOUT=2 "$LUNG_Q" claim pool x 5 2>&1 >/dev/null; echo "rc=$?")
chk "L16 an unreachable database: exit 3 and one line saying so (nothing started, no local spool)" "$(grep -c 'queue unreachable' <<<"$r"),$(sed -n 's/^rc=//p' <<<"$r")" "1,3"
if need restart "L17 durability across a server restart"; then
  as door send pool dur1 '{}' >/dev/null; as door send pool dur2 '{}' >/dev/null; as a claim pool dur2 600 >/dev/null
  docker restart -t 5 "$ID" >/dev/null 2>&1; for _ in $(seq 120); do adm -c 'select 1' >/dev/null 2>&1 && break; sleep 0.5; done
  chk "L17 after a restart the pending item is claimable, the held one is still held (its lease survived), and the outcomes are intact" "$(rc as b claim pool dur1 30),$(rc as b claim pool dur2 30),$(as b outcomes pool | wc -l | tr -d ' ')" "0,10,$(adm -c "select count(*) from lung.outcome where q='pool'")"
fi
echo "conformance: $ok passed, $bad failed, $skip skipped (implementation: $(basename "$LUNG_Q"))"
[ "$bad" = 0 ] && [ "$ok" -gt 0 ]
