#!/usr/bin/env bash
# Tier 1: the psql wrapper of the fleet work queue (pool/lung-q) WITHOUT a database: its exit contract, that values reach the SQL only as psql variables (never spliced into the text),
# that an unreachable database is exit 3 with one loud line, and that the SQL layer and its grants name the same six functions. The port laws against a REAL Postgres are pool/conformance.sh (Tier 2, chef).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
fail() { echo "tier1: pool-q: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
Q=pool/lung-q
bash -n "$Q" pool/conformance.sh pool/lung-q-git pool/git/queue-git pool/inbox pool/enqueue pool/claim pool/repo-cache pool/task && python3 -c "compile(open('pool/git/fold').read(), 'fold', 'exec')" && ran_case || fail "a pool script does not parse"
# a stand-in client: records its arguments and the SQL it was given, answers from $STUB_ANSWER, exits $STUB_RC
cat > "$T/psql" <<'STUB'
#!/usr/bin/env bash
printf '%s\n' "$@" > "$STUB_DIR/args"; cat > "$STUB_DIR/sql"; [ -z "${STUB_ERR:-}" ] || echo "$STUB_ERR" >&2; [ -z "${STUB_ANSWER:-}" ] || echo "$STUB_ANSWER"; exit "${STUB_RC:-0}"
STUB
chmod +x "$T/psql"
q() { STUB_DIR=$T LUNG_HOME=$T/home LUNG_POOL_PSQL="$T/psql" PGUSER= LUNG_POOL_USER=h_x "$Q" "$@"; }
rc() { local r=0; "$@" >/dev/null 2>&1 || r=$?; echo "$r"; }
evil="x'; drop table lung.sent; --"
STUB_ANSWER=7 q send pool "$evil" '{"a":1}' 3 >/dev/null
grep -qx "id=$evil" "$T/args" && ! grep -q 'drop table' "$T/sql" && grep -q "lung.send(:'q', :'id'" "$T/sql" && ran_case || fail "a value was spliced into the SQL instead of passed as a psql variable"
[ "$(STUB_ANSWER=7 q send pool a)" = 7 ] && ran_case || fail "send does not print the msg id"
[ "$(rc q send pool a)" = 10 ] && ran_case || fail "send of an id sent before (empty answer) is not exit 10"
[ "$(STUB_ANSWER='{"msg_id":1,"gen":1,"body":{}}' q claim pool a 60 | jq -r .gen)" = 1 ] && ran_case || fail "claim does not print the claim"
[ "$(rc q claim pool a 60)" = 10 ] && ran_case || fail "an empty claim is not exit 10"
q claim pool - 60 >/dev/null 2>&1 || true; grep -qx 'id=' "$T/args" && ran_case || fail "claim with - is not the head claim (empty id)"
[ "$(STUB_ANSWER=t rc q renew pool 1 1 60)" = 0 ] && [ "$(STUB_ANSWER=f rc q renew pool 1 1 60)" = 10 ] && ran_case || fail "renew: true is 0, false is 10"
[ "$(STUB_ANSWER=t rc q finish pool 1 1 '{"outcome":"done"}')" = 0 ] && [ "$(STUB_ANSWER=f rc q finish pool 1 1 '{}')" = 10 ] && ran_case || fail "finish: true is 0, false is 10"
[ "$(rc q)" = 2 ] && [ "$(rc q send pool)" = 2 ] && [ "$(rc q claim pool a)" = 2 ] && ran_case || fail "usage errors are not exit 2"
[ "$(STUB_RC=3 STUB_ERR='ERROR:  permission denied for function cancel' rc q cancel pool a)" = 2 ] && ran_case || fail "a refusal by the database is not exit 2"
[ "$(STUB_RC=2 STUB_ERR='psql: error: connection to server at "h" (1.2.3.4), port 5432 failed: Connection refused' rc q ping)" = 3 ] && ran_case || fail "an unreachable database is not exit 3"
msg=$(STUB_RC=2 STUB_ERR='psql: error: connection to server at "h" (1.2.3.4), port 5432 failed: Connection refused' q ping 2>&1 >/dev/null || true)
grep -q 'queue unreachable' <<<"$msg" && [ "$(wc -l <<<"$msg")" = 1 ] && ran_case || fail "the unreachable line is not one loud line: $msg"
[ "$(LUNG_HOME=$T/home LUNG_POOL_HOST= PGHOST= rc "$Q" ping)" = 2 ] && ran_case || fail "no configured host must be exit 2, never a guess"
printf 'LUNG_POOL_HOST=from-env-file\n' > "$T/pool.env"
[ "$(PGPASSWORD=x LUNG_HOME=$T LUNG_POOL_HOST= PGHOST= LUNG_POOL_PORT=1 PGCONNECT_TIMEOUT=2 rc "$Q" ping)" = 3 ] && ran_case || fail "the host from \$LUNG_HOME/pool.env was not used (exit 3 = a connection was tried)"
# the inbox is the port under another name: its verbs are send/claim-the-head/finish/snapshot/open/close on inbox_<instance>
L=$T/lq; printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$@" | paste -sd" "\n' > "$L"; chmod +x "$L"
[ "$(LUNG_Q=$L pool/inbox send cookie_3 m1 hello)" = 'send inbox_cookie_3 m1 {"kind":"steer","text":"hello"}' ] && [ "$(LUNG_Q=$L pool/inbox take cookie_3)" = 'claim inbox_cookie_3 - 120' ] && [ "$(LUNG_Q=$L pool/inbox ack cookie_3 5 2)" = 'finish inbox_cookie_3 5 2 {"outcome":"acked"}' ] && ran_case || fail "the inbox does not map onto the port verbs"
[ "$(rc pool/inbox send 'Bad Name' m1 x)" = 2 ] && ran_case || fail "an instance name outside [a-z0-9_] is accepted"
# the SQL layer and its grants name the same six functions; the admin ones are not granted to a host
six="send claim renew finish snapshot outcomes"
for f in $six; do grep -qE "create (or replace )?function lung\.$f\(" pool/sql/lung.sql && grep -q "lung\.$f(" pool/sql/grants.sql || fail "function $f is not both defined and granted"; done
ran_case
host_line=$(sed -n '/^-- the six/,/to :"host_grp";/p' pool/sql/grants.sql)
! grep -qE 'lung\.(cancel|release|open_queue|close_queue)' <<<"$host_line" && ran_case || fail "an admin function is granted to the host group"
# the git store can be frozen: after `freeze` an append is refused (exit 4) and read still works (a local bare remote, no key, no network)
git init -q --bare "$T/r.git"; G() { LUNG_QUEUE_REMOTE=$T/r.git LUNG_QUEUE_BRANCH=qq LUNG_HOME=$T/gh LUNG_HOST=h pool/git/queue-git "$@"; }
G init >/dev/null && G append enqueue i1 '{}' && [ "$(G read | wc -l | tr -d ' ')" = 1 ] && ran_case || fail "the git store does not append before the freeze"
G freeze "test" >/dev/null && [ "$(rc G append enqueue i2 '{}')" = 4 ] && [ "$(G read | wc -l | tr -d ' ')" = 1 ] && ran_case || fail "a frozen git queue took an append, or stopped reading"
ran_done test_pool_q
echo "tier1: pool-q: the psql wrapper keeps its exit contract, passes values as variables and fails loud when the database is away: ok"
