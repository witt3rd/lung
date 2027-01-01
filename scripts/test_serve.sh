#!/usr/bin/env bash
# Offline test of `lung-serve` (decision 0043 slice 5): a pool host's tick as one program. The product binary at its process boundary, with a fake `psql` (the store: it logs every
# query and answers the snapshot, the claim, the renewals and the finish) and a fake `lung-work` (the worker: run writes the typed report where the supervisor named it, reap logs the id it
# was asked to reap). What it pins: an empty pool claims nothing; an item is claimed BY ID, its run record made, its worker started with the claim and the report file, the item finished once
# from the typed report (the summary names the outcome and the landed sha); a worker that reports nothing finishes nothing; a run record whose worker is dead is reaped and a live one left alone;
# an off host reads no queue; a bad command line exits 2.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
D=$PWD/.lake/build/bin/lung-serve
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: serve: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home/runs" "$T/kept" "$T/tmp"
body='{"id":"item9","deps":[],"keys":[],"class":"impl","needs":["lean"],"project":"lung","retries":1,"priority":5,"intent":"make the change WORK DISCIPLINE: be careful","done_when":"made"}'
printf '{"msg_id":9,"gen":0,"visible":true,"exhausted":false,"host":null,"enq_at":1000,"vt_at":1000,"db_now":2000,"body":%s}\n' "$body" > "$T/snap.item"
printf '{"msg_id":9,"gen":1,"body":%s}\n' "$body" > "$T/claim.item"
cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat); printf '%s|%s\n' "\$PGUSER" "\${PGSSLMODE-unset}" > "$T/pgenv"; printf '%s\n' "\$q" >> "$T/log"; printf '%s\n' "\$@" >> "$T/args"
case "\$q" in
  *lung_worker.draining*) echo f;;
  *lung_worker.snapshot*|*lung.snapshot*) [ -z "\$FAILQ" ] || exit 2; printf '%s %s %s %s\\n' "\$PGHOST" "\$PGPORT" "\$PGDATABASE" "\$PGUSER" > "$T/conn"; [ -z "\$HANG" ] || sleep 30; [ ! -f "$T/snapshot" ] || cat "$T/snapshot";;
  *lung_worker.outcomes*|*lung.outcomes*) [ -z "\$DRAIN_DURING_READ" ] || touch "$T/home/pool.off"; :;;
  *lung.claim*) cat "$T/claim.item";;
  *lung.renew*) echo t;;
  *lung.finish*) echo t;;
  *"from lung_worker.profile"*) [ -z "\$DB_DOWN" ] || exit 2; [ -z "\$DB_EMPTY" ] || exit 0; printf '{"host_id":"db-h1","labels":["lean"],"repos":["lung"],"repo_urls":{},"repo_url_template":null,"credentials":{},"limits":{"calls_per_hour":300,"http_ms":90000,"py_ms":600000,"claim_reserve_gb":0},"telemetry_sink":null,"judge":null,"updated_at":"2026-11-26T00:00:00Z"}\n';;
esac
PSQL
cat > "$T/bin/lung-work" <<WORK
#!/bin/sh
case "\$1" in
  reap) echo "\$2" >> "$T/reaped"; echo "\$LUNG_HOST_PROFILE" > "$T/reap.profile";;
  run) id=\$(sed -n 's/.*"claimed":"\([^"]*\)".*/\1/p' "\$LUNG_CLAIM_FROM"); cp "\$LUNG_CLAIM_FROM" "$T/worker.claim"; cp "\$LUNG_HOME/runs/\$id/run-spec.json" "$T/spec.copy" 2>/dev/null
       echo "\$LUNG_REPORT_FILE" > "$T/worker.report"; echo "\$TMPDIR" > "$T/worker.tmpdir"
       [ "\$WORKER" = silent ] || printf '{"commit":"e999067d118e","landed":"e999067d118e","outcome":{"citations":[],"outcome":"done"},"calls":3,"promptTokens":10,"cachedTokens":5,"spent":42,"rounds":1}\n' > "\$LUNG_REPORT_FILE"
       rm -rf "\$LUNG_HOME/runs/\$id";;
esac
PSQL_END_PLACEHOLDER
WORK
sed -i '$d' "$T/bin/lung-work"
chmod +x "$T/bin/psql" "$T/bin/lung-work"
jq -n '{id:"h1", queue:{host:"profile.example", port:6000, db:"pdb"}, labels:["lean"], quantum:600, patience:120, pressureCeil:1000000, memCeil:1000000, diskFloorGB:0, memFloorGB:0, sysCpuCeil:1000000, sysMemCeil:1000000, claim_reserve_gb:0, orchestrate_wall_s:3600}' > "$T/profile.json"
serve() { env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" "$@" "$D" "$T/profile.json" pool 120 30 > "$T/out" 2> "$T/err"; }
count() { grep -c -- "$1" "$T/log" 2>/dev/null || true; }
reset() { rm -f "$T/args" "$T/log" "$T/snapshot" "$T/reaped" "$T/reap.profile" "$T/worker.claim" "$T/worker.report" "$T/worker.tmpdir" "$T/spec.copy"; rm -rf "$T/kept/"* "$T/home/runs/"* "$T/home/pool.off"; }

# an empty pool: nothing claimed, no run record
reset; serve && ran_case || fail "an empty pool: serve failed"
[ "$(count lung.claim)" = 0 ] && [ -z "$(ls "$T/home/runs")" ] && ran_case || fail "an empty pool claimed something or made a run record"
# 8274/8276: do not consume a report on a disqualified host. Keep its
# held keys and dependency identity visible to unrelated candidates.
for blocked in '["h1"]' 'null';do
  reset; jq -c --argjson x "$blocked" '.body += {task_kind:"report",excluded_hosts:$x}' "$T/snap.item" > "$T/snapshot"
  serve && [ "$(count lung.claim)" = 0 ] && ran_case || fail 'excluded report was claimed'
  jq -c '.msg_id=10 | .body.id="other" | .body.deps=["item9"]' "$T/snap.item" >> "$T/snapshot"
  serve && [ "$(count lung.claim)" = 0 ] && ran_case || fail 'excluded dependency disappeared'
done
reset; jq -c '.visible=false | .vt_at=3000 | .host="h2" | .gen=1 | .body += {task_kind:"report",excluded_hosts:["h1"],keys:["busy"]}' "$T/snap.item" > "$T/snapshot"
jq -c '.msg_id=10 | .body.id="other" | .body.keys=["busy"]' "$T/snap.item" >> "$T/snapshot"
serve && [ "$(count lung.claim)" = 0 ] && ran_case || fail 'excluded holder lost its lock'
for patch in '{"task_kind":"report","excluded_hosts":["h2"]}' '{"excluded_hosts":["h1"]}';do
  reset; jq -c --argjson p "$patch" '.body += $p' "$T/snap.item" > "$T/snapshot"
  serve && [ "$(count lung.claim)" = 1 ] && ran_case || fail 'unrelated host or ordinary assignment lost eligibility'
done
# an item: claimed by id, run to its end, finished once from the typed report
reset; cp "$T/snap.item" "$T/snapshot"; serve && ran_case || fail "a claimed item: serve failed"
[ "$(count lung.claim)" = 1 ] && ran_case || fail "the item was not claimed exactly once"
[ "$(jq -r .claimed "$T/worker.claim")" = item9 ] && [ "$(jq -r .gen "$T/worker.claim")" = 1 ] && ran_case || fail "the worker was not handed the claim"
[ "$(cat "$T/worker.report")" = "$T/kept/item9/report.json" ] && ran_case || fail "the worker was not told the report file under the evidence directory"
[ "$(count lung.finish)" = 1 ] && ran_case || fail "the item was not finished exactly once"
S="$T/kept/item9/summary.json"
[ "$(jq -r '.outcome + "," + .kind + "," + .landedSha' "$S")" = "landed,verified,e999067" ] && ran_case || fail "the summary does not say landed, verified, with the sha"
[ "$(jq -r '.calls, .project, .host' "$S" | paste -sd,)" = "3,lung,h1" ] && ran_case || fail "the summary lacks the worker's numbers or the item's identity"
[ "$(jq -r '.what' "$S")" = "make the change" ] && ran_case || fail "the label is not the intent up to the discipline marker"
[ "$(jq -r '(.deadlineMs / 1000 | floor) - (now | floor) | . > 4100 and . < 4300' "$T/spec.copy")" = true ] && ran_case || fail "the deadline is not now plus the wall plus slack: $(jq -r "(.deadlineMs / 1000 | floor) - (now | floor)" "$T/spec.copy")"
[ "$(jq -r '[.base.queue, (.base.enqAtS | tostring), (.base.claimedAtS | tostring)] | join(",")' "$T/spec.copy")" = "pool,1000,2000" ] && ran_case || fail "the run-spec base lacks queue, enqAtS or claimedAtS"
[ "$(jq -r '[.queue, (.enqAtS | tostring), (.claimedAtS | tostring)] | join(",")' "$S")" = "pool,1000,2000" ] && ran_case || fail "the summary lacks queue, enqAtS or claimedAtS"
grep -q "claimed item9" "$T/err" && ran_case || fail "the claim is not said"
grep -E '"ev":"tick"' "$T/err" | jq -e '.ev == "tick" and .host == "h1" and .end == "started" and .item == 9 and .msg == 9 and .gen == 1 and .claimed == 1 and (.failing == [])' >/dev/null && ran_case || fail "the tick did not emit a structured TickEvent JSON line"
# the profile's `tmp` is the worker's TMPDIR (and only the worker's: the tick keeps its own); a profile without one leaves the worker the tick's TMPDIR
[ "$(cat "$T/worker.tmpdir")" = "$T/tmp" ] && ran_case || fail "a profile without tmp changed the worker's TMPDIR: $(cat "$T/worker.tmpdir")"
jq --arg t "$T/scratch-tmp" '.tmp = $t' "$T/profile.json" > "$T/profile.tmp.json"
reset; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.tmp.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a host with tmp: serve failed"
[ "$(cat "$T/worker.tmpdir")" = "$T/scratch-tmp" ] && ran_case || fail "the worker's TMPDIR is not the profile's tmp: $(cat "$T/worker.tmpdir")"
# a worker that reports nothing: nothing is finished
reset; cp "$T/snap.item" "$T/snapshot"; serve WORKER=silent && ran_case || fail "a silent worker: serve failed"
[ "$(count lung.finish)" = 0 ] && [ ! -e "$T/kept/item9/summary.json" ] && ran_case || fail "a silent worker's item was finished"
grep -q "ended without finishing" "$T/err" && ran_case || fail "a run that ended without a report is not said"
# telemetry (host profile key `telemetry`, absent = off): the supervisor's events are lines of the run's spool, `seq` gapless; with the key absent nothing is written
reset; cp "$T/snap.item" "$T/snapshot"; serve && ran_case || fail "telemetry off: serve failed"
[ ! -e "$T/spool" ] && ran_case || fail "telemetry off wrote a spool"
jq --arg d "$T/spool" '. + {telemetry:{spool_dir:$d, tenant:"t0"}}' "$T/profile.json" > "$T/profile.tel.json"
reset; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" LUNG_IMAGE=img0 LUNG_COMMIT=c0 "$D" "$T/profile.tel.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "telemetry on: serve failed"
S2="$T/spool/item9.jsonl"
[ -s "$S2" ] && [ "$(stat -c %a "$S2")" = 600 ] && [ "$(jq -s -c '[.[].seq] == [range(1; length + 1)]' "$S2")" = true ] && ran_case || fail "the supervisor's spool is missing, not owner-only, or its seq are not 1..n"
[ "$(jq -s -r '.[0].kind + "," + (.[0].lease | tostring) + "," + .[0].tenant + "," + .[0].image + "," + .[0].commit + "," + .[0].run' "$S2")" = "claimed,120,t0,img0,c0,item9" ] && ran_case || fail "the first event is not the claim with the envelope's tenant, image and commit"
jq -e -s 'all(.kind == "claimed" or .kind == "leaseBeat" or .kind == "leaseLapsed" or .kind == "infraFailure")' "$S2" >/dev/null && ran_case || fail "the supervisor emitted an event kind it has no mapping for"
# re-attach: a dead worker's record is reaped (by `lung-work reap`, handed the profile), a live one left alone
reset; mkdir -p "$T/home/runs/dead1" "$T/home/runs/live1"
echo 99999999 > "$T/home/runs/dead1/pid"; echo 1 > "$T/home/runs/dead1/start"
echo $$ > "$T/home/runs/live1/pid"; awk '{print $22}' /proc/$$/stat > "$T/home/runs/live1/start"
serve && ran_case || fail "re-attach: serve failed"
[ "$(cat "$T/reaped" 2>/dev/null)" = dead1 ] && ran_case || fail "the dead worker's record was not reaped (or the live one was)"
[ "$(cat "$T/reap.profile")" = "$T/profile.json" ] && ran_case || fail "the reap was not handed the host profile serve holds"
grep -q "live1 is running here" "$T/err" && ran_case || fail "a live worker was not left alone"
# a run record already here for the claimed id: not run twice
reset; cp "$T/snap.item" "$T/snapshot"; mkdir -p "$T/home/runs/item9"; echo $$ > "$T/home/runs/item9/pid"; awk '{print $22}' /proc/$$/stat > "$T/home/runs/item9/start"
serve && ran_case || fail "an existing record: serve failed"
[ ! -e "$T/worker.claim" ] && grep -q "has a run record here already" "$T/err" && ran_case || fail "an item with a run record here was run again"
# a claim that cannot be understood is refused by name, never run under a made-up value
reset; cp "$T/snap.item" "$T/snapshot"; cp "$T/claim.item" "$T/claim.item.good"; printf '{"msg_id":9,"gen":1,"body":{"id":"item9","intent":"x"}}\n' > "$T/claim.item"
rc=0; serve || rc=$?
[ "$rc" = 2 ] && grep -q 'the claim has no `project`' "$T/err" && ran_case || fail "a claim without a project was not refused by name (exit $rc)"
[ -z "$(ls "$T/home/runs")" ] && [ ! -e "$T/worker.claim" ] && ran_case || fail "a refused claim made a run record or started a worker"
cp "$T/claim.item.good" "$T/claim.item"
# a host that names a slice runs the worker in its own scope: `systemd-run --user --scope --quiet --slice=S lung-work run` (a fake systemd-run logs its words and runs the rest)
cat > "$T/bin/systemd-run" <<SDR
#!/bin/sh
echo "\$*" > "$T/sdr.args"
while :; do case "\$1" in -p) shift 2;; --*) shift;; *) break;; esac; done
exec "\$@"
SDR
chmod +x "$T/bin/systemd-run"; jq '.scope_slice = "lung-pool.slice"' "$T/profile.json" > "$T/profile.scoped.json"
reset; rm -f "$T/sdr.args"; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.scoped.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a scoped host: serve failed"
[ "$(cat "$T/sdr.args" 2>/dev/null)" = "--user --scope --quiet --slice=lung-pool.slice --unit=lung-item9-9-1.scope lung-work run" ] && ran_case || fail "the worker was not run in its own scope under the slice: $(cat "$T/sdr.args" 2>/dev/null)"
[ "$(jq -r .outcome "$T/kept/item9/summary.json" 2>/dev/null)" = landed ] && ran_case || fail "a scoped worker's item was not finished"
# with `scope_bind_unit` the scope is bound to the loop's unit: the two properties come before the worker's command; without the key nothing is added (the case above)
jq '.scope_bind_unit = "lung-pool-loop.service"' "$T/profile.scoped.json" > "$T/profile.bound.json"
reset; rm -f "$T/sdr.args"; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.bound.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a bound scoped host: serve failed"
[ "$(cat "$T/sdr.args" 2>/dev/null)" = "--user --scope --quiet --slice=lung-pool.slice --unit=lung-item9-9-1.scope -p BindsTo=lung-pool-loop.service -p After=lung-pool-loop.service lung-work run" ] && ran_case || fail "the scope was not bound to the loop's unit: $(cat "$T/sdr.args" 2>/dev/null)"
[ "$(jq -r .outcome "$T/kept/item9/summary.json" 2>/dev/null)" = landed ] && ran_case || fail "a bound worker's item was not finished"
# a tick that hangs is ended by its watchdog, with a report of what it was doing (a store that never answers)
reset; cp "$T/snap.item" "$T/snapshot"; s=$(date +%s); rc=0; serve HANG=1 LUNG_TICK_DEADLINE_S=2 || rc=$?
[ "$rc" = 137 ] && [ $(( $(date +%s) - s )) -lt 20 ] && ran_case || fail "a hung tick was not ended by the watchdog (killed: exit 137) within seconds (exit $rc after $(( $(date +%s) - s )) s)"
grep -q "did not end in 2 s: killing this process" "$T/err" && ran_case || fail "the watchdog did not say what it did"
grep -E '"ev":"hang"' "$T/err" | jq -e '.ev == "hang" and .host == "h1" and (.pid | type == "number") and .phaseS == 2 and (.t | type == "number")' >/dev/null && ran_case || fail "the watchdog did not emit a structured hang JSON line"
f=$(ls "$T"/home/hang.*.txt 2>/dev/null | head -1); [ -n "$f" ] && grep -q "== threads" "$f" && grep -q "== fds" "$f" && ran_case || fail "the watchdog left no report of what the process was doing"
rm -f "$T"/home/hang.*.txt
# the connection comes from the profile's `queue` alone (no LUNG_POOL_* in the environment), the role being h_<id>
reset; rm -f "$T/conn"; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a connection from the profile alone: serve failed"
[ "$(cat "$T/conn" 2>/dev/null)" = "profile.example 6000 pdb h_h1" ] && ran_case || fail "the connection is not the profile's queue and h_<id>: $(cat "$T/conn" 2>/dev/null)"
# the environment overrides the profile, key by key (here the host and the role; the port and the database stay the profile's)
reset; rm -f "$T/conn"; cp "$T/snap.item" "$T/snapshot"; serve LUNG_POOL_USER=robot && ran_case || fail "an environment override: serve failed"
[ "$(cat "$T/conn" 2>/dev/null)" = "x 6000 pdb robot" ] && ran_case || fail "the environment did not override the profile's host and role: $(cat "$T/conn" 2>/dev/null)"
reset; rm -f "$T/conn"; cp "$T/snap.item" "$T/snapshot"; serve LUNG_POOL_PORT=7000 LUNG_POOL_DB=edb && ran_case || fail "an environment port and database: serve failed"
[ "$(cat "$T/conn" 2>/dev/null)" = "x 7000 edb h_h1" ] && ran_case || fail "the environment did not override the profile's port and database: $(cat "$T/conn" 2>/dev/null)"
# a managed queue: the profile's `queue.user` (the full role, verbatim) and `queue.sslmode` reach every psql (the role, and PGSSLMODE in its environment); without them nothing is set
reset; rm -f "$T/conn" "$T/pgenv"; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a profile without sslmode: serve failed"
[ "$(cat "$T/pgenv")" = "h_h1|unset" ] && ran_case || fail "absent queue.user and queue.sslmode changed the connection: $(cat "$T/pgenv")"
jq '.queue.user = "app.abc123" | .queue.sslmode = "require"' "$T/profile.json" > "$T/profile.managed.json"
reset; rm -f "$T/conn" "$T/pgenv"; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.managed.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a managed profile: serve failed"
[ "$(cat "$T/conn")" = "profile.example 6000 pdb app.abc123" ] && [ "$(cat "$T/pgenv")" = "app.abc123|require" ] && ran_case || fail "queue.user and queue.sslmode did not reach psql: $(cat "$T/conn") / $(cat "$T/pgenv")"
# the environment wins: LUNG_POOL_USER over queue.user, PGSSLMODE over queue.sslmode
reset; rm -f "$T/conn" "$T/pgenv"; cp "$T/snap.item" "$T/snapshot"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_KEEP_RUN="$T/kept" LUNG_POOL_USER=robot PGSSLMODE=verify-full "$D" "$T/profile.managed.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a managed profile with the environment: serve failed"
[ "$(cat "$T/pgenv")" = "robot|verify-full" ] && ran_case || fail "the environment did not win over queue.user and queue.sslmode: $(cat "$T/pgenv")"
# lung-queue builds the same connection (its ping runs the fake psql under the profile)
rm -f "$T/pgenv"; Q=$PWD/.lake/build/bin/lung-queue
env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.managed.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" ping > "$T/out" 2> "$T/err" && ran_case || fail "lung-queue ping with a managed profile failed"
[ "$(cat "$T/pgenv")" = "app.abc123|require" ] && ran_case || fail "lung-queue did not hand queue.user and queue.sslmode to psql: $(cat "$T/pgenv")"
# an unknown mode is refused, naming the key, and no psql runs
jq '.queue.sslmode = "bogus"' "$T/profile.json" > "$T/profile.badmode.json"; reset; rm -f "$T/pgenv"; cp "$T/snap.item" "$T/snapshot"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.badmode.json" pool 120 30 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'queue.sslmode is not a libpq sslmode' "$T/err" && [ ! -e "$T/pgenv" ] && ran_case || fail "a bad sslmode was not refused naming queue.sslmode (exit $rc)"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.badmode.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" ping > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'queue.sslmode is not a libpq sslmode' "$T/err" && [ ! -e "$T/pgenv" ] && ran_case || fail "lung-queue did not refuse a bad sslmode naming queue.sslmode (exit $rc)"
# an address in neither the profile nor the environment is refused, naming the key: never a default
jq 'del(.queue)' "$T/profile.json" > "$T/profile.noqueue.json"; reset; rm -f "$T/conn"; cp "$T/snap.item" "$T/snapshot"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.noqueue.json" pool 120 30 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q 'no `queue.host`' "$T/err" && [ ! -e "$T/conn" ] && ran_case || fail "a profile with no queue and no environment was not refused naming queue.host (exit $rc)"
# the claim reads the address (mesh wiring step 1, flag `addressed` in the profile, absent = off): rows are built from the item body plus extra keys; the claim is by the id the fake psql was handed (`id=`)
jq '.addressed = 1' "$T/profile.json" > "$T/profile.addr.json"
mkrow() { jq -nc --argjson m "$1" --arg id "$2" --argjson prio "$3" --argjson vis "$4" --argjson extra "$5" '{msg_id:$m,gen:(if $vis then 0 else 1 end),visible:$vis,exhausted:false,host:(if $vis then null else "x" end),enq_at:1000,vt_at:(if $vis then 1000 else 3000 end),db_now:2000,body:({id:$id,deps:[],keys:[],class:"impl",needs:["lean"],project:"lung",retries:1,priority:$prio,intent:"make the change",done_when:"made"} + $extra)}'; }
claimed_id() { sed -n 's/^id=//p' "$T/args" 2>/dev/null | head -1; }
tick_as() { env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" "$D" "$1" pool 120 30 > "$T/out" 2> "$T/err"; }
# (a) today's items: the same claim with the flag on and off
for prof in profile.json profile.addr.json; do
  reset; { mkrow 1 a 1 true '{}'; mkrow 2 b 5 true '{}'; } > "$T/snapshot"; tick_as "$T/$prof" && ran_case || fail "(a) $prof: serve failed"
  [ "$(claimed_id)" = b ] && [ "$(count lung.claim)" = 1 ] && ran_case || fail "(a) today's items were not claimed as before under $prof (claimed '$(claimed_id)')"
done
# (b) a steer of a held item is not claimed (the plain item is); with the flag off it is an ordinary item; once its target has ended it is claimed
reset; { mkrow 1 t 1 false '{}'; mkrow 2 s 9 true '{"about":"t"}'; mkrow 3 n 1 true '{}'; } > "$T/snapshot"; tick_as "$T/profile.addr.json" && ran_case || fail "(b) a steer: serve failed"
[ "$(claimed_id)" = n ] && ran_case || fail "(b) a steer of a held item was claimed (claimed '$(claimed_id)')"
reset; { mkrow 1 t 1 false '{}'; mkrow 2 s 9 true '{"about":"t"}'; mkrow 3 n 1 true '{}'; } > "$T/snapshot"; tick_as "$T/profile.json" && ran_case || fail "(b) a steer, flag off: serve failed"
[ "$(claimed_id)" = s ] && ran_case || fail "(b) with the flag off a steer is an ordinary item, as today (claimed '$(claimed_id)')"
reset; { mkrow 2 s 9 true '{"about":"t"}'; mkrow 3 n 1 true '{}'; } > "$T/snapshot"; tick_as "$T/profile.addr.json" && ran_case || fail "(b) a steer of an ended item: serve failed"
[ "$(claimed_id)" = s ] && ran_case || fail "(b) a steer whose target has ended was not claimed (claimed '$(claimed_id)')"
# (c) a malformed `to` is not claimed, the tick ends as for "nothing to do" (exit 0, no claim), the typed refusal is on stderr, the row stays
reset; mkrow 1 m 5 true '{"to":7}' > "$T/snapshot"; tick_as "$T/profile.addr.json" && ran_case || fail "(c) a malformed to: serve failed"
[ "$(count lung.claim)" = 0 ] && grep -q 'addressed: item m is not claimed' "$T/err" && grep -q 'dispatch: idle' "$T/err" && ran_case || fail "(c) a malformed to was claimed, or not told on stderr"
# (d) flag on, `to` set, this host has no identities: not claimed
reset; { mkrow 1 w 9 true '{"to":"cookie"}'; mkrow 2 n 1 true '{}'; } > "$T/snapshot"; tick_as "$T/profile.addr.json" && ran_case || fail "(d) a to: serve failed"
[ "$(claimed_id)" = n ] && ran_case || fail "(d) a row with to was claimed by a host without identities (claimed '$(claimed_id)')"
reset; mkrow 1 w 9 true '{"to":"cookie"}' > "$T/snapshot"; tick_as "$T/profile.addr.json" && ran_case || fail "(d) a lone to: serve failed"
[ "$(count lung.claim)" = 0 ] && ran_case || fail "(d) a lone row with to was claimed"
# (the two mutants, a filter that drops nothing and one that drops every row with `about`, are run against the same tick in `lung-check` (Lung.DispatchTickCheck), where the filter can be swapped; each is caught there)
# an orphan: a live worker whose item the queue does not show as held by this host (its item has an outcome, or another host holds it, or this host holds another delivery) is stopped (TERM to its
# process group, KILL after the grace) and its leftovers reaped; a worker whose item and delivery ARE held is left alone; a snapshot that cannot be read stops nothing
WPIDS=""
trap 'for p in $WPIDS; do kill -KILL -- -$p 2>/dev/null || true; done; rm -rf "$T"' EXIT
mkworker() { # ID MSG GEN: a live worker (its own session, as the supervisor starts it) with a run record naming the lease
  setsid sleep 300 & local p=$!; WPIDS="$WPIDS $p"; mkdir -p "$T/home/runs/$1"
  echo "$p" > "$T/home/runs/$1/pid"; echo "$p" > "$T/home/runs/$1/worker.pid"; sed 's/^.*) //' "/proc/$p/stat" | awk '{print $20}' > "$T/home/runs/$1/start"
  printf '{"claimed":"%s","host":"h1","msg":%s,"gen":%s,"body":{}}\n' "$1" "$2" "$3" > "$T/home/runs/$1/claimed.json"; eval "W_$1=$p"; }
alive_p() { [ -d "/proc/$1" ] && [ "$(sed 's/^.*) //' "/proc/$1/stat" | cut -c1)" != Z ]; }
held_row() { jq -nc --argjson m "$1" --argjson g "$2" --arg h "$3" '{msg_id:$m,gen:$g,visible:false,exhausted:false,host:$h,enq_at:1000,vt_at:3000,db_now:2000,body:{id:"x",deps:[],keys:[],class:"impl",needs:["lean"],project:"lung",retries:1,priority:1,intent:"i",done_when:"d"}}'; }
# (1) the item has an outcome: no live row of it at all
reset; mkworker orph1 41 1; : > "$T/snapshot"; serve && ran_case || fail "an orphan (outcome): serve failed"
sleep 0.3; ! alive_p "$W_orph1" && ran_case || fail "an orphan whose item has an outcome is still running"
grep -q "orphan: orph1 is not held by this host" "$T/err" && [ "$(cat "$T/reaped" 2>/dev/null)" = orph1 ] && ran_case || fail "an orphan was not logged and reaped"
! grep -q "orph1 is running here" "$T/err" && ran_case || fail "an orphan was also said to be left alone"
# (2) another host holds it; (3) this host holds a later delivery
reset; mkworker orph2 42 1; held_row 42 1 h2 > "$T/snapshot"; serve && ran_case || fail "an orphan (other holder): serve failed"
sleep 0.3; ! alive_p "$W_orph2" && grep -q "orphan: orph2 is not held" "$T/err" && ran_case || fail "a worker of an item another host holds was not stopped"
reset; mkworker orph3 43 1; held_row 43 2 h1 > "$T/snapshot"; serve && ran_case || fail "an orphan (stale delivery): serve failed"
sleep 0.3; ! alive_p "$W_orph3" && grep -q "orphan: orph3 is not held" "$T/err" && ran_case || fail "a worker of a stale delivery was not stopped"
# (4) held by this host at its delivery: left alone, still running
reset; mkworker held1 44 3; held_row 44 3 h1 > "$T/snapshot"; serve && ran_case || fail "a held worker: serve failed"
alive_p "$W_held1" && grep -q "held1 is running here" "$T/err" && [ ! -e "$T/reaped" ] && ran_case || fail "a worker whose item this host holds was not left alone"
# (5) a snapshot that cannot be read (the store is unreachable) stops nothing, even for an item that would be an orphan
reset; mkworker unread1 45 1; : > "$T/snapshot"; serve FAILQ=1 && ran_case || fail "an unreadable snapshot: serve failed"
alive_p "$W_unread1" && grep -q "unread1 is running here" "$T/err" && ! grep -q "orphan:" "$T/err" && [ ! -e "$T/reaped" ] && ran_case || fail "an unreadable snapshot stopped a worker"
printf 'not json\n' > "$T/snapshot"; serve && ran_case || fail "a snapshot row that is not JSON: serve failed"
alive_p "$W_unread1" && ! grep -q "orphan:" "$T/err" && ran_case || fail "a snapshot that could not be read stopped a worker"
# (6) the SCOPE of an orphan is stopped: `systemctl --user stop UNIT` (a fake systemctl logs its arguments, and whether the worker's process group was already gone when it ran), after the group's TERM and
# before the reap; a held worker's scope is not touched; a record with no recorded scope falls back to the group's stop alone; a dead worker's scope (an orphan of an orphan) is stopped too; "not loaded" (exit 5) is success
cat > "$T/bin/systemctl" <<SCTL
#!/bin/sh
echo "\$*" >> "$T/sysctl.log"
case "\$2" in
  show) cat "$T/show.out" 2>/dev/null; [ ! -f "$T/show.fail" ] || exit 1;;
  stop) p=\$(cat "$T/watch" 2>/dev/null); if [ -n "\$p" ] && [ -d "/proc/\$p" ] && [ "\$(sed 's/^.*) //' "/proc/\$p/stat" | cut -c1)" != Z ]; then echo live >> "$T/sysctl.when"; else echo gone >> "$T/sysctl.when"; fi
        [ ! -f "$T/stop.rc" ] || exit \$(cat "$T/stop.rc");;
esac
SCTL
chmod +x "$T/bin/systemctl"
sreset() { reset; rm -f "$T/sysctl.log" "$T/sysctl.when" "$T/show.out" "$T/stop.rc" "$T/watch" "$T/show.fail"; }
sreset; mkworker orphS 46 1; echo lung-orphS-46-1.scope > "$T/home/runs/orphS/scope"; echo "$W_orphS" > "$T/watch"; : > "$T/snapshot"; serve && ran_case || fail "an orphan with a scope: serve failed"
[ "$(cat "$T/sysctl.log" 2>/dev/null)" = "--user stop lung-orphS-46-1.scope" ] && ran_case || fail "an orphan's scope was not stopped exactly once: $(cat "$T/sysctl.log" 2>/dev/null)"
[ "$(cat "$T/sysctl.when")" = gone ] && [ "$(cat "$T/reaped" 2>/dev/null)" = orphS ] && ran_case || fail "the scope was not stopped after the group's TERM (and before the reap): $(cat "$T/sysctl.when")"
sreset; mkworker heldS 47 1; echo lung-heldS-47-1.scope > "$T/home/runs/heldS/scope"; held_row 47 1 h1 > "$T/snapshot"; serve && ran_case || fail "a held worker with a scope: serve failed"
alive_p "$W_heldS" && [ ! -e "$T/sysctl.log" ] && ran_case || fail "a held worker's scope was stopped"
sreset; mkworker orphN 48 1; : > "$T/snapshot"; serve && ran_case || fail "an orphan with no recorded scope: serve failed"
sleep 0.3; ! alive_p "$W_orphN" && [ ! -e "$T/sysctl.log" ] && [ "$(cat "$T/reaped" 2>/dev/null)" = orphN ] && ran_case || fail "an orphan with no recorded scope was not stopped as before, or a scope was stopped"
sreset; mkdir -p "$T/home/runs/deadS"; echo 99999999 > "$T/home/runs/deadS/pid"; echo 1 > "$T/home/runs/deadS/start"; echo lung-deadS-49-1.scope > "$T/home/runs/deadS/scope"; serve && ran_case || fail "a dead worker with a scope: serve failed"
[ "$(cat "$T/sysctl.log" 2>/dev/null)" = "--user stop lung-deadS-49-1.scope" ] && [ "$(cat "$T/reaped" 2>/dev/null)" = deadS ] && ran_case || fail "the scope of a worker already gone was not stopped"
sreset; mkdir -p "$T/home/runs/deadT"; echo 99999999 > "$T/home/runs/deadT/pid"; echo 1 > "$T/home/runs/deadT/start"; echo lung-deadT-50-1.scope > "$T/home/runs/deadT/scope"; echo 5 > "$T/stop.rc"; serve && ran_case || fail "a scope that is not loaded: serve failed"
! grep -q 'failed' "$T/err" && [ "$(cat "$T/reaped" 2>/dev/null)" = deadT ] && ran_case || fail "a scope that is not loaded (exit 5) was not treated as stopped"
# a file `scope` that is not a unit name this program writes is never handed to systemctl
sreset; mkdir -p "$T/home/runs/deadU"; echo 99999999 > "$T/home/runs/deadU/pid"; echo 1 > "$T/home/runs/deadU/start"; echo 'sshd.service' > "$T/home/runs/deadU/scope"; serve && ran_case || fail "a bad scope file: serve failed"
[ ! -e "$T/sysctl.log" ] && ran_case || fail "a recorded name that is not a lung scope was handed to systemctl"
# a worker started under a slice records its scope unit (the typed file the reaper reads), the one the command names
sreset; cp "$T/snap.item" "$T/snapshot"; : > "$T/scope.seen"
cat > "$T/bin/systemd-run" <<SDR
#!/bin/sh
cp "$T/home/runs/item9/scope" "$T/scope.seen"
while :; do case "\$1" in -p) shift 2;; --*) shift;; *) break;; esac; done
exec "\$@"
SDR
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" "$D" "$T/profile.scoped.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a scoped worker: serve failed"
[ "$(cat "$T/scope.seen")" = lung-item9-9-1.scope ] && ran_case || fail "the starter did not record the scope unit before starting the worker: $(cat "$T/scope.seen")"
# (6b) a worker whose starter did not name its scope (systemd named it `run-p<pid>-i<n>.scope`, no `scope` file in its record) and whose record reads dead (the pid file names the tick, which is gone): its scope
# is read from the worker's own cgroup (under the pool slice) and stopped by name; and the host's BUILD LOCK (`flock` on $LAKE_CACHE_DIR/.build.lock) names its holder: a holder no live record owns is stopped, its holder
# record is written beside the lock, and `build lock held by UNIT for N seconds` is said; a holder a live record owns is left alone. The test process's own scope stands in for the worker's (a fake cannot write /proc).
own=$(sed -n 's/^0:://p' /proc/self/cgroup | head -1); OS=$(basename "$own"); OSL=$(basename "$(dirname "$own")")
case "$OS" in
  *.scope) jq --arg s "$OSL" '.scope_slice = $s' "$T/profile.json" > "$T/profile.own.json"; jq --arg s "other-$OSL" '.scope_slice = $s' "$T/profile.json" > "$T/profile.otherslice.json"
    mkdir -p "$T/cache"; : > "$T/cache/.build.lock"
    mkdead() { mkdir -p "$T/home/runs/$1"; echo 99999999 > "$T/home/runs/$1/pid"; echo 1 > "$T/home/runs/$1/start"; setsid sleep 300 & local p=$!; WPIDS="$WPIDS $p"; echo "$p" > "$T/home/runs/$1/worker.pid"; }
    sreset; mkdead deadC; tick_as "$T/profile.own.json" && ran_case || fail "a dead worker whose scope was not recorded: serve failed"
    [ "$(cat "$T/sysctl.log" 2>/dev/null)" = "--user stop $OS" ] && [ "$(cat "$T/reaped" 2>/dev/null)" = deadC ] && ran_case || fail "the scope of a dead worker with no recorded scope was not stopped by name from its cgroup: $(cat "$T/sysctl.log" 2>/dev/null)"
    # it can fail: the same worker with the pool slice not its own (not the pool's scope) is never stopped
    sreset; mkdead deadD; tick_as "$T/profile.otherslice.json" && ran_case || fail "a worker outside the slice: serve failed"
    [ ! -e "$T/sysctl.log" ] && [ "$(cat "$T/reaped" 2>/dev/null)" = deadD ] && ran_case || fail "a scope outside the pool's slice was stopped: $(cat "$T/sysctl.log" 2>/dev/null)"
    # the build lock: held (by a process in the test's scope) with no live record -> said, recorded, the holder stopped
    setsid flock "$T/cache/.build.lock" sleep 300 & WPIDS="$WPIDS $!"; sleep 0.5
    sreset; : > "$T/snapshot"; rm -f "$T/cache/.build.lock.holder"; env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" LAKE_CACHE_DIR="$T/cache" "$D" "$T/profile.own.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a held build lock: serve failed"
    grep -q "build lock held by $OS for [0-9]* seconds" "$T/err" && ran_case || fail "the holder of the build lock was not said"
    [ "$(awk '{print $1}' "$T/cache/.build.lock.holder" 2>/dev/null)" = "$OS" ] && ran_case || fail "the holder was not recorded beside the lock: $(cat "$T/cache/.build.lock.holder" 2>/dev/null)"
    grep -qx -- "--user stop $OS" "$T/sysctl.log" && ran_case || fail "a build-lock holder no live record owns was not stopped: $(cat "$T/sysctl.log" 2>/dev/null)"
    # a holder a live record owns (a held worker whose record names that scope) is said but never stopped
    sreset; mkworker lockL 71 1; echo "$OS" > "$T/home/runs/lockL/scope"; held_row 71 1 h1 > "$T/snapshot"
    env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x LUNG_KEEP_RUN="$T/kept" LAKE_CACHE_DIR="$T/cache" "$D" "$T/profile.own.json" pool 120 30 > "$T/out" 2> "$T/err" && ran_case || fail "a lock held by a live worker: serve failed"
    grep -q "build lock held by $OS" "$T/err" && [ ! -e "$T/sysctl.log" ] && alive_p "$W_lockL" && ran_case || fail "a build lock held by a live worker's scope was stopped: $(cat "$T/sysctl.log" 2>/dev/null)"
    for p in $WPIDS; do kill -KILL -- -$p 2>/dev/null || true; done; WPIDS="" ;;
  *) echo "test_serve: (6b) skipped its cgroup cases: this process is not in a systemd scope ($own)" >&2; ran_case ;;
esac
# (7) the SWEEP: with `scope_slice` and `orphan_scope_grace_s`, a scope of the slice that no run record claims and that is older than the grace is stopped; a young one, a claimed one, one of another slice and one not named by lung are not
now=$(date +%s)
show() { printf 'Id=%s\nSlice=%s\nActiveState=active\nActiveEnterTimestamp=@%s\n\n' "$1" "$2" "$3"; }
{ show lung-old1-61-1.scope lung-pool.slice $((now - 5000)); show lung-young1-62-1.scope lung-pool.slice $((now - 20)); show lung-claimed1-63-1.scope lung-pool.slice $((now - 5000))
  show lung-other1-64-1.scope other.slice $((now - 5000)); show run-r1.scope lung-pool.slice $((now - 5000)); } > "$T/show.sweep"
jq '.scope_slice = "lung-pool.slice" | .orphan_scope_grace_s = 600' "$T/profile.json" > "$T/profile.sweep.json"
jq '.scope_slice = "lung-pool.slice"' "$T/profile.json" > "$T/profile.nograce.json"
sreset; cp "$T/show.sweep" "$T/show.out"; mkworker claimed1 63 1; echo lung-claimed1-63-1.scope > "$T/home/runs/claimed1/scope"; held_row 63 1 h1 > "$T/snapshot"
tick_as "$T/profile.sweep.json" && ran_case || fail "the sweep: serve failed"
[ "$(grep -c ' stop ' "$T/sysctl.log")" = 1 ] && grep -qx -- '--user stop lung-old1-61-1.scope' "$T/sysctl.log" && ran_case || fail "the sweep did not stop exactly the unclaimed old scope of the slice: $(cat "$T/sysctl.log")"
alive_p "$W_claimed1" && grep -q 'sweep: scope lung-old1-61-1.scope' "$T/err" && ran_case || fail "the sweep touched a claimed worker, or did not say what it stopped"
# without the grace the sweep is off, says so, lists and stops nothing
sreset; cp "$T/show.sweep" "$T/show.out"; : > "$T/snapshot"; tick_as "$T/profile.nograce.json" && ran_case || fail "a sweep without a grace: serve failed"
[ ! -e "$T/sysctl.log" ] && grep -q 'sweep of unclaimed scopes is off: the host profile has no `orphan_scope_grace_s`' "$T/err" && ran_case || fail "a sweep without orphan_scope_grace_s was not refused by name, or listed or stopped something"
# a listing that failed stops nothing
sreset; cp "$T/show.sweep" "$T/show.out"; touch "$T/show.fail"; : > "$T/snapshot"; tick_as "$T/profile.sweep.json" && ran_case || fail "a failed listing: serve failed"
! grep -q ' stop ' "$T/sysctl.log" && ran_case || fail "a listing that failed stopped a scope"
for p in $WPIDS; do kill -KILL -- -$p 2>/dev/null || true; done; WPIDS=""
# (8) the SCRATCH SWEEP: with `tmp` and `scratch_grace_s`, stale scratch directories matching known prefixes are removed; without `scratch_grace_s` the sweep is off and emits the typed refusal; young, claimed, active-PID, symlink, non-dir, and foreign entries are kept
mkdir -p "$T/scratch-sweep" "$T/scratch-target"
jq --arg t "$T/scratch-sweep" '.tmp = $t' "$T/profile.json" > "$T/profile.scratch-nograce.json"
jq --arg t "$T/scratch-sweep" '.tmp = $t | .scratch_grace_s = 600' "$T/profile.json" > "$T/profile.scratch.json"
mkdir -p "$T/scratch-sweep/lung-run.stale1" "$T/scratch-sweep/lung-tier1.young1" "$T/scratch-sweep/lung-run.claimed1" "$T/scratch-sweep/lung-run.activepid1" "$T/scratch-sweep/foreign-dir1"
: > "$T/scratch-sweep/trust-keys.file1"
ln -s "$T/scratch-target" "$T/scratch-sweep/lung-instr-sym1"
echo $$ > "$T/scratch-sweep/lung-run.activepid1/pid"
stale_ts=$((now - 5000))
touch -d "@$stale_ts" "$T/scratch-sweep/lung-run.stale1" "$T/scratch-sweep/lung-run.claimed1" "$T/scratch-sweep/lung-run.activepid1" "$T/scratch-sweep/foreign-dir1" "$T/scratch-sweep/trust-keys.file1"
sreset; : > "$T/snapshot"; tick_as "$T/profile.scratch-nograce.json" && ran_case || fail "scratch sweep without grace: serve failed"
[ -d "$T/scratch-sweep/lung-run.stale1" ] && grep -q 'sweep of stale scratch directories is off: the host profile has no `scratch_grace_s`' "$T/err" && ran_case || fail "scratch sweep without scratch_grace_s was not refused by name, or removed a directory"
sreset; mkworker claimedS1 65 1; echo "$T/scratch-sweep/lung-run.claimed1" > "$T/home/runs/claimedS1/scratch"; held_row 65 1 h1 > "$T/snapshot"
tick_as "$T/profile.scratch.json" && ran_case || fail "scratch sweep with grace: serve failed"
[ ! -e "$T/scratch-sweep/lung-run.stale1" ] && grep -q "sweep: scratch $T/scratch-sweep/lung-run.stale1 is unclaimed and has outlived the grace: removing it" "$T/err" && ran_case || fail "scratch sweep did not remove stale directory or did not log it"
[ -d "$T/scratch-sweep/lung-tier1.young1" ] && [ -d "$T/scratch-sweep/lung-run.claimed1" ] && [ -d "$T/scratch-sweep/lung-run.activepid1" ] && [ -L "$T/scratch-sweep/lung-instr-sym1" ] && [ -d "$T/scratch-target" ] && [ -f "$T/scratch-sweep/trust-keys.file1" ] && [ -d "$T/scratch-sweep/foreign-dir1" ] && ran_case || fail "scratch sweep removed a kept entry (young, claimed, active-PID, symlink, non-dir, or foreign)"
for p in $WPIDS; do kill -KILL -- -$p 2>/dev/null || true; done; WPIDS=""
# a steward wake item (`kind = "outcome_wake"`) is claimed by any host and invokes `lung-steward --wake-file`, then finishes the wake
cat > "$T/bin/lung-steward" <<STW
#!/bin/sh
echo "\$*" > "$T/steward.args"
[ "\$2" ] && cat "\$2" > "$T/steward.wake"
echo '{"mode":"shadow","proposals_written":0,"report_sent":false,"successor_posted":false}'
STW
chmod +x "$T/bin/lung-steward"
wake_body='{"id":"wake1","kind":"outcome_wake","to":"steward:lung","steward":"steward:lung","project":"lung","project_id":"lung","item_id":"item9","gen":1,"outcome_kind":"landed","at_us":1000,"deps":[],"keys":[],"class":"impl","needs":[],"retries":1,"priority":1}'
printf '{"msg_id":99,"gen":0,"visible":true,"exhausted":false,"host":null,"enq_at":1000,"vt_at":1000,"db_now":2000,"body":%s}
' "$wake_body" > "$T/snap.wake"
printf '{"msg_id":99,"gen":1,"body":%s}
' "$wake_body" > "$T/claim.wake"
cp "$T/claim.item" "$T/claim.item.orig"
reset; rm -f "$T/steward.args" "$T/steward.wake"; cp "$T/snap.wake" "$T/snapshot"; cp "$T/claim.wake" "$T/claim.item"
serve && ran_case || fail "steward wake: serve failed"
grep -q -- "--wake-file" "$T/steward.args" && [ "$(jq -r .steward "$T/steward.wake")" = "steward:lung" ] && [ "$(count lung.finish)" = 1 ] && ran_case || fail "serve did not invoke lung-steward and finish the wake"
# A missing private inbox falls back to the pool. Its address is not a
# project steward. Finish the notification alone, without running either child.
for recipient in requester_1 steward:elsewhere; do
  reset; rm -f "$T/steward.args" "$T/steward.wake"
  for pair in snap:snapshot claim:claim.item; do
    jq -c --arg who "$recipient" '.body |= (.project="demo" | .project_id="demo" |
      .to=$who | .steward=$who | .outcome_kind="finding")' "$T/${pair%:*}.wake" > "$T/${pair#*:}"
  done
  serve || fail 'misdirected wake not handled'
  [ ! -e "$T/steward.args" ] && [ ! -e "$T/worker.claim" ] && [ "$(count lung.finish)" = 1 ] &&
    jq -Rse 'split("\n") | map(select(startswith("o=")) | .[2:] | fromjson) |
      length==1 and .[0].outcome=="blocked" and .[0].kind=="misdirectedWake"' "$T/args" >/dev/null &&
    ran_case || fail 'reply address invoked a child or lost the typed refusal'
done
cp "$T/claim.item.orig" "$T/claim.item"
# A claimable snapshot is not permission after a drain during queue I/O.
reset; cp "$T/snap.item" "$T/snapshot"; serve DRAIN_DURING_READ=1 || fail 'late drain tick failed'
[ -f "$T/home/pool.off" ] && [ "$(count lung.claim)" = 0 ] && [ ! -e "$T/worker.claim" ] && ran_case || fail 'late drain admitted work'
# an off host reads no queue at all
reset; cp "$T/snap.item" "$T/snapshot"; touch "$T/home/pool.off"; serve && ran_case || fail "an off host: serve failed"
[ ! -e "$T/log" ] && ran_case || fail "an off host read the queue"
# zero-config DB host profile lookup (@db): loads from lung.host_profiles, passes DispatchTickPlan.profileOfText, and fails closed if unreachable or missing
reset; rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbh1 LUNG_HOST=db-h1 "$D" @db pool 120 30 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && ! grep -q "host profile has no" "$T/err" && ran_case || fail "serve @db with valid host row failed (exit $rc): $(cat "$T/err")"
rc=0; env -i PATH="$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbh1 LUNG_HOST=db-h1 DB_DOWN=1 "$D" @db pool 120 30 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q "host profile DB unreachable" "$T/err" && ran_case || fail "serve @db with unreachable DB did not fail closed (exit $rc)"
rc=0; env -i PATH="$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbh1 LUNG_HOST=db-h1 DB_EMPTY=1 "$D" @db pool 120 30 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && grep -q "host profile not found in lung.host_profiles" "$T/err" && ran_case || fail "serve @db with missing host row did not fail closed (exit $rc)"
# a bad command line
rc=0; env -i PATH="$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" LUNG_POOL_HOST=x "$D" only-one-argument >/dev/null 2>&1 || rc=$?
[ "$rc" = 2 ] && ran_case || fail "a bad command line did not exit 2 (exit $rc)"
ran_done test_serve
echo "lung-serve: a pool host's tick is one program: an empty pool claims nothing, an item is claimed by id and run to its typed end, a silent worker finishes nothing, a dead worker's record is reaped and a live one left alone, an off host reads no queue: ok"
