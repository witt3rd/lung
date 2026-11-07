# Spire repair: lung as the repair agent of a red `main` (pilot)

When `main` of janus-infra/spire-venue goes red, the Spire watchdog (host et) posts the red evidence as ONE pool item; the claim loop on host x (it holds the janus work key `github-janus`, node, the PG bundle) takes it, makes the smallest fix, verifies it with the venue's fast checks and lands it with the venue's own `scripts/land-spire/land`. The spire-caretaker (a pi session) steps in only if no green fix has landed in 15 minutes. Every repair is one row (`pool/task --status ID`): what failed, calls, seconds, outcome, landed sha; the human fix, if the caretaker had to step in, is added by hand.

## Producer (et, watchdog)
`pool/redmain-send COMMIT TESTS LOGFILE` (`-` = stdin): the item id is `redmain-<COMMIT>`, so a re-run posts nothing (exit 0, "already sent"). It carries the brief `pool/redmain-brief.md` with the failing tests and the last 20000 bytes of the log as full text. Connection: `LUNG_POOL_HOST=100.65.5.5 LUNG_POOL_PORT=54322 LUNG_POOL_USER=h_et PGPASSWORD=$LUNGPOOL_ET_PASSWORD` (Doppler fleet/dev_work). The queue is the existing `pool` (the claim reads only it; `lung.open_queue` allows `pool|steer|inbox_*`); the item says `needs: [spire]`, so only a host whose profile labels include `spire` takes it, and `keys: [repo:spire-venue:main]` serialises repairs.

**Owner statement (roger Postgres; nothing here is run by the lane).** `h_et` exists but is a member of `lung_host` (a worker: it may claim, renew, finish). Make it producer-only, as the owner or admin of the pool:

    psql -h 100.65.5.5 -p 54322 -d lungpool -U lungpool_owner -v role=h_et -f pool/sql/producer-role.sql
    -- which is: revoke lung_host from h_et; grant lung_door to h_et;   (idempotent; creates the role if absent, then set its password to LUNGPOOL_ET_PASSWORD)
