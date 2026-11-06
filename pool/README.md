# pool/: the fleet work queue and agent inbox (Postgres + pgmq)

Design and measurements: the scout report `lung-pool-pgmq-design` (firstmate data). One database, one queue `pool` for every run of every agent, one queue `inbox_<instance>` per long-lived
agent instance, one shared `steer`. The lease is pgmq's visibility timeout (no reaper, no timer, nothing deletes); policy (`choose`) stays in the claimant.

- `sql/lung.sql`: the lung layer over pgmq: idempotent send, claim by id, fenced renew, fenced finish, snapshot (who holds what), outcomes. `sql/grants.sql`: a host role holds the six functions and nothing else.
- `lung-q`: the port as a psql wrapper (verbs, exit codes: its header). The database host is a config value (`LUNG_POOL_HOST`), so it can move.
- `conformance.sh [pgmq|git]`: the port laws against a real Postgres+pgmq in its own throwaway database (Tier 2 on chef: `scripts/tier2.sh --only pool-conformance`), or against the interim git queue; laws needing a lease, row locks, roles or a restart are SKIPped where the store has none. `PGIMAGE` pins the image by digest.
- Tier 1 (`scripts/test_pool_q.sh`) checks the wrapper without a database.
- `lung-q-git`, `git/`: the same port over the interim git queue (a copy of the live store and fold; read-only once the pool runs on pgmq). It fakes nothing: no lease, no row-level claims, the host name is the caller's word.
- `sql/pgmq.sql`: pgmq v1.13.1 as PLAIN SQL (sha256 e861fcbd...463642), for a server whose image has no pgmq extension (the fleet's pgvector Postgres): `conformance.sh pgmq --plain` proves it (own labelled container, owner not a superuser).
- `enqueue`, `claim`, `pool-fold`: the pool's scripts on the port (the pgmq twins of fm-lung-enqueue and fm-lung-claim; `choose` is pool/git/fold's, unchanged). `claim` renews its lease from a sidecar (LUNG_POOL_BEAT 30 s, LUNG_POOL_LEASE 120 s) and stops its worker when a renewal is refused.
- `inbox`: a long-lived agent instance's inbox, `inbox_<instance>`: open, send, take, ack, list, close (the same port).
- `dump`: the nightly `pg_dump -Fc` of the pool database to the NAS (a backup: creates, never deletes); a user timer on chef runs it at 03:30 (recovery point a day).
