# pool/: the fleet work queue and agent inbox (Postgres + pgmq)

Design and measurements: the scout report `lung-pool-pgmq-design` (firstmate data). One database, one queue `pool` for every run of every agent, one queue `inbox_<instance>` per long-lived
agent instance, one shared `steer`. The lease is pgmq's visibility timeout (no reaper, no timer, nothing deletes); policy (`choose`) stays in the claimant.

- `sql/lung.sql`: the lung layer over pgmq: idempotent send, claim by id, fenced renew, fenced finish, snapshot (who holds what), outcomes. `sql/grants.sql`: a host role holds the six functions and nothing else.
- `lung-q`: the port as a psql wrapper (verbs, exit codes: its header). The database host is a config value (`LUNG_POOL_HOST`), so it can move.
- `conformance.sh`: the port laws against a real Postgres+pgmq in its own throwaway database (Tier 2 on chef: `scripts/tier2.sh --only pool-conformance`). `PGIMAGE` pins the image by digest.
- Tier 1 (`scripts/test_pool_q.sh`) checks the wrapper without a database.
