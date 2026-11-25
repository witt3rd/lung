# 0082: Adopt `pgroll` for shared Postgres schema migrations

Status: proposed (2026-11-24). Builds on `0062` (core first, then family, then product), `0080` (all state lives in the shared database), and `0081` (no feature flags; replace = delete). Study: `docs/studies/pgroll/spike.md`.

## Context

Under decision `0080`, operational state lives in one shared Postgres database (local Postgres or managed Postgres, identical schema and code). Hosts roll independently, so binaries from different commits query the shared database concurrently.

Hand-rolled idempotent DDL (`pool/sql/plan.sql`) with a custom `lung.plan_migrations` ledger—and the custom `LungSpec.Migrations` checksum runner sketched in `docs/studies/state-db/schema.md` §5.3—reimplement migration tracking and cannot safely serve non-additive schema changes (column renames, type changes, `NOT NULL` backfills) to old and new binaries simultaneously. Per `0062` ("Core first, then the family, then the product"), we adopt an existing open-source tool instead of building our own.

## Decision

1. **Use `pgroll` as the schema migration engine and ledger** for all operational state tables (`state-db` / plan layer).
   - Migration definitions live in git alongside the code (`pool/migrations/NNNN_<name>.json`).
   - `pgroll` owns the migration ledger (`pgroll.migrations`) and expand-and-contract lifecycle (`start` → rolling deploy → `complete`, or `rollback`).
   - One designated migration runner executes `pgroll` per database over a direct TLS/session connection; worker hosts do not run `pgroll`.
2. **Version selection via transaction-local `search_path` in `StatePort`.**
   - Every binary carries its compiled-in `schemaVersion : String` contract (data, not a feature flag).
   - `StatePort` sets `SELECT set_config('search_path', '<versioned_schema>, public', true)` inside each transaction (compatible with transaction poolers) and issues **unqualified** table names for state tables so old and new binaries resolve their respective `pgroll` versioned views concurrently.
3. **Queue layer isolation.**
   - `pgmq.*` and the queue layer (`pool/sql/lung.sql`, `pool/lung-q`) remain unmanaged by `pgroll`. `lung.*` functions already pin `SET search_path = lung, pgmq, pg_temp` and use schema-qualified references, so client `search_path` changes do not affect them.
4. **Delete what is replaced (`0081`).**
   - Delete `lung.plan_migrations` and its `additive` flag from `pool/sql/plan.sql` (and retire the custom `LungSpec.Migrations` / `schema_migrations` SQL-checksum runner design from `docs/studies/state-db/schema.md` §5.1 & §5.3).
   - Update `pool/plan-conformance.sh` to apply migrations via `pgroll` and verify constraints (N1–N27) through the versioned view schema, deleting the old `plan_migrations` apply/read-back checks.

## Verification & Precondition Before Wiring

- **Verified on throwaway Postgres 16 + `pgmq` 1.13.0:** non-superuser owner role can apply `plan.sql`; `CREATE EVENT TRIGGER` requires superuser; versioned view schemas (`search_path`) with dual-write triggers serve old and new column shapes concurrently while `pgmq` and `lung.*` pool functions remain unaffected.
- **Not yet verified (precondition for wiring):** `pgroll` binary was absent on the study host; `pgroll init` must be verified against a non-superuser owner role in `pool/plan-conformance.sh` before the wiring commit lands.

## Wiring Plan (`0081`: spec first, one wiring change that deletes the old)

1. **Spec first (unwired):** Define `StatePort.schemaVersion : String` in `spec/` and update `docs/studies/state-db/schema.md` §5.3 to specify transaction-local `search_path` selection instead of `LungSpec.Migrations`.
2. **One wiring change (`pool/`):** Add `pool/migrations/0001_plan_init.json`, switch `pool/plan-conformance.sh` to `pgroll`, and delete `lung.plan_migrations` and the old apply/ledger checks in the same commit.

## Consequences

- **Zero-downtime rolling upgrades:** Old and new host binaries coexist against one database during non-additive migrations without coordination locks or feature flags.
- **Smaller `spec/` and `pool/`:** Custom migration checksum/ledger code is deleted rather than maintained.
- **Operational dependency:** One pinned static Go binary (`pgroll`) is required on the migration runner host (and in CI/conformance containers).
