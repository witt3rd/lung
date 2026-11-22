-- Telemetry analytical store DDL: materialised-view definer user (migration 0002).
-- Root cause (2026-11-22): the shipper's user holds INSERT ONLY on `telemetry_events`.
-- Inserting into `telemetry_events` fires the two materialised views (`telemetry_run_rollups_mv`,
-- `telemetry_hourly_health_mv`), which READ the inserted rows and INSERT into their rollup tables;
-- under the default INVOKER security an INSERT-only shipper fails with
-- `ACCESS_DENIED: necessary to have the grant SELECT(...)`.
--
-- Fix: a dedicated definer user `lung_mv` that cannot log in (`NOT IDENTIFIED HOST NONE`),
-- holding ONLY `SELECT` on `telemetry_events` and `INSERT` on the two rollup tables, with both
-- materialised views set to `DEFINER = lung_mv SQL SECURITY DEFINER`.
--
-- Parameters (supplied by the operator / `lung-telemetry migrate` via `?database=...&param_database=...`):
--   {database:Identifier}   target database name (no default of ours)
--
-- Idempotent (`IF NOT EXISTS`, `GRANT`, `MODIFY DEFINER`): re-applying is a no-op.
-- `0001-events.sql` is NOT edited because its content hash is recorded for already-migrated stores.

CREATE USER IF NOT EXISTS lung_mv NOT IDENTIFIED HOST NONE;

GRANT SELECT ON telemetry_events TO lung_mv;

GRANT INSERT ON telemetry_run_rollups TO lung_mv;

GRANT INSERT ON telemetry_hourly_health TO lung_mv;

ALTER TABLE {database:Identifier}.telemetry_run_rollups_mv
    MODIFY DEFINER = lung_mv SQL SECURITY DEFINER;

ALTER TABLE {database:Identifier}.telemetry_hourly_health_mv
    MODIFY DEFINER = lung_mv SQL SECURITY DEFINER;
