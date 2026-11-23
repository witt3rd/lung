# The fleet's local telemetry store (ClickHouse)

Written 2026-11-24 (from the 2026-11-21 runbook). Names, ports, roles and paths only: no secret value or current host state belongs here.

## What it is

A single-node ClickHouse server (26.3 LTS, image pinned by digest `sha256:eed61db4eb6dac057a23ef43f4ee6df9ef27eea5fb485ec0e48cf7f295d82e8a`) running as the docker container `lung-clickhouse` on the store host. It is the **local** equivalent of the cloud telemetry store: lung's typed events (decision 0070, `LungSpec.TelemetryEvent`) are shipped to it by `lung-telemetry ship` (`Lung.SinkClickHouse`), so schemas, queries and detectors are written once and run the same locally and in the cloud.

## Network, listen config and storage

- **Address and ports:** the store host's tailnet address, HTTP `8123` and native `9000`. Nothing else listens (replication, MySQL and Postgres compatibility ports are removed; the config binds the tailnet address only, not `0.0.0.0`).
- **Why `--network host`:** the host's sandbox firewall (`sandbox-fw`, managed by fleet-ops) drops new tailnet connections into docker container networks by design (it isolates sandbox containers). This container is not a sandbox, so it runs on the **host** network and needs no firewall change.
- **Overriding the image's listen configuration:** mount the custom listen config **over** the image's file (`~/.lung/clickhouse/config.d/docker_related_config.xml` mounted over the image's `docker_related_config.xml`), **replacing** it rather than extending it with another file in `config.d/`. Extending leaves the image's default listen/port settings active alongside yours.
- **Storage and restart:**
  - Data: `~/.lung/clickhouse/data` (moving it to another disk is a change of one volume mount).
  - Logs: `~/.lung/clickhouse/logs` (owned by the container user; read through `docker logs` or a throwaway container).
  - Restart policy: `unless-stopped`, with `docker` enabled at boot.

## Users and privileges

Credentials are stored in the secret manager (Doppler project `fleet`), never in files or profiles:

| User | Privilege | Secret name | Secret config |
|---|---|---|---|
| `lung_admin` | Everything (DDL migrations, user management) | `CH_FLEET_ADMIN_PASSWORD` | `dev_donald` only |
| `lung_ingest` | `INSERT` on `telemetry.telemetry_events` only (no `SELECT`, no DDL) | `CH_FLEET_INGEST_PASSWORD` | `dev_work` (used by `lung-telemetry ship`) |
| `lung_reader` | `SELECT` on `telemetry` only (no `INSERT`, no `system.users`) | `CH_FLEET_READER_PASSWORD` | `dev_donald` only |
| `lung_mv` | `NOT IDENTIFIED HOST NONE`; `SELECT` on `telemetry_events` and `INSERT` on `telemetry_run_rollups` and `telemetry_hourly_health` | — (internal definer) | — |

The built-in `default` user is disabled (`401`). Materialised views (`telemetry_run_rollups_mv`, `telemetry_hourly_health_mv`) use `DEFINER = lung_mv SQL SECURITY DEFINER` (migration `0002-mv-definer.sql`) so the `INSERT`-only shipper triggers them without holding `SELECT`.

## Retention

Retention is controlled by the operator-supplied `ttl_days` parameter (`telemetry.migrate.ttl_days` in the host profile, never a constant baked into the schema; `docs/telemetry/migrations/0001-events.sql`). `telemetry_events`, `telemetry_run_rollups` and `telemetry_hourly_health` each expire rows after `ttl_days` days via `TTL ... + toIntervalDay({ttl_days:UInt32}) DELETE`.

## Applying the DDL (migrations)

Schema migrations live in `docs/telemetry/migrations/NNNN-*.sql` and are applied by an administrator (never the shipper) using `lung-telemetry migrate`:

```sh
lung-telemetry migrate [PROFILE.json] --dry-run
lung-telemetry migrate [PROFILE.json]
```

`telemetry.migrate` in the profile supplies `endpoint`, `database`, `user`, `password_env` (pointing to `CH_FLEET_ADMIN_PASSWORD` in the admin's process environment, never the shipper's `password_env`), `timeout_ms`, `ttl_days` and `migrations_dir`. If an existing store was migrated by hand before `schema_migrations` existed, pass `--adopt N` once to record migrations up to `N` as applied without re-running them. See `docs/pool-hosts.md` ("Migrating the store") for details.

## Operating and backup

- **Ping:** `curl http://<store-tailnet-address>:8123/ping` answers `Ok.`
- **Container state and logs:** `docker ps --filter name=lung-clickhouse` and `docker logs --tail 50 lung-clickhouse` on the store host.
- **Recreate:** run with `--network host`, `--restart unless-stopped`, `--ulimit nofile=262144:262144`, the three mounts (`data`, `logs`, and `config.d/docker_related_config.xml` replacing the image's file), `CLICKHOUSE_USER=lung_admin`, `CLICKHOUSE_DEFAULT_ACCESS_MANAGEMENT=1`, and the admin password from `dev_donald`.
- **Upgrade:** pull a newer 26.3.x digest, record the digest here, and recreate the container on the same data directory.
- **Rotate a password:** run `ALTER USER` in ClickHouse, then update the corresponding secret in Doppler (`doppler secrets set`).
- **Backup:** use `clickhouse-backup` or a periodic `BACKUP ... TO Disk(...)` targeting off-host storage (such as the NAS).

## What to check when a shipper cannot connect

1. **Container and ping:** verify `lung-clickhouse` is running on the store host and `curl http://<store-tailnet-address>:8123/ping` returns `Ok.` from the shipping host.
2. **Host network and listen config:** confirm the container was started with `--network host` (so `sandbox-fw` does not drop tailnet traffic) and that `docker_related_config.xml` replaced (not extended) the image's config and binds the tailnet address on port `8123`.
3. **Credentials and scope:** confirm `lung-telemetry ship` runs under the secret scope that provides `CH_FLEET_INGEST_PASSWORD` (`dev_work`) and that `telemetry.sink.user` is `lung_ingest` and `password_env` matches.
4. **Permissions and definer:** if `INSERT` returns `403`, check `lung_ingest` has `INSERT` on `<db>.telemetry_events` and that migration `0002-mv-definer.sql` (`lung_mv` definer) has been applied.
5. **Spool and profile:** check `telemetry.sink` in `<home>/host.json` (`endpoint`, `database`, `user`, `password_env`, `timeout_ms`, `batch_rows`, `max_attempts`, `poll_ms`) and inspect `<spool_dir>/.ship/` cursors.
