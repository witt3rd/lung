# Source: github-com-clickhouse-agent-skills
url: https://github.com/ClickHouse/agent-skills
commit: 1008fd74c0912e2f4819d52324af8a2fac2b74c1
license: Apache-2.0
root: skills

## Taken
- clickhouse-best-practices: schema, inserts, partitioning, JSON, mutations and agent safety for the telemetry store
- clickhouse-architecture-advisor: ingestion and time-series design for the telemetry store

## Not taken
- chdb-datastore: embedded chdb, not used
- chdb-sql: embedded chdb, not used
- clickhouse-js-node-coding: Node client with many code files; revisit if used
- clickhouse-js-node-rowbinary: Node client; revisit if used
- clickhouse-js-node-troubleshooting: Node client; revisit if used
- clickhouse-managed-postgres-rca: managed Postgres is not our database
- clickstack-otel-collector: revisit when OTLP is chosen
- infra-clickhouse: installs a CLI by piping curl to a shell: our tooling rule forbids it; revisit when the CLI is pinned
- infra-postgres: managed Postgres is not our database
