# Third-party skills vendored here

| directory | source | commit | licence |
|---|---|---|---|
| `../clickhouse-best-practices/` | https://github.com/ClickHouse/agent-skills (`skills/clickhouse-best-practices`) | `1008fd74c0912e2f4819d52324af8a2fac2b74c1` | Apache-2.0 (`LICENSE` beside this file) |
| `../clickhouse-architecture-advisor/` | https://github.com/ClickHouse/agent-skills (`skills/clickhouse-architecture-advisor`) | `1008fd74c0912e2f4819d52324af8a2fac2b74c1` | Apache-2.0 |

Vendored 2026-11-21 by copying the files of those two directories at that commit, unchanged. **Never edit them here**: update by re-vendoring from a newer commit and say so in the change. A skill is text an agent obeys, so it is reviewed before it is vendored: these two were read in full and scanned for commands that fetch and run code, network calls and destructive steps (none; one advisory rule suggests `pip install mcp-clickhouse`).

Deliberately NOT vendored from the same repository: `infra-clickhouse` (it instructs `curl -fsSL https://clickhouse.com/cli | sh`: a pipe to a shell, which our tooling rule forbids; revisit when the `clickhousectl` CLI is pinned through mise), the embedded `chdb-*` skills, the `clickhouse-js-node-*` skills (173 code files; revisit if a Node client is used), the managed-Postgres skills (our Postgres is not that service) and `clickstack-otel-collector` (revisit when we choose OTLP).
