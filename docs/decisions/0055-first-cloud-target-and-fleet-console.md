# 0055: the first cloud target (Loamis) and the fleet console

Status: proposed (2026-11-18). Builds on 0053 (the project steward), 0054 (observability direction), 0028/0029 (identity, one inbox). Records the owner's answers of 2026-11-18.

## Owner's answers (2026-11-18)
- The steward's autonomy, soak and first steps are as recommended in 0053 (in-repo, reversible and within budget: alone; deleting data, spending past the envelope, secrets, anything outside the project, and AGENTS.md or decisions: ask).
- **Budgets and goals are per-project DATA, set by the owner and mutable at any time** (never fixed in code, never a default of ours). They are the project's CHARTER.
- A daily report is wanted, AND a live console that keeps evolving: real-time visualisation of and interaction with the fleet, portfolios, projects, workers, alerts, trends and digests.
- The first cloud environment, and the major project, is **Loamis** (`~/src/mantis/loamis`, `Mantis-Systems/loamis`; its `docs/deployment.md`).

## What the Loamis stack gives us, mapped to lung's ports
Cloudflare (edge, Workers, Durable Objects, Workflows, Queues, Pages), Supabase (Postgres with RLS and JWT auth, `pgmq`, `pg_cron`, `pgvector`), ClickHouse (columnar OLAP, high-rate telemetry written directly, not through Postgres). Nothing below enters `spec/` or `impl/` as a name: these are ADAPTERS of the operator's choice behind ports (AGENTS.md, generic and open source).

| lung port | today | on the Loamis stack |
|---|---|---|
| work queue, outcomes, leases | `pgmq` on one Postgres (`pool/sql/lung.sql`) | the same SQL on Supabase Postgres: a lung queue is coarse (an item runs for minutes to hours; one lease renewal per worker per beat), which is what `pgmq` is for. Loamis's rule "no streaming tokens or scratchpads in Postgres" holds: those never enter the queue |
| telemetry events (0054) | journals and prose logs on each host | typed events written straight to ClickHouse (HTTP, or an edge buffer / Cloudflare Pipelines), `ORDER BY (tenant, ts)`; journals (which hold prompts) stay evidence BY REFERENCE in object storage |
| registries and state (identities, projects, charters, backlog) | `mesh.json`, host profiles, files | Supabase Postgres tables with RLS: one row per project, per identity; history append-only; the owner edits through the console, never by editing a file on a host |
| real-time console | none | a Worker API and Durable Objects as the fan-out hub (one object per portfolio or project, WebSocket clients), Pages for the web client; trends and digests from ClickHouse through parameterised views that inject the tenant |
| alerts | the operator's command (`lung-queue blocks --alert`) | the same port; adapters: a Workflow with retries, a Queue, a message to an identity delivered by a gateway |
| secrets | doppler | the operator's choice (doppler, Worker secrets): a port, as today |
| WORKER COMPUTE (builds, tests, long agent runs) | five of our machines | **not in this stack** (a Worker cannot run a Lean build): cattle VMs or containers running the same `lung-pool-loop`, created and destroyed by the operator; their telemetry leaves them as it happens (0054 principle 6) |

## Consequences for what we build now
1. **A `tenant` field in every event** (0054 principle 1 gains it): the owning organisation or operator, the first column of every sort key, so a shared fleet never mixes two owners' records (Loamis's own multi-tenant rule). It is data; the default is none.
2. **A PROJECT is a data record** (0053 charter): id, repository URL, goals, budget envelope (a period and an amount, in pico-dollars), autonomy limits, the identity of its steward. Mutable, with an append-only history and an audit trail; the steward reads it at every wake; the dispatcher's spend breaker reads the budget. `LungSpec.Charter` states it.
3. **Per-project repository URLs.** One template per host (profile `repo_url`) cannot serve two owners: a project record carries its own URL; the host template stays as the fallback. (Loamis is `Mantis-Systems`, lung is not.)
4. **The console is a client, never a reader of lung internals.** A typed READ MODEL, `LungSpec.FleetView` (portfolio, project, queue, worker, alert, trend, digest), is computed by proved functions from events and the queue; a DELTA between two views is a typed list of changes (`apply (delta a b) a = b`), the unit a Durable Object fans out. Any UI (the web console on Pages, the native Rust observer, a terminal) renders the same view and the same deltas.
5. **Interaction is items, not back doors.** Everything the console can do (pause a project, change a budget or a goal, steer a running item, approve, ask a steward) is an item or a charter edit sent through the one inbox to an identity, authorised by the console user's JWT, and audited. The console never talks to a host.
6. **The daily report is a view, not a feature**: a digest of the same read model, delivered as an item to the owner's identity (a gateway delivers it); the console shows it live.

## Loamis as the first project
It is a planning repository (a 60-card feature list, 20 mockup-only capabilities, strategy notes, no code, `AGENTS.md` with its own guardrails: no invented build commands, no auto-posting, no fabricated commentary, consent-gated sharing). That makes it the steward's first real test of the PLAN duty (0053 duty 2): turn the feature list and the strategy into an ordered backlog with dependencies, phases and file keys, in shadow mode (the steward proposes, a person reads). Its own `AGENTS.md` is the project's standing rules for every worker, as lung's is for lung's.

## Not decided here
Worker compute provider and sizing; which organisation owns the shared fleet and what `tenant` means for lung's own work; whether the native Rust observer continues beside the web console; whether hosts have access to `Mantis-Systems` repositories and with which identity; the console's authentication (Supabase JWT is the natural fit).
