# 0054: observability is a direction, not yet a system (telemetry, metrics, tracing, alerting)

Status: proposed (2026-11-18). A guide for decisions made now so that the cloud fleet needs no rework later. Nothing is built by this decision.

## Where we are
The signals exist but are made for one operator on a few machines: the agent's journal (a typed, signed record of a run), the queue's outcomes (typed kind, host, rounds, calls, wall, cost), `lung-queue blocks` (a typed digest and an operator-chosen alert command), `scripts/scoreboard.sh` (typed numbers), per-host `loop.log` (prose), the hang report. Alerts go to one desktop by a command the operator chooses.

## Principles (each is a rule for today's work)
1. **Everything the harness knows is a typed event with stable names and correlation ids.** An event carries: tenant (the owning organisation or operator: the first column of every sort key; data, default none), queue, item id, delivery (`gen`), host id (the profile's `id`, never a hostname baked in), instance id (one per ephemeral agent), project, profile name, round, class, a UTC millisecond timestamp, and for a model call the cost in pico-dollars and the tokens. A cloud collector then needs no schema change; the item id with the round is already a trace (claim, prepare, rounds, validate, land).
2. **Metrics are functions in `spec/` over events**, proved and witnessed, like everything else that decides: queue depth, idle capacity with ready work, block rate by typed kind, enqueue-to-claim latency, cost and wall per landing, cache hit, scoreboard share and deciding mass. A dashboard, an alert and the steward's pace rule (0053) read the same functions.
3. **Alerting is a function of typed metrics plus a port**: the operator's command, or an item addressed to an identity (the mesh: a gateway delivers it). Never a threshold on prose, never a word list. (`lung-queue blocks --alert` is the first instance.)
4. **Sinks are ports.** The core writes events as JSON lines to a stream the operator names; an exporter (OpenTelemetry, a log shipper, a database) is an adapter outside the core, with a conformance suite like every port. Use OpenTelemetry's field names where they fit (`service.name`, `host.id`, `trace_id`) so an adapter is a mapping, but the core does not depend on the library.
5. **Nothing of ours is in the product** (AGENTS.md, generic and open source): no machine, address, vendor or channel in code or defaults; they are profile data or the operator's command.
6. **Cattle, not pets**: in a cloud fleet a worker host is created and destroyed; its telemetry must name the instance and the host's role, outlive it, and not depend on a file on its disk. So events leave the host as they happen, not as a file read later.
7. **Secrets and prompts are not telemetry.** An event carries ids and numbers and typed kinds; a journal (which holds prompts) is evidence kept by reference, with its own access rule.

## Gaps found today (each is a small item, not a rewrite)
- An outcome has no enqueue time or instance id (latency from enqueue to claim, and per-instance accounting, are not computable from it); the snapshot has `enq_at`, the outcome does not.
- `loop.log` is prose; a tick's facts (idle with how much ready work; skipped for which pressure) are not typed events.
- The scoreboard is a snapshot in the repository, not a time series.
- Costs are in the outcome but not by model class or by profile.
- The alert port exists for blocks only; idle-with-ready-work, a hung tick and a host that stopped ticking are not alerts.

## Direction from the first cloud target (0055)
The first cloud environment is Loamis's stack: typed events go straight to a columnar store (ClickHouse, `ORDER BY (tenant, ts)`), state to Postgres with RLS, real-time fan-out through Durable Objects. These are adapters behind the sink and view ports; the events and the metric functions are what we write now.

## Decide later, with the owner
Self-hosted collector and dashboards or a hosted service; who is alerted and by what; retention; the cloud provider. None of that changes the events, which is the point of deciding the events first. (Decided: the first target is Loamis's stack, 0055.)
