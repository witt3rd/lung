# 0070: The cloud factory: Loamis is built by lung in the cloud only, supervised from one machine, with the whole record visible

Status: proposed (2026-11-21; the owner: "we do NOT want local development on Loamis: cloud development only, using lung. The accounts exist (Cloudflare, Supabase, ClickHouse, OpenRouter); none of the services do; lung needs more work to run in a pure cloud; and you need maximum visibility into what it is doing so you can keep fixing lung"). Builds on 0053 (the project as data), 0054 (observability), 0055 (the first cloud target), 0069 (builds cached by content).

## The goal
1. **Loamis is developed only in the cloud.** An item is enqueued, claimed by an ephemeral worker in the cloud, built, gated and landed on `Loamis/loamis` without any machine of ours in the path. Nobody builds Loamis on a desktop or on our fleet; the repository is read, never compiled, on roger.
2. **It is the first real test of lung and the `vbm-*` libraries in a pure cloud**, and it is meant to make lung better: a cloud profile is DATA (nothing of ours in a default, AGENTS.md "generic and open source"), so what is learned improves lung for any operator.
3. **The supervisor sees everything.** One agent on one machine (roger) supervises and fixes lung. It must be able to reconstruct any run from storage alone, and to follow one live, without asking a host, because there is no host to ask.
4. Not in scope: moving lung or `vbm-*` development (they stay on the local fleet); deploying the Loamis product; multi-tenant production.

## What exists today (checked 2026-11-21, read-only; no secret printed)
| account | state |
|---|---|
| ClickHouse Cloud | one service named `Loamis` (AWS us-west-2, idle) in org `Loamis`; the management API key works; **no database user is known to us** (a management key cannot run SQL) |
| OpenRouter | a key that works, **with a $50 limit and $0 used**: a hard ceiling on the whole factory, so a policy decision |
| Cloudflare | a `cfk_…` credential that the API rejects as a bearer token (`Invalid API Token`): its type, the account id and its permissions are unknown; nothing observed provisioned |
| Supabase | keys present, **no project URL or reference** anywhere we hold, so nothing could be probed |
| GitHub | org `Loamis` (owners `donald-loamis` and `DataDann`); the repository, its two rulesets and its write path are verified |
| Secrets | doppler project `loamis` (configs `dev` and `dev_personal` hold the keys; `stg` and `prd` are empty) |
Lung is ready in part: the queue is a `psql` boundary over pgmq SQL (`pool/lung.sql`), so it ports to a Postgres that has pgmq; the typed read model `FleetView` and the typed journal reader `ChatTrace` exist; the executable footprint is being cut from about 115 MB to a few; the content-addressed build cache (0069) exists.

## The ports and where each goes (the services are data)
| lung port | the local fleet | the cloud factory |
|---|---|---|
| work queue, leases, inbox | pgmq on one Postgres, `psql` | Supabase Postgres with pgmq: the same SQL, a role per worker |
| evidence: journals (they hold prompts), reports, kept patches, stdout and stderr | files on each host | Cloudflare R2, one prefix per run, append-only chunks, the journal's hash chain verified on arrival |
| telemetry: typed events | prose logs and journals | typed events to ClickHouse, sort key `(tenant, ts)`, batched, with a counted-loss event (never a silent drop) |
| worker compute | five machines | ephemeral containers, one item each, destroyed after: PROVIDER NOT DECIDED (a spike decides, step S3) |
| model calls | OpenRouter | OpenRouter, unchanged |
| landing identity | an ssh key on a host | a GitHub App installation token limited to `Loamis/loamis`, minted per run, held only by the lander |
| secrets | doppler | injected into the container by the supervisor at start; doppler stays the supervisor's own |
| supervisor | ssh into hosts | read-only credentials to ClickHouse, R2 and Supabase; no ssh anywhere |

## Visibility: what the supervisor must be able to do (each is a requirement with a test)
- **V1 A flight record per run, reconstructable from storage alone:** enqueue, claim, prepare, every agent round, every gate step, land or outcome, with times, the instance id and the image digest.
- **V2 Typed events for every state change** and for: each tool call (name, duration, exit code, result size), each model call (model, tokens, cache, priced cost, latency), each gate step (name, seconds, exit, typed summary), each lease event (claim, beat, lapse, reap), a RESOURCE SAMPLE (memory, CPU, disk of the worker's process group at an interval the profile names) and every infrastructure failure with its REASON from the provider (out of memory, timeout, evicted, exit status).
- **V3 The whole journal is kept** (it is the evidence, prompts included), complete per run, hash chain checked; only the supervisor identity may read it (0054 principle 7: prompts are not telemetry, they are evidence by reference).
- **V4 Verbatim stdout and stderr per run**, for people and for the supervisor; never parsed by code (AGENTS.md: no heuristics).
- **V5 Typed answers, computed by proved functions in `spec/` (0054 principle 2):** what is running now; what is stuck and why (a typed block kind); cost per item and per hour; queue depth and enqueue-to-claim latency; failure taxonomy; gate step timings; cache hit rate; start-to-first-model-call latency of a worker.
- **V6 A live tail** of one run and of the whole fleet.
- **V7 Alerts are a function of typed metrics plus a port** that delivers an item to the supervisor's inbox: never a threshold on prose.
- **V8 No failure is silent and no failure needs a host:** a worker that dies leaves an event naming why; the lease reaper stops what it started (the orphan and the held build lock found on 2026-11-21 are exactly the failure this forbids).
- **V9 Every lung change is attributable:** the image digest and the lung commit are in every event, so the supervisor can compare behaviour before and after a fix.

## What lung must learn (spec first, then the port, each a small item)
1. **Worker as cattle:** claim one item, run it, report, exit; the lease is the only liveness (no host-local state); the container IS the process scope, and its end ends everything it started.
2. **Evidence and telemetry sinks as ports** with conformance suites: R2 (chunked append, verify, resume) and ClickHouse (typed schema from the spec, batching, backpressure that never blocks the agent, a counted loss).
3. **The queue on Supabase:** connection mode, a role per worker, the pgmq extension, the region; `lung-queue` and `fleet-view` working from roger against it.
4. **The jail without a host sandbox:** the container as the jail (no push credentials inside the agent's view, a read-only repository where the item allows), and the lander (which holds the push token) as a separate phase; keep the user-namespace sandbox where the provider allows it.
5. **Caches as data:** the Lake artifact cache, the package store and the toolchains restored before a run and saved after, content-addressed so concurrent workers cannot corrupt each other; or baked into the image.
6. **A small, pinned, reproducible image:** the executable footprint fix is a precondition; the toolchain versions pinned; the digest recorded (V9).
7. **The GitHub App landing path** and its token lifetime.
8. **Supervisor tooling:** `lung-trace RUN` reconstructs a flight record; `fleet-view` over the cloud stores; a tail.
9. **Spend as data:** the OpenRouter key limit is the factory's ceiling today; per-run fuses stay opt-in as everywhere; the supervisor sees cost per run live.

## The sequence (every step ends with a test that can fail; nothing is done until a real item ran)
- **S0 Provision (the owner and I):** a Supabase project with pgmq; a ClickHouse database user, database and the event table; a Cloudflare token with R2 and the chosen compute; a GitHub App on the `Loamis` org; the doppler `loamis` configs; the OpenRouter policy. Exit: each credential verified by a read-only probe from roger.
- **S1 Visibility first, on the LOCAL fleet:** the telemetry schema, the sinks and the flight-record reader, exercised by today's pool before any cloud compute exists. Exit: a local run, chosen at random, is reconstructed completely from ClickHouse and R2 by roger, and a deliberately killed worker's reason is in an event. We trust the instrument before we put the cloud on it.
- **S2 The queue on Supabase:** local workers claim from it. Exit: the pool runs a day against Supabase with no change in landings.
- **S3 The compute spike:** the smallest container that runs `lung-agent` and `lung-work` on a trivial item. It measures: user namespaces available or not, the memory ceiling, start latency, image pull time, egress, price per hour. The result is recorded and the provider decided (the owner's research feeds it).
- **S4 The walking skeleton:** one docs-only Loamis item, enqueued from roger, claimed by an ephemeral container, built, gated, landed on `Loamis/loamis` by the App token, with a complete flight record. Exit: roger explains every second of it from storage.
- **S5 The heavy path:** a Lean item (the `ConsoleSpec` build) with the cache; a worker killed mid-run; a lease lapse and retry with no orphan. Exit: wall time and peak memory measured against the local fleet, and the kill leaves nothing behind.
- **S6 Parallelism and cost:** N concurrent workers, cost per landing against the local fleet's (about $0.74 in a calm window), the typed dashboards.
- **S7 Cutover:** the console is fed from the cloud stores; Loamis development happens only there.

## Owner decisions (inputs, not defaults)
D1 the compute provider (after the spike); D2 the factory's spend: the $50 key limit and whether workers get fuses; D3 a GitHub App versus a deploy key; D4 retention of journals (prompts) and ClickHouse TTL; D5 who may read the journals; D6 environments (only `dev` now).

## Consequences
Lung stops assuming a host: its liveness, evidence and telemetry leave the machine as they happen. The supervisor's tools become the product's own typed read model, not a login. The local fleet remains the place where lung and `vbm-*` are built, and is the control that tells us whether a cloud problem is lung's or the provider's.
