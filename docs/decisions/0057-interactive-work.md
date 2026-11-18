# 0057: interactive work, faster than the claim tick

Status: proposed (2026-11-18; amended the same day with the owner's question on spawning on demand). Builds on 0056 (two uses: builder and runtime) and 0029/0053 (wake events). The owner asked how to solve it for the local fleet and for Cloudflare.

## Measured
Enqueue to first claim, 75 first claims in the pool's queue on 2026-11-18: **median 10.9 s, p90 41 s, minimum 0.2 s, maximum 181 s.** The median is what a 20 second poll predicts (a uniform wait of 0 to 20 s); the 0.2 s minimum shows the claim itself can be instant; the tail (p90) is waiting for a host with headroom, which is a different problem (capacity, and until today memory: oomd killed the pool loop twice that morning, which left two items `exhausted`, unseen).

## The delay has four parts
1. **Wake**: the time until some host looks (the poll: up to 20 s, mean 10 s).
2. **Capacity**: the wait for a host whose headroom gate admits a claim.
3. **Instance start**: preparing the workspace (clone, worktree, build cache, jail) and booting the agent; minutes for a builder item, but an interactive answer needs almost none of it.
4. **The model**: not ours.
A farmer waiting on an answer cannot pay parts 1 to 3. They are three separate remedies.

## Rule: a wake is a hint, never the arbiter
The SQL claim with its lease and fencing stays the single source of truth for who runs an item. A push says only "something is ready": a lost hint costs the poll interval, never a duplicate or a lost item. Everything below is an optimisation behind that rule, so correctness never depends on it.

## Local fleet (one Postgres, hosts we run)
- **Wake**: `lung.send` raises `pg_notify`; each host runs one small listener on a session connection (`lung-wake`) that triggers an immediate tick (the tick already exists and already decides everything); the poll remains as the safety net and can relax (a profile value) because push covers it.
- **Capacity**: a LANE for interactive items with RESERVED capacity (a profile value: slots and memory held back from batch work), whose claim does not wait behind the batch pressure gate.
- **Instance start**: a pre-started instance per reserved slot (profile and memory attached, the model connection warm) waiting on the wake; and a light executor for profiles whose tools cannot write (retrieval, calculators, answering): no worktree, no jail, no git.

## Cloudflare (the first cloud deployment)
Workers cannot run a Lean build, so worker compute stays on machines or containers; what Cloudflare adds is the HUB. (Every statement about the platform below is an assumption marked VERIFY ON DAY ONE.)
- **Hub as the wake and dispatch adapter**: one Durable Object per tenant (or queue) holds an OUTBOUND WebSocket from each connected worker instance (no inbound ports on workers). The API Worker writes the item to the queue (SQL, authoritative) and tells the hub; the hub pushes `ready(item)` to a connected worker with a free interactive slot; that worker claims through SQL as always. The answer returns as the item's outcome, through the database to the hub, to the console over WebSocket. Push latency is the network's.
- **Light profiles at the edge** (later, only if it earns its place): an interactive agent whose tools are retrieval and calculators could run in an edge container; builder work never does.
- VERIFY: container cold start, Durable Object WebSocket hibernation, how a Worker or Object reaches the database (Hyperdrive), the limits on connections per Object.

## The owner's question: why not spawn a worker on demand, with no polling at all?
**Answer: that is the right primary model in the cloud**, and it unifies the local and cloud designs. Work arrives in the inbox (the queue); the arrival itself causes an instance to exist; the instance runs ONE item to its end and exits (scale to zero). Polling disappears from the hot path.
- **Two modes of the executor port.** RESIDENT: hosts that pull (today's fleet: a loop that polls). SPAWNED: an instance per item, pushed. They are one model: a resident host is a spawner that creates a transient scope for each item (it already does, decision 0051) and learns of work by polling; spawn-on-ready replaces the polling with the arrival itself.
- **The hook.** The queue port gains an optional capability `onReady`: when an item becomes ready the queue calls an operator-chosen hook (a database notification, a webhook from the database, the producer itself, which knows it just sent). A SPAWNER receives it, admits or refuses (the project's charter: budget, and the operator's caps: `LungSpec.Pace`, `Charter`), and asks the executor adapter for an instance with an IDEMPOTENT spawn key (item id and delivery), so the hook may fire twice.
- **Correctness does not depend on the spawn.** The instance still CLAIMS its item through the SQL claim (lease and fencing): a duplicate instance finds nothing to claim and exits; a lost spawn leaves the item ready. A slow RECONCILER (the only timer, a safety net and not the hot path) spawns for any ready item that has no live instance. That is the whole rule `LungSpec.Spawn` states.
- **What can be spawned.** In Cloudflare a Worker cannot run a Lean build (no process, no disk, CPU limits), so the SPAWNER is Cloudflare and the INSTANCE is whatever the executor adapter creates: a container Cloudflare runs if its limits fit a builder (VERIFY ON DAY ONE: memory, disk, wall time, cold start), or a machine or container of any other provider by its API. Builder items run minutes to hours with a warm build cache, so the spawn cost is noise; an image with the toolchain and dependencies built in is what makes a cold instance cheap.
- **Durable or warm is the optimisation the owner expected.** For INTERACTIVE items the cold start matters: keep a warm instance, or a durable one (a Durable Object that holds the session's state and journal while tools run in short-lived instances). A durable agent session is the cloud form of the reserved lane and the pre-started instance above.
- **Far option, noted not planned:** the agent core is a pure state machine driven by effects; compiled to WebAssembly with a JavaScript effect interpreter it could run inside an edge Worker for light profiles (retrieval, calculators). That is a different adapter of the same port, and only if it earns its place.
- **What we keep from the first design:** the rule that a hint is never the arbiter; the hub idea survives as ONE way to deliver the hook and to push to resident workers.

## What we will not do
Lower the poll to a second: it spends load for a median it cannot beat, and it does nothing for parts 2 and 3.

## The port
`wake` is an optional capability of the queue port: `subscribe(queue, lane)` yields hints. Adapters: none (the poll, today), LISTEN/NOTIFY, the hub's WebSocket. Conformance: a send yields a hint (the suite allows a deadline; the product does not depend on it). `LungSpec.Wake` states what a host does with a hint (tick now; never trust it); `LungSpec.Lanes` states reserved capacity.

## Order (small items)
1. `LungSpec.Wake` and `LungSpec.Spawn` (admission, idempotent spawn key, reconcile); the notify in `lung.sql` with a conformance case. 2. The listener and the tick wake behind a profile flag. 3. `LungSpec.Lanes` (reserved capacity and the lane's claim). 4. The warm instance and the light executor profile (a study first). 5. The hub adapter, with the Cloudflare deployment. A latency target per lane is the OPERATOR's data, never a default of ours.

## Not decided here
Which items are interactive (a field of the item, set by whoever sends it: `lane`); the reserved capacity per host; whether warm instances are shared across tenants (the isolation of 0056 says no).
