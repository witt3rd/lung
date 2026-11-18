# 0057: interactive work, faster than the claim tick

Status: proposed (2026-11-18). Builds on 0056 (two uses: builder and runtime) and 0029/0053 (wake events). The owner asked how to solve it for the local fleet and for Cloudflare.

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

## What we will not do
Lower the poll to a second: it spends load for a median it cannot beat, and it does nothing for parts 2 and 3.

## The port
`wake` is an optional capability of the queue port: `subscribe(queue, lane)` yields hints. Adapters: none (the poll, today), LISTEN/NOTIFY, the hub's WebSocket. Conformance: a send yields a hint (the suite allows a deadline; the product does not depend on it). `LungSpec.Wake` states what a host does with a hint (tick now; never trust it); `LungSpec.Lanes` states reserved capacity.

## Order (small items)
1. `LungSpec.Wake`; the notify in `lung.sql` with a conformance case. 2. The listener and the tick wake behind a profile flag. 3. `LungSpec.Lanes` (reserved capacity and the lane's claim). 4. The warm instance and the light executor profile (a study first). 5. The hub adapter, with the Cloudflare deployment. A latency target per lane is the OPERATOR's data, never a default of ours.

## Not decided here
Which items are interactive (a field of the item, set by whoever sends it: `lane`); the reserved capacity per host; whether warm instances are shared across tenants (the isolation of 0056 says no).
