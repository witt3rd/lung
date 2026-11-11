# 0033 — Elastic capacity: one host lifecycle for fixed and elastic hosts

Status: the direction and the staging decided 2026-11-10 (captain); the numbers are DATA and the captain's. Extends 0007 (ports) and 0032 (money: the infrastructure spend fuse joins it).

## The idea
The fleet is fixed (x, mcfeely, chef, et, roger). Demand is not. Cloud capacity (a VPS, AWS, Azure, ...) should join when load needs it and leave when it does not, back to the fixed set, within policy. The theory is provider-agnostic. The pool is already PULL-based (a new host starts a loop and claims; nothing places work on it), a drained host is `pool.off` plus its running items finishing, and a lost host's items re-queue (`lost`), so elasticity is mostly host LIFECYCLE and POLICY.

## Decided
1. **One lifecycle for every host.** `requested -> provisioning -> bootstrapping -> ready -> draining -> terminating -> gone`, plus `unhealthy` and `failed`. A FIXED host is an elastic host with no TTL and a manual provider: it is declared, it starts `ready`, it can drain and be unhealthy, and it can NEVER terminate. The declared set is the floor: scale-down returns to it.
2. **A `Provider` port** (provision with an idempotency token, status, idempotent terminate, list by tag) with a mock provider and a conformance suite (no paid call in any test), and implementations per provider (a CLI, an MCP server, ...). The port is agnostic; a SHAPE catalog (cores, memory, labels, price per hour, preemptible or not) is data.
3. **A pool-host conformance check** decides whether a machine is `ready` (bubblewrap works, the toolchain, queue access, the binary and claim versions, a mock item end to end). A host that fails it does not claim.
4. **A pure `reconcile`**: policy plus the observed TYPED fleet state gives actions (provision a shape, drain a host, terminate a host). The driver only performs them. It is monotone in demand, bounded by a maximum, idempotent and convergent under constant demand (no flapping).
5. **Signals are typed data, never log text**: a host's status row (state, running items, slice pressure, binary and claim versions, heartbeat) in the queue's database; demand per capability from the queue (claimable items and their age).
6. **Policy numbers are named with the harm they prevent**: a maximum elastic host count, an idle TTL, cooldowns, a hard lifetime per elastic host (a provider-native self-destruct, independent of the controller, so a dead controller leaks nothing), and a daily INFRASTRUCTURE spend fuse that nothing extends and that joins the model-spend fuse of 0032.
7. **Drain exports the evidence** (journals, patches, metrics) to a central store before terminating, because a host-local record vanishes with an elastic host. Sessions (0030) need journals reachable from any host anyway.

## What the fixed fleet gains (so the order is inverted: build these for the fixed fleet first)
| elastic need | fixed-fleet problem it solves |
|---|---|
| typed host status | the fleet is checked today by `ssh` and `grep` over a log; a dead loop is found by looking |
| the pool-host conformance check | a detached clone, a partial `.lake` cache and stale binaries have each happened; they are documented, not enforced |
| reproducible host setup | the agent binary and `host.json` are deployed by hand; they belong in fleet-ops with a rolling deploy |
| a `draining` state | the pause, deploy, verify, canary, release procedure becomes one typed operation |
| a central journal and evidence store | evidence is read by `ssh` to whichever host ran an item; sessions need cross-host journals |
| per-host credentials and capped keys | all hosts share one model key |
| heartbeat and dead-man's switch | a host whose loop silently died keeps counting as capacity |

## Open
- Numbers: the maximum elastic hosts, the daily infrastructure fuse, the idle TTL, the cooldowns.
- The first provider (a simple VPS is likeliest; a platform that cannot give user namespaces and our toolchain, such as an edge runtime, is not a fit).
- Preemptible hosts: a lost 40-minute run is redone from scratch, so only with retries, as a shape attribute.
- A baked image or a converge script for bootstrap (a cold toolchain and `.lake` build is far slower than the warm prebuild).
- Where the controller runs; how elastic hosts get least-privilege, short-lived database roles and a tailnet node.
- Sizing demand in expected spend and time from the allowances of 0032 and the router of 0030, once they exist.

## Order
(1) the pure host-lifecycle spec (fixed and elastic); (2) typed host status and `fleet status`; (3) the pool-host conformance check; (4) the central journal and evidence store; (5) binary, profile and rolling deploy in fleet-ops; (6) per-host credentials and keys; (7) the Provider port, its mock and conformance, one provider; (8) the controller with its fuses.
