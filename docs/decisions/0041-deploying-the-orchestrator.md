# 0041: Deploying the orchestrator under the dispatcher, in groups

Status: decided 2026-11-13. Goal (owner): the full orchestrator running under a dispatcher across the fleet as soon as possible, with spec-driven, fully verified, well-factored parts, and lung itself only a composition and operationalization project. The sooner a group is deployed and working, the sooner its correctness, time, resource use and stability can be observed and improved.

## The rule that orders the work

Deploy the smallest group that replaces something real, behind a host-profile flag that defaults OFF, on one host first, and observe it before the next group starts. Every group deletes what it replaces. The specifications and their proofs are already in the family (`vbm-work`, `vbm-orchestrator`); what is being built is interpreters and wiring, so the work parallelises across the fleet's workers.

## Groups

1. **The orchestrated worker** (`lung-orchestrate`). The orchestrator's machine drives one claimed item: workspace, agent, judge, lander (validate, then push), cleanup, one typed report. NO reviewers (the machine skips review when none are configured), so the reviewer port is not on this path. `pool/claim` stays the dispatcher for now and calls `lung-orchestrate` in place of its worker/repair/landing section when the host profile says `orchestrate: 1`. Ports: lander, workspace, end-reader, commit (done); agent launcher, judge (next); entry point and a typed trace. Canary on mcfeely, then x, then the rest. Replaces: `pool/claim`'s steps 6-8, `scripts/task`, `WorkerOutcome`.
2. **Reviewers.** The reviewer port and the lander-side reviewer definitions (decision 0039). Turned on per host by data.
3. **The dispatcher.** `vbm-dispatcher` extracted from lung's `Pool`, `ClaimPlan`, `Lease`, `Heartbeat`, `Host`, `HostLife`, `Admission` (second consumer: the orchestrator's host), and a Lean interpreter that claims, leases, heartbeats and starts `lung-orchestrate` per item. Replaces: the rest of `pool/claim`, `pool/loop`.
4. **Capacity, observer, then `vbm-agent`.** Elastic and fixed hosts (`vbm-capacity`); the observer reads the typed trace; the agent is extracted last, once nothing else moves under it.

## What is observed, from group 1 on

Every run writes `trace.jsonl` in its evidence directory: each action the machine asked for and each event that answered it, with the monotonic time and, for the agent, the picodollars spent (the journal's `pc`). From it: time in each phase (prepare, agent, validate, judge, push), repair rounds, cost per landed item, and where a run stopped and why. The outcome event the pool already records keeps its shape and gains the exact cost, so group 1 is comparable with today's pool item by item.

## Rollback

The flag is per host and defaults off. Turning it off returns the host to `pool/claim`'s own path with nothing else to undo. The old path is deleted only when a group has run clean on the whole fleet for a stretch the owner is content with.

## Status log

2026-11-13: group 1 (the orchestrated worker) is running as a canary on one host.
