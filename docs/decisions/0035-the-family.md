# 0035: lung is an assembly of the vbm family; the dispatcher and the orchestrator

Status: accepted 2026-11-11 (owner). The public design is `vbm/docs/family-design.md` (landed 26becc5); this record
is lung's side of it: what lung maps to, what it deletes, and the rules it adopts.

## Decision

1. **Two machines, factored out of `pool/claim`.** The DISPATCHER manages one host's work (load, capacity, claim,
   lease, heartbeat, hand-over). The ORCHESTRATOR runs one task end to end: worker agent, then lints and tests
   (back to the worker on failure), then reviewer agents built from the lander's definitions (back to the worker on
   criticism), then close-out (land, typed outcome, evidence). A worker and a reviewer are roles of the one agent
   (0006), a role being data.
2. **The lander defines, the orchestrator runs.** vbm-land holds the project's principles, reviewer definitions and
   checks as data and performs the landing step. It runs no agent. This SUPERSEDES the placement in 0031 (a
   post-tier1 hook): the hook is removed (9846ca7). 0031's reviewer itself (read-only jail, typed `report_findings`,
   `fix` blocks, unreachable reviewer means a typed block) stands; only WHO starts it changes.
3. **Sessions stay.** The orchestrator cycles the worker with feedback by continuing its session (0030); that is
   the mechanism, not an alternative to it.
4. **Packages** (one repo each, created when the spec is ready and a second consumer exists): `vbm-work` first,
   then `vbm-orchestrator`, then `vbm-dispatcher`; judge, money, route and host are extracted when a second consumer
   appears; the agent core last. Lung ends as the assembly: the agent core plus bindings for the queue, the jail,
   git, vbm-land and the model provider.
5. **Release tags and a vendored, offline closure** for every package (spike first: M1 of the design).

## Where today's specifications are expected to go (CANDIDATES: each is confirmed by reading it when its package is specified)

- `vbm-work`: Outcome, OutcomeEnd, RunEnd, WorkerOutcome, the ends of Session.
- `vbm-orchestrator`: Worker, Lander (the port), ReviewWire, FinishCheck, Gate, Settle, the missing cycle.
- `vbm-dispatcher`: Pool, ClaimPlan, Lease, Heartbeat, Host, HostLife, Admission, Schedule, WorkItem.

## Deletions this commits to (each when its replacement lands)

`pool/claim` (as a script), `scripts/task`, the shell session and repair-round code in the pool, the feedback grep,
the per-host `prep` commands, the `LUNG_BUDGET` units.

## Rules adopted (vbm guideline `logic-lives-in-the-spec`)

Logic lives in a Lean specification; scripts bind ports and decide nothing; a new file in `scripts/` requires
deleting one; behaviour lands its spec first; a temporary patch is allowed only when something is losing money or
doing damage now, is labelled `TEMPORARY(until: <what replaces it>)`, and is listed in `docs/temporary.md`.

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
