# 0042: The dispatcher, as two machines over the specified pool

Status: decided 2026-11-13 (group 3 of decision 0041). Goal (owner): the orchestrator running under a dispatcher on every host, with the dispatcher spec-driven and verified like the orchestrator, and lung only its composition.

## What exists and what does not

`LungSpec.Pool` already specifies the pool: `ready` (the host's guard: off switch, draining, CPU pressure under a ceiling, memory under a ceiling, disk and memory floors), `choose` (aging, dependencies, serialisation keys, class gates, deferral to other hosts), and the store's laws as a port (send, claim, renew, finish, fencing by the delivery number, exhaustion, finish idempotent on retry). `pool/lung-q` is the psql implementation of that port; `pool/pool-fold` is a Python copy of `choose`, which is exactly what this decision deletes.

What has no specification is the COMPOSITION: the order of a tick, the supervision of a running item (the lease renewed every beat from a bash sidecar), and what happens when a renewal is refused. Those are `pool/claim`'s dispatcher half, about 200 lines of the 617. The rest of the claim is the worker, which `lung-orchestrate` already replaces.

## Two machines, as for the orchestrator

Both are pure, sans I/O: `step : Config -> State -> Event -> State x List Action`, typed events in and typed actions out, no clock (the tick's `now` and every reading arrive as data), no text.

1. **Tick** (one per `pool/loop` period). Events: the host's readings (`Local`), the snapshot and the outcomes the store returned, the result of a claim (won with message and generation / lost the race / store unreachable). Actions: read the host, read the store, claim THIS id, hand the claimed item to a run, end the tick. A tick ends `skipped(reason)` (the guard said no headroom, off, draining: nothing written), `idle` (nothing to choose), `lostRace` (choose again from a fresh snapshot, no cap, the tick ends when nothing is chosen) or `started`. The store unreachable ends the tick and starts nothing (fail-stop, never a local spool).
2. **Run** (one per claimed item). Events: the beat period elapsed, the renewal's result (renewed / refused), the worker's report, the finish's result, cleanup done, the deadline. Actions: renew (message, generation), stop the worker, finish (the typed outcome), clean up, nothing. A refused renewal means another host owns the item: stop the worker, clean up, report nothing (this is the orchestrator's `leaseLost`). A finish that was refused is not retried as a different outcome. A finish whose reply was lost is retried with the same outcome (the store makes it idempotent).

## What is proved

For the Tick: a claim is only ever for the id `choose` returned; nothing is written when the guard says no headroom; `choose` is consulted only after the guard allows; a tick starts at most one run; a lost race never starts a run. For the Run: the item is finished at most once with at most one outcome; a refused renewal never reports; cleanup happens exactly once whatever ended the run; renewal is requested at every beat while the worker runs and never after the run ended; a typed outcome the worker reported is the outcome finished, unchanged. Non-interference as for the orchestrator: control never depends on the text inside an outcome or a reading. A reference model (`drive`) and generated language-neutral vectors (`vectors/vbm-dispatcher-vectors-1.jsonl`) are the interpreter's checklist, as in `vbm-orchestrator`.

## Where it lives

A new family repository, `vbm-dispatcher` (decision 0038: a port is owned by its caller, shared data in `vbm-work`): it takes `Pool` from lung (its `Class` is the `ChangeClass` of `vbm-work`, so the two lists merge), adds the two machines, the vectors and the wire library. Lung then vendors it as it vendors `vbm-orchestrator`. Slices, each deleting something:

1. The repository: `Pool` moved, the machines, proofs, vectors. Deletes `LungSpec.Pool` from lung.
2. The interpreter in lung, unwired: ports for the host's readings (cgroup pressure, memory, disk, the off switch), the store (`pgmq` through `psql`, the `lung-q` verbs), the clock, and starting `lung-orchestrate`; run against all vectors.
3. `lung-dispatch` behind a host-profile flag, canaried on one host. Deletes, at group completion: `pool/pool-fold`, `pool/lung-q`, the claim's dispatcher half, `pool/loop`.

## What stays data

`BEAT` and `LEASE` seconds, the ceilings and floors, `quantum` and `patience` are the host profile's, never defaults in the machine (AGENTS.md: no numeric default for what a run does).

## Status

Slice 1 (the repository, `vbm-dispatcher` v0.1.0) and the first parts of slice 2 are done, all unwired: the queue port (`Lung.PoolQueue` and the `lung-queue` command, which passes the store's conformance suite, 35 laws, against a real Postgres, and decides "unreachable" by psql's exit code where `pool/lung-q` matched its error text) and the interpreter core (`Lung.Dispatch`: `driveTick` and `driveRun`, which conform to all 28 vectors with mutants that must fail). The host-readings port is on the pool; the beat timer and the worker supervisor (starting `lung-orchestrate`) and the `lung-dispatch` command come next.

2026-11-14: the dispatcher's tick runs as a canary on one host (host profile key `dispatch`).

2026-11-14: dispatch contention test, item first (priority 5).
2026-11-14: dispatch contention test, item third (priority 1).
2026-11-15: the supervised run (`lung-dispatch run`) runs as a canary on one host (host profile key `supervise`).

2026-11-15: the supervised run finished its first item with a typed event (a block, with the exact cost); a landing is next.

2026-11-15: the supervised run takes the worker's typed report from a file it names (LUNG_REPORT_FILE), not from its stdout.

2026-11-15: the supervised run's report file lives in the item's evidence directory, out of reach of the worker's cleanup.

2026-11-15: the supervised run landed an item with its report in a file.

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
