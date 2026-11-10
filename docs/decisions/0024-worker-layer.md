# 0024 Worker layer: three layers, one rule, doors

## Status

decided (docs only; nothing is wired by this change). The facts are from `docs/worker-survey/2-claim.md` (what `pool/claim` decides), `3-task.md` (what `scripts/task` decides), `4-vocabulary.md` (where the words live) and `5-doors.md` (the doors the worker uses on the agent today); that is the evidence base, and where a survey says a thing is not found this decision treats it as absent.

## Context

Lung already has two layers and calls the third one a script. The rule this decision fixes is one sentence: **a layer talks to the layer below it only through that layer's doors** — never by scraping its stdout, never by signalling a process group it guessed at, never by reading a file the layer below happened to write.

What exists, as measured:

- **The agent core** takes work and may run forever: a chief and a steward have no task, no deadline and no landing, and they are the only two kinds that do (`spec/LungSpec/Chief.lean:14` `namespace LungSpec.Chief`, `spec/LungSpec/FleetEntry.lean:24` `namespace LungSpec.Steward`). Its doors already exist as spec and as verbs: the inbox and steer queues (`pool/inbox` over `inbox_<instance>`, one shared `steer` queue), `lung-agent stop <id>` and `stop-all` (`impl/Lung/Instances.lean:106,114`), `queue.off` / `LUNG_QUEUE=off` (`impl/Lung/Wake.lean:59`), the journal (`LUNG_JOURNAL`, `scripts/task:56`), the heartbeat file `<journal>.beat` (`impl/Lung/Wake.lean:47` `beatFile`), and typed outcomes.
- **A task run** is one brief in a jail with a finish check and a harness commit: `scripts/task`, exit codes 0 verified / 1 check failed / 2 nothing changed or bad usage / 3 could not judge, the in-jail gate `python3 scripts/gate-finish.py --jail` (`spec/LungSpec/FinishCheck.lean` `plan`, `run`, `requireChange`), the harness `git add -A` + commit, the `Agent-Run:` trailer. The same script is used by **both** callers: the steward's crews (`spec/LungSpec/StewardPlan.lean:75` `.startCrew`, `c.script "task"`) and the pool (`pool/claim:222-224`).
- **The pool worker** is the layer around a task run, and it is bash only. `pool/claim` decides item choice and claim, the lease beat, the host resource gate, the preconditions, the outcome kind from the agent's last `report from agent:` line and from the task exit code, landing through the project's lander, the wall/money/calls limits, worktree preparation, the kept evidence and the destroy, and the re-attach sweep. `docs/worker-survey/2-claim.md` says of nearly every one of those: **bash only**, and names the spec that models the laws but is not run by them (`spec/LungSpec/Pool.lean` `choose`, `ready`, `one_winner`; `Store.renew`, `renew_fenced`; `Local`, `Params`). No `spec/` module covers the exit-code/report-line outcome mapping, the keep/destroy/re-attach rules or the lease beat loop.
- **The word `worker` is already taken** and means something else: it is prose for the process or actor running an agent — `spec/LungSpec/Delegation.lean:24` ("What the worker may do", `inductive Autonomy`), `spec/LungSpec/Watchdog.lean:16` field `worker : ActorId`, `spec/LungSpec/Actor.lean:15` "the worker is freed". There is no `Worker` type anywhere in `spec/` or `impl/`.

Because the third layer has no spec, it talks to the layer below it by scraping and by killing:

- it launches `setsid env … timeout --kill-after=20 <wall_s> mise exec -- scripts/task <tid> "<brief>"` and treats the whole run as one process group (`pool/claim:222-224`);
- it reads the outcome out of `$scratch/agent.out` — the last `report from agent: <word>` line, the `[metrics] model calls N` and `[core] usage:` lines, the `finish-check: PASS|FAIL|UNJUDGED` line, the `<journal>.blocked` marker (`pool/claim:227-235`);
- it stops by `kill -TERM -- "-$apid"` on the group it started (`pool/claim:107,225`), and never uses the agent's own `stop`/`stop-all`/`queue.off` verbs, and passes the agent neither `LUNG_QUEUE` nor an inbox (`5-doors.md`: not found).

Three open findings follow from exactly that, and this decision is written to resolve them:

1. **A wall kill reports `calls=0`.** The numbers are parsed from `agent.out` after the fact; a run killed at the wall leaves lines the parser never sees, and the summary says zero calls for a run that made many. The `summary.json` of such a run is a lie about cost.
2. **There is no partial outcome.** `fin()` is one `lung-q finish` per delivery, and a group `TERM` can land before it; the lease then lapses by itself and nobody is told. A claimed item can therefore reach neither an outcome nor a report.
3. **`done-when` is not machine-enforced.** The brief's done-when is prose in a prompt. The finish check tests a change and a gate, not the sentence; nothing in `spec/` reads it.

## Decision

**Lung has three layers, and one rule: a layer talks to the layer below only through that layer's doors.**

### 1. Agent core

Takes work, may run forever: the chief and the steward. No task, no deadline, no landing. Its doors are the **inbox and steer queues**, **stop and stop-all**, **queue.off**, the **journal**, the **heartbeat**, and **typed outcomes**. The core learns nothing about workers, tasks, walls or landing (below).

### 2. Task run

`scripts/task`: one brief in a jail, a finish check, a harness commit, exit codes 0 1 2 3. One implementation, two callers — the steward's crews (`StewardPlan.startCrew`) and the pool worker. It is a layer, not a policy: what it decides is already `spec/` (`Jail.Policy`, `FinishCheck`), and what it does is I/O (worktree, `git`, the python gate).

### 3. Pool Worker

**A new first-class concept with a formal spec, namespace `LungSpec.Worker`.** Two disambiguations, stated once and for the record:

- Lowercase **worker** in `Delegation.lean` and `Watchdog.lean` means the *actor running an agent*. That meaning does not change.
- Capital-W **Worker** is *machinery*, not a fourth role. Decision 0005's vocabulary — chief, steward, crew — is unchanged, and a role is still a profile (0006). The Worker is the thing that holds a queue item, a lease and a worktree; it is never a kind of agent, and no `impl/` code path may branch on it as if it were.

A `Worker.Run` has the lifecycle **claimed → prepared → running → wrapUp → checking → landing → reported → cleaned**. `wrapUp` is a state, not an event: the run is given a chance to say what it did and what remains while it still can.

A Worker owns:

- **claim and lease** — item choice and the one-winner claim, the beat, and the fenced renewal; a refused renewal ends the run;
- **host resource gates** — `pool.off`, load, memory, disk; a failed gate claims nothing and writes nothing;
- **limits** — wall, money and calls, with the **Deadline policy** of `spec/LungSpec/Deadline.lean` (landed, unwired; `Limit.phase` = `run` then `wrapUp` then `stop`, `Phase.join` and `Limit.both` joining seconds against calls);
- **Done (2026-11-10, the first of these doors):** the outcome mapping is no longer read from the agent's report line at all. `pool/claim` runs every item with `LUNG_OUTCOMES=1` and takes the run's typed end from its journal through `lung-agent outcome JOURNAL` (one JSON line, printed by the spec's own `LungSpec.Outcome.outcomeOf`/`toJson`; a journal with no outcome record says `{"outcome":"none"}`); the item's outcome is that record by a table (done and done_with_assumptions → `done`, the task's typed exit then deciding verified / noChange / finishCheckFailed / finishUnjudged; `blocked(kind)` → `blocked(kind)`; `needs_clarification` → `needsClarification`; no record → `blocked(noOutcome)`), and `scripts/task` commits nothing for a run that did not end done. The report line is kept as text a human reads and decides nothing; the `*.blocked` marker is no longer read anywhere (the record carries the stop). Still scraping, for the separate items: the repair feedback and the metrics of a run's wall. **`spec/LungSpec/WorkerOutcome.lean` still states the OLD rule** (the report word first, the exit code only for an unrecognised word, the `.blocked` marker overriding both) and cites `pool/claim:236-251`, lines that no longer exist: it is unwired (no `impl/` module imports it, no ledger claim cites it), so it gates nothing, but it is a false statement about the product and must be rewritten to the table above (the record and the exit code as its only inputs) as its own change.
- **the outcome mapping** — from the task exit code and the agent's typed outcome to `Pool.Outcome` / `BlockKind`. There are two typed vocabularies and no function between them: `LungSpec.Outcome` is how a *run* ends (four tags, eleven blocked kinds, the `finish` tool, in the journal; decision 0020, `LUNG_OUTCOMES`), `Pool.Outcome` is how an *item* ends (`spec/LungSpec/Pool.lean:79`), and the mapping from exit code and the run's typed end to the latter is bash only, with `spec/LungSpec/WorkerOutcome.lean` stating the table it implements (unwired: no `impl/` module calls it, so the bash and the spec can drift, and only a reader compares them);
- **landing** — through the project's own lander (`scripts/land-direct`, or the project's `.landers` entry), never by its own merge;
- **evidence** — the kept directory: journals, `agent.out`, `summary.json`, `change.patch`;
- **cleanup and re-attach** — destroy exactly once, and the sweep that finds a dead worker by its pid and destroys its leftovers.

### Obligations (theorems the spec must state and prove)

1. **Exactly one outcome.** Every claimed item reaches exactly one outcome, or its lease lapses. No claimed item reaches two, and none reaches none while a lease is still held.
2. **Evidence on every exit path.** Every exit path — verified, check failed, unjudged, timeout, lost lease, failed gate — keeps its evidence before the run is cleaned.
3. **Cleanup runs exactly once.** Destroy is idempotent and its effect happens once per run, whether the run ended by itself, by stop, or by re-attach.
4. **`wrapUp` always comes before `stop`.** No path reaches `stop` without having passed `wrapUp` — which is what makes a partial outcome possible at all.
5. **The worker never writes outside its worktree and its scratch.** The worktree and the scratch directory are the only writable surfaces a run has.

### Doors the Worker must add

The Worker of today launches `scripts/task` as a process group, scrapes the report from `agent.out`, and kills the group. Each of the three is a missing door, and the fix is the door, not a better scraper:

- **An inbox per agent**, so that `wrapUp` is an ordinary message on an existing door (the inbox and steer queues) rather than a signal. This is what turns finding 2 into a typed partial outcome.
- **Typed outcomes on `LUNG_OUTCOMES`, read from the journal** instead of from stdout. The flag and the vocabulary already exist (`spec/LungSpec/Outcome.lean`, decision 0020, `LUNG_OUTCOMES`; off by default, solo coders only, and the chief and steward end in their own reports) and the outcome is already stored in the journal; what is missing is the Worker reading it there. With that door the `report from agent:` scrape and the `[metrics]` parse both go away, and finding 1 (`calls=0` after a wall kill) goes with them: numbers read from the journal are the numbers that were written, and a `wrapUp` that had no chance to type its end is wrapped `blocked` by the harness rather than lost (the `budget`/`noFinish` kinds are the harness's own).
- **`stop` instead of a group `TERM`** — `lung-agent stop <id>`, the verb that already exists, so a run is stopped as a run and not as a pid.

## Consequences

- `pool/claim` and `scripts/task` become **implementations** of the spec: boundaries that only do I/O. The deciding code now in bash — the outcome mapping, the keep/destroy/re-attach rules, the limits, the lander choice — moves into `spec/`, where it can be proved.
- The core learns nothing about workers, tasks, walls or landing. Nothing in the agent core's doors changes; the Worker uses them.
- Finding 1 (`calls=0` on a wall kill), finding 2 (no partial outcome) and finding 3 (`done-when` prose) are resolved by the doors and the `wrapUp` obligation, not by patching the scrape.
- Until the wiring lands, the bash keeps deciding. The spec change lands first and unwired (imported by no `impl/`), the wiring arrives behind a flag defaulting **off**, and the bash is retired only at zero references (expand-and-contract).
- The `Deadline` module stops being unwired: it becomes the Worker's limit policy, so `run`/`wrapUp`/`stop` is one vocabulary for a wall, a budget and a call rate.
- `LungSpec.Outcome` (how a run ends) and `Pool.Outcome` (how an item ends) get a **proved** function between them, in the spec, instead of the bash `case` statement that stands in for it today.
- `done-when` becomes machine-checkable only by the Worker reading it through a door; the finish check stays the gate it is.

## Slices

Each small, in this order.

1. **Unwired Worker spec.** `spec/LungSpec/Worker.lean`: `LungSpec.Worker`, the `Worker.Run` lifecycle, the doors, the outcome mapping from task exit and agent report to `Pool.Outcome`, and the obligation theorems of the list above. Imported by no `impl/`.
2. **Conformance suite against `pool/claim` with the mock worker.** The spec's laws run against the current bash through the mock worker, so the spec is checked against what exists before anything is wired.
3. **Add the doors.** Inbox per agent, typed outcomes on `LUNG_OUTCOMES` read from the journal, `stop` in place of the group `TERM`. The `report from agent:` scrape and the `[metrics]` parse are deleted only when the doors carry the same facts.
4. **Wire `pool/claim` to the spec**, behind a flag default **off**; `scripts/task` stays the task-run implementation it is.
5. **Retire the bash decisions.** The outcome mapping, the keep/destroy/re-attach rules and the limits are deleted from bash at zero references, and `docs/` says so.
