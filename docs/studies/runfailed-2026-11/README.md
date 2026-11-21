# Why runs end `blocked/runFailed` in about two seconds: a study of the producers, and the typed cause that would name each one

Status: a study (documents only). **Step 1 is only half done, and the half that is missing is the measurement.** The distribution, the first and last occurrence of each cause and the infrastructure/defect split over 14 days were NOT measured: the author's sandbox could reach neither the pool's `outcome` table (no database server, no credentials) nor any fleet host (no route for ssh), and the only run directories on the machine were three scratch directories of the author's own worker, none of them a `runFailed` (section 5). Nothing below is invented to fill that gap. What the study does give, from reading the code and specs named in section 7, is:

1. every place in the product that can write `blocked/runFailed` (the producers, section 2), so the set of possible causes is closed and known;
2. which of them leave a typed trace today and which leave the cause only in prose (section 3), which is the finding that answers "the outcome says only `runFailed`";
3. the read-only procedure that classifies every row of the last 14 days from typed data alone, with the queries (section 4), ready to run by whoever holds the owner role;
4. the design of `RunFailedCause` and where it is recorded (section 6), and the fixes, in the order the producers suggest (section 8).

The expected result, to be confirmed by section 4: **a two-second wall time is a failure in the worker's SETUP, before the agent's first model call, and the setup's cause is today lost on the way to the outcome.** Everything in sections 2, 3 and 6 is a statement about code; everything about counts is marked UNMEASURED.

## 1. What the observation says, and what it does not

41 outcomes `blocked/runFailed` in 7 days, median wall 2 s, 10 to 15 a day on Nov 18 to 20, 4 in the last 24 h with no host recorded (as given in the item; not re-measured here). Two seconds is shorter than one model round trip, so the run did not get to do work: the end came from the worker's setup, from the supervisor, or from the queue, not from the agent. "No host recorded" is a second typed clue (section 3, row P3).

## 2. The producers: every way a `blocked/runFailed` is written

`runFailed` is a kind the harness writes and a model never can (`Outcome.parse_byModel`, `Kind.byModel`). So every row has one of these producers (file and function named so each can be checked):

| id | producer | when | what the outcome carries today |
|---|---|---|---|
| P1 | the worker's pool end: `WorkMain.endWith` writing `WorkOutcome.poolEnd kind` | a setup step of `lung-work run` failed: `badProject`, `noRepoForProject`, `repoUnreadable`, `worktreeFailed`, `prepFailed`, `buildFailed` (the gates of `WorkSteps`, kinds from `WorkSetup.failKind`), and `badItem` (the item or profile gave no plan, or a bad repository URL) | `{"outcome":"blocked","kind":"runFailed","reason":"the pool ended the item: <word>"}`. The step's word is in the reason **text only**. Rounds, calls and spend are absent (no agent ran). |
| P2 | the same claim's older close, `WorkOutcome.closeJson` | a block whose kind is outside `specKinds` (`noChange`, `timeout`, `taskFailed`, `noOutcome`, `finishCheckFailed`, ...) | `runFailed` with the reason `the pool ended the item: blocked (<kind>)`: the real kind in the reason text only |
| P3 | the queue's reaper, `lung.reap` in `pool/sql/lung.sql` | an item delivered `retries + 1` times whose lease lapsed every time (the worker died or the host went away) | `{"outcome":"blocked","kind":"runFailed","what":"the item lost its lease on every delivery (the worker died)","rounds":0,"calls":0}`, written by whichever host claimed next; the host is the last holder from `lung.hold`, else the reaper's own. There is no `wallS`, no `reason`, no `project` in it |
| P4 | a harness-classified failure of the model call: `Outcome.ofFailure` | a `FailureKind` that is not `budgetExhausted`, `providerStall`, `auth`, `forbidden` or `quota`: `contentPolicy`, `refusal`, `overflow`, `config`, `provider`, `doomLoop`, `interrupted`, `oversized`, `notAccepting`, `queueFull`, `off` | `runFailed` with the reason `the run failed: <failureName>`: the typed `FailureKind` is in the journal's report payload, but the outcome keeps it only as words |
| P5 | a commit that failed after a done end: `AgentEnd.afterCommit`, `OrchestrateAgentRead.finished` | git could not commit the agent's change | `runFailed`, reason `the change could not be committed: <error>`; no commit |
| P6 | the resubmission of a `runFailed`: `Requeue` | a `runFailed` is sent once more under `<id>-retry`; the retry may block again | a second `runFailed` row for the same work; a count of rows over-counts the work (section 4, query Q3) |

A worker that dies without writing a report writes no outcome at all (`workerGone` is a supervisor event, `DispatchRunRead.exitEvent_none`, and the telemetry audit note N5 says it is in memory only): that item surfaces later as P3. This is the only path by which an infrastructure death becomes a `runFailed`, and it is the one with no cause (a reboot, a kill and a full disk look the same).

P1 and P2 are the two-second producers: they end before `lung-orchestrate` is started. P3 can be as fast or as slow as the lease. P4 and P5 happen after at least one model call or one commit attempt, so they cannot be two-second runs.

## 3. What is typed today and what is only prose

For each producer, which typed field names its cause, by the rule of AGENTS.md (typed data or an exit code, never a reading of prose):

| producer | cause as a typed field today | cause only in prose | the typed field that would have named it |
|---|---|---|---|
| P1 | none in the outcome. On the host, the run record `runs/<id>/` is written step by step (`WorkMain.recordMade`: `project`, `repo`, then `branch` and `scratch`, then `work` and `base`), and the scratch holds `prep.log`, `build.log`, `orch-spec.json`, `orch.err` only if that step was reached. The files present are a typed record of the **stage reached** (a fact about the file system, not a reading of text), but not of why the stage failed | the step word, in `reason` | the `WorkSetup.Step` and its `failKind` and the exit code, as fields of the outcome (section 6) |
| P2 | none | the real kind, in `reason` | the same `cause` field; the claim's old table is retired as the lung-work path replaces it |
| P3 | the row's own shape: it has `what`, `rounds` 0, `calls` 0, no `wallS` and no `reason` | `what` (one fixed sentence) | `cause = leaseLapsed`, plus the delivery count and the last holder; and, to say WHY the lease lapsed, the supervisor's `workerGone`, deadline or `renewRefused` events, which today are not emitted (telemetry audit N5) |
| P4 | `FailureKind` in the journal's report payload (the `.failure k` constructor) | the outcome's reason | `cause = agentFailed (kind)` copied from that payload |
| P5 | none | the git error | `cause = commitFailed` with git's exit code |
| P6 | the id's suffix `-retry` (an id convention, not a field) | none | a `retryOf` field (the original item id) |

Consequences, stated as the rule requires:

* **For P1 and P2 the cause is UNKNOWN by the typed rule** in every row of the pool's `outcome` table: the cause of a setup failure is in prose only. That is the whole of the "says only `runFailed`" observation. The remedy is to add the typed field (section 6), not to read the reason.
* The classification of a *kept run directory* can use the stage-reached files (P1) and the orchestrator's `trace.jsonl` events (typed, a JSON object per event), and the exit codes the supervisor holds; none of these says why a step exited non-zero.
* "No host recorded" is a property of the row's body, not of the table (the table's `host` column is `not null`, it is the database session's role). A body with no host and no `wallS` fits P3 (the reaper's body is built in SQL and carries neither). A body that carries a `wallS` of 2 cannot be P3. **This is a hypothesis for section 4 to test, not a finding.**

## 4. The procedure that classifies every row of the last 14 days (read-only; to be run by whoever holds the owner role and ssh to the hosts)

No new tool is needed; the owner role reads the `outcome` table and each host's `kept/<id>/` is read by `ls` and `jq` over typed JSON (never `grep` of a log).

Q1, the population and its producer by the row's typed shape (the shape tests are on JSON keys, not on text):

```
select o.q, o.msg_id, o.gen, o.host, o.at,
       (o.body ? 'what')                       as has_what,        -- P3 shape
       (o.body ? 'wallS')                      as has_wall,
       o.body->>'wallS'                        as wall_s,
       o.body->>'rounds' as rounds, o.body->>'calls' as calls,
       o.body->>'project' as project, o.body->>'id' as item
from lung.outcome o
where o.body->>'outcome' = 'blocked' and o.body->>'kind' = 'runFailed'
  and o.at >= now() - interval '14 days'
order by o.at;
```

Q2, the distribution by producer shape and by day: group Q1 by `(has_what, has_wall)` and `date_trunc('day', at)`. Rows with `has_what` are P3; rows with a `wallS` are the supervised path (P1, P2, P4, P5), told apart as follows. A row with `calls` 0 is a run that made no model call (P1 or P2); a row with `calls` above 0 is P4 or P5. The cut is the harness's own typed count, not a threshold on the wall time.

Q3, the retries: for each row whose id also appears as `<id>-retry`, count the pair once (P6), so "41 outcomes" becomes "N distinct items".

Q4, the first and last occurrence of each class: `min(at)` and `max(at)` over each group of Q2.

Q5, per host, over the kept directories (`LUNG_HOME/kept/<id>/` and `runs/<id>/`, which lung-work removes at the end: only `kept/` survives): for each id of Q1, record by existence which of `project`, `repo`, `branch`, `scratch`, `work`, `base` (in `runs/`, if it survived), `prep.log`, `build.log`, `orch-spec.json`, `orch-report.json`, `orch.err`, `report.json`, `summary.json`, `trace.jsonl` and `journals/` are present, and the last typed event in `trace.jsonl`. The result is the **stage reached** per row. The cause is then: the stage after the last one reached is the step that failed (P1), by `WorkSetup.order`. Where only the stage is known and not the reason, the row is counted by its stage and its *cause stays UNKNOWN*; the study lists the stage as the finest typed fact.

Infrastructure versus the harness's own defect, by the typed class that section 6 gives each cause (and today by producer, because that is all that is typed): P3 and the stages `repo`, `cache`, `prep`, `build` that fail on a missing credential, a full disk or a lock are infrastructure; `badProject`, `badItem`, `commitFailed` and a plan refused for a profile that does not hold are the harness's or the operator's data. To say which of a P1 `worktreeFailed` is a stale branch name (a defect of the branch-naming step: `WorkPlan.branchOf` takes the first free name) and which is a lock or a full disk, the exit code and git's own typed error are needed, and neither is kept (section 6 adds them).

## 5. What the author could and could not read

| source | result |
|---|---|
| the pool's `outcome` table | NOT READ: no database server reachable from the sandbox, no credential |
| fleet hosts' `runs/` and `kept/` | NOT READ: no route for ssh from the sandbox |
| this sandbox's scratch directories (`lung-run.*` under the temporary directory, 3 of them) | READ. They are this worker's own runs: two ran an agent through many rounds (not failures); one holds a single line, `fatal: a branch named 'agent/<task>' already exists`, 103 bytes, written on Nov 19 at 17:51 (its writer is not identified here) with a lander feedback file beside it. It is one instance of a setup end in the same few seconds (a branch name already taken), and **one example is not a distribution**; it is quoted only because it shows P1's `worktreeFailed` family is real and was seen, and because the line is git's own text, so it is not a cause the harness could classify (git's exit code, not recorded in the outcome, is what would) |
| the code and specs of section 7 | READ |

## 6. Step 2, designed: the closed type `RunFailedCause` and where it is recorded

Spec first (an unwired module `spec/LungSpec/RunFailedCause.lean`, imported by nothing in `impl/`), then wiring behind a flag defaulting off. Names are proposals.

```lean
/-- Why a run ended `blocked/runFailed`: a closed sum, one constructor per producer of section 2. -/
inductive RunFailedCause where
  -- P1: a setup step of lung-work failed (the step is WorkSetup.Step, the exit code the step's)
  | setupStep (step : WorkSetup.Step) (exitCode : Nat)
  | badItem                                   -- no plan for the item or an unusable repository URL
  -- P3: the queue reaped it: the lease lapsed on every delivery
  | leaseLapsed (deliveries : Nat)
  -- P4: the model route or the run failed; the typed FailureKind of the report payload
  | agentFailed (kind : FailureKind)
  -- P5: the commit failed
  | commitFailed (exitCode : Nat)
  -- the supervisor saw the worker leave with no report (workerGone), the orchestrator wrote no report line
  | workerLeftNoReport (exitCode : Nat)
  | orchestratorNoReport (exitCode : Nat)
  -- rows written before the field existed
  | unrecorded
```

* **A class, total:** `RunFailedCause.class : RunFailedCause → Cls` with `Cls := infrastructure | harness | item | unknown`, a proved function (not a guess on the exit code: `setupStep .project _` and `badItem` are `item`; `setupStep .worktree _`, `.cache`, `.prep`, `.build`, `leaseLapsed`, `workerLeftNoReport` are `infrastructure` until an exit code or a typed provider reason says otherwise; `commitFailed`, `orchestratorNoReport` are `harness`; `agentFailed k` by `k`; `unrecorded` is `unknown`). The table is data of the spec, proved total, so the supervisor's "which are infrastructure" is a function and not a reading.
* **Where it is recorded:** an **additive** field `cause` of the outcome's JSON (an object `{"cause": "<name>", "step": ..., "exit": ...}`, closed names by a table like `Kind.name`), beside `kind`, never replacing it: `kind` stays `runFailed`, so `decodeRaw`, `Requeue`, `FleetProject` and every reader of the kind are untouched. Who writes it: (a) `WorkOutcome.poolEnd` takes the cause instead of a bare word, so P1 writes `setupStep step exit` (the call sites of `WorkMain.endWith` already hold the step and the exit code: `WorkSteps.gate` returns them); (b) `lung.reap` writes `leaseLapsed` and the delivery count; (c) `PoolEvent.event` copies `cause` from the report into the event it writes; (d) `Outcome.ofFailure` keeps the typed `FailureKind`; (e) `AgentEnd.afterCommit` carries git's exit code. The pool's `outcome` table needs no schema change (`body` is `jsonb`).
* **Readers:** `decode` ignores an unknown extra field (checked by `decode_toJson` staying true: the field is not part of `Outcome`, it rides in the report beside it), and a row with no field reads `unrecorded`.
* **Theorems to land with it** (each with its non-vacuity witness by `decide`/`simp`): `name`/`ofName` round trip and `all` complete (`RunFailedCause.ofName_name`, `mem_all`, as `Kind` has); `poolEnd_kind` (the report's kind is still `runFailed`, so every old reader is unchanged: extends `poolEnd_blocked`); `poolEnd_carries_cause` (the cause written is the cause given, step and exit code verbatim); `poolEnd_setup_gate` (for each step and any non-zero exit `WorkSteps.gate s c = some k` implies the cause written is `setupStep s c`, linking the field to the existing proved gates; the witness is the table `gate_kinds`); `class_total` and `class_infra_setup` (the table above); `reap_cause` (the SQL reaper's body decodes to `leaseLapsed`: a differential check in `pool/conformance.sh`, which already counts reaped rows); `ofFailure_cause` (every `FailureKind` that makes `runFailed` is carried as `agentFailed`); `unrecorded_decodes` (a body with no `cause` reads `unrecorded`, so the old rows are classified, as unknown, by one total function).
* **Flag:** the field is written only under a host-profile switch (`run_failed_cause`, absent means off) until the readers are migrated, as the other additive changes of the spec do; with it off the bytes written are exactly today's.
* **Size:** the spec module, the decoder and the table are about 80 lines; `poolEnd`'s call sites, the reaper and `PoolEvent` are three small wiring changes. Land the spec first, then the three wirings as separate items, to keep each near 150 production lines.
* **Telemetry:** the same value is the `cause` and `class` attributes of the run's terminal telemetry event, so decision 0070's V5 (failure taxonomy, "what is stuck and why") and V8 (a worker that dies leaves an event naming why) read it from the sink and need no database query; the `workerGone`, deadline and `renewRefused` supervisor events, today in memory only (telemetry audit N5), are what gives `leaseLapsed` its reason, so that item belongs with this one.

## 7. What was read, and what was not

Read for this study: `AGENTS.md`; decisions 0070 and 0054; `docs/studies/telemetry-audit/README.md` (its first part: the correlation fields and the note N5); `spec/LungSpec/Outcome.lean`; `impl/Lung/WorkMain.lean`; `spec/LungSpec/WorkOutcome.lean`, `WorkSetup.lean`, `WorkSteps.lean`, `PoolEvent.lean`, `DispatchRunRead.lean` and `AgentEnd.lean` (the parts that name `runFailed` or a gate); `pool/sql/lung.sql` (`reap`, `finish`, `outcome`); `pool/task`, `pool/loop`; the kinds in `vendor/vbm-work`; `Actor.FailureKind`. Not read in full: `spec/LungSpec/TelemetryEvent.lean`, `SinkLaws.lean` and `FlightRecord.lean` (the study's design reuses their idea, a typed event with a stable name, but does not bind to their definitions: the item that wires the cause into telemetry must read them first).

## 8. The fixes, in the order the producers suggest (nothing is fixed here)

Ranked by what the producers say, and to be re-ranked by the distribution of section 4 once it is measured:

1. **Record the cause (section 6).** It is the precondition of every other fix: without it the next two cannot be told apart from each other.
2. **Setup ends (P1, the two-second runs).** After the field exists, count by step. Likely first suspects, by the structure of the setup: `worktreeFailed` where the branch name is already taken (`WorkPlan.branchOf` picks the first free name from refs fetched before the worktree is made, so a rework or a retry of the same id meets its own old branch: the one local sample is this), `repoUnreadable` and `prepFailed`/`buildFailed` for a missing credential or toolchain on one host (infrastructure: the host should refuse to claim an item it cannot set up, a typed capability check, rather than claim and fail). Which of these is real is for the data to say.
3. **The lease-lapsed rows (P3).** Emit the supervisor's `workerGone`, deadline and `renewRefused` events (telemetry audit N5) so the reaper's row can be joined to a reason (a reboot, a kill, a lost lease), and have the reaper record the delivery count. If these rows carry no host, record the last holder in the body, not only the table column.
4. **A retry that fails the same way (P6).** `Requeue` resubmits a `runFailed` once without looking at the cause: with the cause typed, an item whose cause is `item` or `harness` (`badItem`, `badProject`, `commitFailed`) should not be resubmitted, since the retry cannot succeed; an `infrastructure` cause should be. This is a change to the proved `Requeue.defaultRetryKinds` decision, so it needs its own item and theorems.
5. **`unrecorded` is not a cause to keep.** Once the field is on everywhere and the flag is removed, the constructor stays only for old rows.

## 9. Things the author doubts (not checked, in the order of their importance to the conclusion)

* That a two-second `wallS` means a setup end: assumed from the structure of `WorkMain.run` (the agent starts only after the plan), not observed.
* That the 4 rows with no host are reaper rows (P3): inferred from the SQL's body shape only.
* That the pool of the fleet hosts still runs a `claim` with the `closeJson` table (P2): `WorkSetup.lean` says that "in worker mode `fin` rewrites every kind to `runFailed`" while the `claim` script is not in this repository's tree; whether P2 still occurs is for Q2 to show.
* That the rows of the last 14 days were all written by the code read here (the pin or a host may be older).
* That `runs/<id>/` files survive a failed run on a host (`finish` removes the run record; only `kept/` is kept, so the stage-reached method may be limited to `kept/` contents).
