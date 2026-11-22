# Caps audit: the ordered conversion slices

Synthesis of [`spec.md`](spec.md) and [`runtime.md`](runtime.md); row ids (C1, D8, K4...) are those of the table in [`README.md`](README.md). Documents only: this page orders work, it changes nothing.

**Shape of every CONVERT slice** (the model is `LungSpec.CallProgress` and `Spend.resolve`):

1. **The spec first**, landed as an unwired module (proved, imported by no `impl/`), with a non-vacuity witness for each conditional theorem.
2. The pieces: **observations** (typed data a boundary reads; a field it cannot observe is `null`, never a guess), a **question** to the judge (the Judge port, decision 0026), a **truth table** in `spec/` (`stuck` only from a confidently low answer; a high answer, the band, a failed, unreachable or undecodable judge all WAIT), a **moment** rule (when to ask: a doubling cadence from data, no constant), and a **record** of every judged moment beside the judge's trail so its quality can be measured (`lung-judge-report`).
3. **Wiring behind a key that defaults OFF** (a host-profile or `agent_env` key). When the key is on, the number is not read.
4. **Delete the number** when the key is on everywhere and has been measured; then remove the key in a last small change. A change that adds a number says in its message which harm the number prevents.

The hard stops that remain under every slice: the **money fuse** (K1) and the **item wall** `orchestrate_wall_s` (K3). A judge that is wrong or down is why they are numbers.

Rule for a worker: each slice is its own item, a diff of about 150 lines of production code where the proof surface allows (slices 8 and 12 do not; they are decomposed below). Lean 4.35 gotchas in AGENTS.md apply.

## Order

| # | Slice | Rows | Needs | Size |
|---|---|---|---|---|
| 1 | Delete the retired, the unwired and the documents' dead lines | D3-D7, D13-D15 | nothing | small, may run first or in parallel with 2 |
| 2 | A judge that cannot answer does not close the task | C2, C3 | nothing new | small, biggest harm |
| 3 | Kept mechanisms become required host data (no defaults of ours) | D16; K3, K4, K7, K14, K22 | nothing | several tiny changes |
| 4 | The model call is watched, never timed out | C1, K21 | 2 (a failed judge waits) | medium; one substrate counter |
| 5 | A long command is watched, not timed | C5, C6, C7, C8 | 2 | medium, one module for five numbers |
| 6 | The agent attempt is watched (`wall_s`) | C4 | 5 | small after 5 |
| 7 | Gate rounds are a progress question | C9 | 2 | medium |
| 8 | No retry count | C10 | 4 | large proof surface |
| 9 | The doom loop is a typed fact | C11 | nothing | small |
| 10 | The stall label | C12 | 6 | smallest |
| 11 | Deletions that change a spec or a proof | D8, D9, D10, D11, D12, D17 | nothing | one change each |
| 12 | One money limit | D1, D2 | 3 | large, last code slice |
| 13 | (optional) Requeue-once and the feeding circuit | K17 | observation not yet existing | only if wanted |

Why this order: 1 is free and pays for the "a new file requires deleting one" rule for every later module; 2 costs no new number and removes the one place where a down judge kills working work; 3 makes the ceilings the slices fall back on explicit and in one place; 4 removes the measured loss (`providerStall`, 58 good calls); 5 and 6 are one machinery for processes; 7 reuses 2; 8 is last of the progress slices because its proofs are the heaviest (`attempts <= maxAttempts` appears in `Agent.lean:296`, `327-442`); 12 is the largest proof surface and has a long default-on period first.

## Slice 1: delete the retired, the unwired, the dead document lines (a pure deletion, no spec)

Rows: `Supervisor.remind` (D3, `spec/Supervisor.lean:85`), the wake budgets (D4, `spec/Wake.lean:111-112`), `ChiefSettle` restarts (D5, `:264`), `MeshPlan`/`RoleSetup`/`Steward` `maxTasks` 8 (D6), the chief's last-N-lines and title cuts (D7: `Reading`, `ChiefShow`, `Say`), the mailbox of 8 (D13: the document line and the literal in `impl/Sim.lean:50`; keep the type parameter), `usd_cap` (D14: the two pages, `docs/temporary.md:8`, the fixtures in `impl/WorkProfileCheck.lean`), `repair_rounds` (D15: comments in `WorkProfile.lean` and `PoolSession.lean`).

Each is deleted with its file or key and its `*Check`, one change per module family. **Before deleting anything in the `Steward` family, check who imports it:** `Pace`, `StewardPlan` and `BlocksProgram` may be reached through `impl/Lung/PoolQueue.lean`, which neither part read; if they are, their numbers stay (K17) and only the unreachable modules go. Also fix `docs/limits.md` in this slice: response size is 64 MiB, the ring/mailbox/wake lines, `keepTurns`, evidence retention, git timeouts, the doom-limit duplicate, and the line that the retry count ends runs. What happens without these numbers: nothing; none is read by a shipped path.

## Slice 2: a judge that cannot answer does not close the task

Rows: C2 (`onJudged .unavailable` in `vendor/vbm-orchestrator/VbmOrchestrator/Step.lean:68`; `OrchJudge.answerOf`, `spec/LungSpec/OrchJudge.lean:187-193`) and C3 (the `r = 1` row, `Step.lean:29`).

- **Spec module:** `LungSpec.OrchJudge` (change `answerOf` so that `unsettled` and `failed` are not the answer the orchestrator reads as `stuck`), with a truth table `LungSpec.OrchWait`: `stuck` (confidently low) closes; everything else resumes, bounded only by the fuse and the wall. Theorems: `unavailable_resumes`, `stuck_closes_iff_low`, and a witness with probability 500 (inside the band) and one with a failed call.
- **Observations needed:** none; the answer already exists.
- **Wiring:** `lung` cannot edit `vendor/`. Either release the change in `vbm-orchestrator` and `land-pin` it (the clean route, the vendored machine then has no `unavailable` that closes), or have lung's binding of `askJudge` return `progressing` for `unavailable`, behind a key `judge_waits` (default OFF).
- **Delete when on:** the special case `r = 1` (the first failure may be asked once the table fails toward waiting); the use of `unavailable` as "stuck".
- **Harm without it:** a wedged judge makes a task run to the fuse or the wall, never to a premature `blocked`. That is the cost of the owner's rule, accepted.

## Slice 3: the kept mechanisms are required host data, no defaults of ours

Rows: D16 (`impl/WorkMain.lean:270,301,306` `secondsOr ... 900/900/21600/900`; `ServeRun.defaultWallSeconds`; `scripts/task:106-107` rounds 6, py timeout 900000 ms, budget 1 500 000; `pool/enqueue:73` retries 1; `Breaker.defaultCap` 300 for an unset variable; lease 120 and beat 30 in `pool/loop:14`), and the KEEP rows they feed (K3 item wall, K4 breaker, K7 git timeouts, K14 lease and beat, K22 evidence retention).

- **Spec:** `LungSpec.WorkProfile` already states the rule and is not wired into `lung-work` (decision 0043 slice 2). Extend it with required keys `orchestrate_wall_s`, `fetch_s`, `clone_s`, `evidence_keep`, `lease_s`, `beat_s`, and make an unset `LUNG_CALLS_PER_HOUR` a refusal. Each refusal names the key.
- **Wiring:** `lung-work` reads through `WorkProfile` (including the fuse, K1; today `WorkMain.lean` has no read of `fuseOf` by grep, so first confirm). A host profile that lacks a key is refused naming it; update the five host profiles' documentation (`docs/pool-hosts.md`) in the same change, since the owner applies them.
- **Delete when on:** the `secondsOr` guesses, the shell `//` defaults, the three py defaults (600 000 in the spec, 120 000 in `Python.Config`, 900 000 in `scripts/task`), the two budget defaults. No mechanism is deleted.
- Gate: `scripts/test_work.sh`. Each key is its own tiny change; nothing is wrong while the values stay generous, so this can slip.

## Slice 4: the model call is watched, never timed out (finish `CallProgress`)

Rows: C1 (`httpMs`/`LUNG_TIMEOUT_MS` 90 s, one retry, `providerStall`), K21 (substrate 0 means 120 s).

- **Spec:** `LungSpec.CallProgress` exists (moment, wire, table, `bound_on`, a record). Add the observations the substrate reports as `null` today (`bytes_received`, `connected`, `status`, time of the last event) and prove `table` over them; add `OnlyConnectionFailuresEnd`: a reset, a refusal and a closed socket are the only ends.
- **Substrate (the trusted part):** expose the byte counter during the blocking call (a `Lung.Cancel` handle read between the poll steps) so the judge sees more than elapsed time and size; make `substrate/http.c:269` refuse `timeout_ms = 0` rather than read it as 120 s.
- **Wiring:** `LUNG_CALL_PROGRESS` is already the default-off key. Run it ON for one host's `agent_env` with the call breaker and the fuse in place, compare the `call_progress` trail against what happened next, then make it the default when `LUNG_SPEND=1`.
- **Delete when on:** `httpMs`, `LUNG_TIMEOUT_MS`, the retry-once, the `providerStall` kind for this cause (keep READING old journal headers: `Limits.ofJson` already uses `getD`). The judge call's own deadline (K8, 100 s) stays: nobody is left to ask.

## Slice 5: a long command is watched, not timed

Rows: C5 (python strike `pyMs` 600 000, `PyStrike.overdue`, `LUNG_PY_TIMEOUT_MS`), C6 (verify command `timeout=900`, `spec/InterpPlan.lean:160`), C7 (base probe, `spec/Feasibility.lean:86`), C8 (`prep_s`, `build_s`, `WorkCalls.lean:63,71,78`).

- **Spec module:** one, `LungSpec.ProcProgress`, so the five numbers share one table. Observations (typed numbers from `/proc` or the cgroup, the way `DispatchHostRead` already reads pressure files; `null` when unreadable): CPU-seconds delta of the process group since the previous look, bytes written to its stdout/stderr or log since the previous look and ms since the last byte, live descendants, resident memory. Never the text of its output.
- **Question:** "is this command still making progress?" **Moment:** a doubling cadence, first look at the slowest similar command of the same kind this process has seen (data, as `CallProgress.moment`); with none seen, a share of the item wall, never a constant. **Table:** `stuck` needs a confidently low answer twice in a row and then ends the command with the `late`/`timedOut` outcome that exists today; an unreachable judge waits.
- **Wiring:** one key `proc_progress` (default OFF) read by the strike driver, `lung-work` (`WorkCalls.hookCall`, `prepCall`, `buildCall`) and the gate runner (`InterpPlan.gateCommand`). When on, the five numbers are not passed.
- **Delete when on:** `pyMs`, `LUNG_PY_TIMEOUT_MS`, `prep_s`, `build_s`, the two 900 s, the kill message that tells the model to start again smaller. The `--kill-after` graces (20 s, 60 s) are protocol after a decision, not a deadline.
- **Remaining ceiling:** the slice's `MemoryMax`/`CPUQuota` (`docs/pool-hosts.md`), the item wall, the fuse. The git clone and fetch timeouts (K7) could join this slice later.

## Slice 6: the agent attempt is watched (`wall_s`)

Row: C4 (`impl/WorkMain.lean:306`; `spec/WorkLaunch.lean:38`).

- **Spec:** `LungSpec.AgentProgress`, using `ProcProgress`' table over the facts the worker already writes: the journal's last entry time and the count of model calls and tool results since the previous look, the `.beat` file, spend since the previous look (`fleet-view` already reads the journal and the beat for `idle_seconds`), and whether the process group lives. Question: "has this attempt made progress since the previous look?"
- **Wiring:** profile key `attempt_progress` (default OFF). When on, `wall_s` is not passed and `$2` of `WorkLaunch` is the item's remaining wall. `stuck` ends THAT attempt with a report, as `timeout` does now, so the orchestrator still judges and retries.
- **Delete when on:** `wall_s` and its 900 default. Ceiling that remains: `orchestrate_wall_s` and the fuse.

## Slice 7: gate rounds are a progress question

Row: C9 (`LUNG_VERIFY_ROUNDS`, `verify_rounds`, `RoleGuard.gateRounds` 5 and 6, `RoundsOk`, `scripts/task:106`).

- **Spec:** `LungSpec.GateProgress`, the orchestrator's `converging` question over the typed history of gate results (pass/fail and the failing check ids per round, the diff size between rounds; not log text). Table fails toward waiting: one more round; stop only on a confidently low answer. First step: read `lung-judge-report` for the tasks the number stopped that the judge would have continued, and the reverse.
- **Observation to add:** the typed set of failing checks of each round as an id list, so "the same checks fail again" is data.
- **Wiring:** key `gate_progress` (default OFF). When on, `verify_rounds` is no longer required in the profile and `gateRounds` returns no bound for an asked gate; keep the counter as data.
- **Delete when on:** `verify_rounds` from `WorkEnv.Profile`, the 5 and 6, `Turn.rounds < gateRounds` as a cap. Depends on slice 2.

## Slice 8: no retry count (heavy proofs; decompose)

Row: C10 (`Agent.maxAttempts` 3, `Agent.lean:51,256`).

- **Spec:** `LungSpec.RetryPace` (new, small): the delay function stays (500 ms doubling to 10 s, `Retry-After` honoured up to 120 s, jitter: K23); the count goes. A typed non-retryable class (`auth`, `quota`, `config`, `refused`, `overflow`) ends at once; a retryable class waits and tries again, ended by the fuse, the wall, or the slice 4 judge over typed transport failures with no byte received since. The attempt index stays as data for pacing only.
- **Decomposition:** (a) land `RetryPace` unwired with its theorems; (b) restate the `attempts <= maxAttempts` invariants in `Agent.lean` (296, 327-442) as "pacing, not a cap"; (c) wire behind `retry_unbounded` (default OFF); (d) delete `maxAttempts`, `Agent.attempts`.
- After slice 4 so the "provider is gone" case has a watcher.

## Slice 9: the doom loop is a typed fact

Row: C11 (`CallGuard.doomLimit` and the duplicate `Turn.doomLimit`, both 2).

- **Spec:** `LungSpec.CallGuard.repeated`: a read-only call is refused when the SAME key was already answered and NO state-changing call has been admitted since, equivalently the result digest would be identical. No number, no judge; code decides from typed journal data.
- **First check (not done here):** whether a write already resets `timesSeen`; if so the defect is smaller than described.
- **Wiring:** key `doom_by_state` (default OFF). The duplicate `Turn.doomLimit` is deleted in this slice either way (the rule of two).

## Slice 10: the stall label

Row: C12 (`Heartbeat.stallAfter` 600 s, `LUNG_STALL_MS`).

- **Spec:** `Heartbeat.state` takes the slice 6 verdict instead of a bound; `deadAfter` (30 s, a lease/beat protocol: K15) stays. It only labels `lung-agent ls`, so a wrong value is a false alarm; do it only after slice 6 and only if the label is wanted.

## Slice 11: deletions that change a spec or a proof (one change each, any order)

- **D8, the shadow deadline** (`JudgeShadow.defaultTimeoutMs` 5000, `judge_shadow_timeout_ms`): share the judge's deadline (`LUNG_JUDGE_TIMEOUT_MS`) or run the shadow off the critical path; delete the second number and its key. A hung shadow then costs the judge deadline and never a decision.
- **D9, the vendored `excerptBytes` 8192:** remove it in `vbm-context` upstream (and the unused `toolExcerpt` default), then `land-pin`; change `impl/Lung/Store.lean:79-80` to use `Policy.excerptBytesOf`.
- **D10, the follow-up ring** (`followCap` 16, `LUNG_FOLLOW_CAP`): the 17th steer is refused with `queueFull`; replace by spilling the overflow to the journal as handles (a pointer, never a refusal). Touches `Agent.lean:226`, `InboxIntake.lean`, `Ring.lean` and the proofs that mention `queueFull`. Needs a plan-first note (the unverified mass in `docs/verified-map.md`).
- **D11, `windowFallback` 128 000** (and `ctxBudgetDefault`, `excerptBytesDefault`): an unknown window is a usage error naming `LUNG_WINDOW`, before any call; `RunLimits.lean:39,344` and its theorem change.
- **D12, the guest's 2000 lines / 50 KB** (`impl/guest.py:33-34`): pass the window-derived excerpt size in the environment; keep the spill to a file with a pointer.
- **D17, `telemetry.sink.max_attempts`:** a permanent rejection (400/422) counts as loss on the first answer; a transient failure leaves the cursor and the next `poll_ms` pass retries.

## Slice 12: one money limit

Rows: D1 (`LUNG_BUDGET` 5 000 000 cost units, `Limits.reserve`, `moneyUnits` 10^12, `spendCap = budget + 1`, the weights `cachedPerMilleDefault` 100 and `outputPerMilleDefault` 4000, `scripts/task`'s 1 500 000) and D2 (`EditSteer`, measured in those units).

- **Spec:** `RunLimits.Limits` loses `budget`; `RoleGuard.profileOf` takes the money settings (`SpendRun.Settings`); `Agent`'s `budget`/`reserve`/`grace` fields become the account of `Spend`. A run with no `LUNG_FUSE_USD` is a usage error (exit 2, "a number nobody chose").
- **Wiring:** a contract change for every plain `lung-agent` caller. `LUNG_SPEND=1` already exists; make it the default, then delete. Decompose by module (`Agent`, `Handoff`, `Liveness`, `AgentCore`, `Persist`); each landing keeps Tier 1 green. After this, K4 (the call breaker) may itself be deleted if the fuse is mandatory on every route: decide then.

## Slice 13 (optional): requeue-once and the feeding circuit

Row: K17 (`Requeue.plan_never_twice`, `Pace.circuit`). Spec: "did the cause change since the last block of this kind", over (block kind, main's sha, host binary sha). Retry when it changed; stop feeding when it did not. Keep the numbers until the observation exists: they protect money across items and nothing else does.

## Not a slice

- **D18, the lander's `LAND_ATTEMPTS` 30 / `LAND_DEADLINE` 900** (`scripts/land-direct:132`, vendored `.land/tool/lib/conf.sh`, `spec/WorkSteps.lean:261` handing 3600 s and 30 to the orchestrator's lander): `.land/*` and `scripts/land-direct` are protected paths and the vendored copy changes upstream. A note for the owner: on exit 17 nothing landed and the caller runs it again, so the inner cap only returns control to a loop already bounded by the item wall and the fuse.
- **The KEEP rows** (K1-K33) change only where the slice column says "(data)". The lander, test and display timeouts (K29, K30) are one ceiling per file at most; do not spend a slice on them.
