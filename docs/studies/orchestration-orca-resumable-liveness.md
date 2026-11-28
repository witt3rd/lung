# Orchestration Study & Spec (Orca-inspired): Mid-Flight Worker Ask/Reply, Reopenable Sessions, and Confirmed-Exit vs. Unverifiable Liveness

Status: study + unwired Lean 4 specification (`spec/LungSpec/OrchestrateResume.lean`), ready for wiring into `vbm-orchestrator` / `Lung.WorkMain` / `Lung.ServeMain` / `Lung.DispatchRun`.

---

## 1. Context & Problem Statement

In current `lung` orchestration (`VbmOrchestrator.Step`, `LungSpec.SessionRound`, `Lung.WorkMain`, `Lung.ServeMain`, `Lung.DispatchRun`, `LungSpec.Reattach`, `LungSpec.ServeReattach`):

1. **No mid-flight ask/reply with warm session & worktree preservation.**
   - When a worker hits `needsClarification(question, default)` (or a mid-flight `Ask`), `VbmOrchestrator.onWork` immediately transitions to `closing (some (.needsClarification ...)) none` and emits `[.cleanup]`.
   - `Lung.WorkMain.finish` (`LungSpec.WorkRun.steps`) runs `keepPatch`, copies evidence to `kept/<id>/`, **destroys the worktree (`wtRemove` / `gitWorktreeRemove`)**, **destroys the scratch directory (`rmScratch`)**, and **deletes the run record (`rmRunDir`)**.
   - When the human or steward later answers the ask (`askAnswered`), there is no warm worktree, no preserved scratch/journal, and no preserved prompt-cache prefix: a retry must cold-start a fresh branch, worktree, prebuild, and prompt.
   - Meanwhile, `LungSpec.SessionRound` (`contVerdict`, `resume`) already proves that a journal at `roundEnded` can be reopened to `idle` and continued with a follow-up `deliver` while preserving `ctx <+: req.context` (warm KV/prompt cache). However, `LungSpec.SessionRound` has no concept of a **suspended** (blocked-on-ask) session whose worktree and scratch are preserved across the wait, nor of **reopening** a blocked session upon `askAnswered`.

2. **Conflation of confirmed exit vs. unverifiable liveness before retry.**
   - In `VbmDispatcher.Run`, `Lung.DispatchRun`, `LungSpec.Reattach`, and `LungSpec.ServeReattach`:
     - `Reattach.verdict` classifies a run record as `skip` (no pid, `< 30s`), `leave` (pid alive and start time matches), or `reap` (no pid and `>= 30s`, or pid missing from `/proc`, or zombie `'Z'`, or start-time mismatch).
     - `DispatchRunWorld.worldStep` emits `workerGone` when `tryWait` returns an exit and the report file is missing/unparseable.
     - `pool/sql/lung.sql` (`lung.reap`) only sees a lapsed lease and re-delivers or marks `exhausted` (`runFailed`: *"the item lost its lease on every delivery"*).
   - **The gap:** Before retrying an item (or re-dispatching a delivery), the orchestrator/dispatcher does not distinguish:
     - **Confirmed dead / confirmed exit:** `/proc/<pid>/stat` is absent (`ENOENT`), is a zombie (`Z`), has a mismatched start time (PID reused), or the process exited with a confirmed wait status (`tryWait` returned `some exitCode`) and its scope has no live processes. Retrying is **safe** (at most one live worker for the item).
     - **Unverifiable liveness:** `/proc` or systemd/cgroup could not be read (`none` / I/O error / unreachable host / unreadable queue snapshot / container runtime unreachable), OR the worker is still alive (`leave`) or its scope/cgroup still holds live processes, OR the lease lapsed while the host could not be probed. Retrying while liveness is **unverifiable** risks **split-brain** (two concurrent workers mutating the same branch/worktree or racing on `land-direct`).

---

## 2. Orca-Inspired Design Principles

Drawing from Orca-style durable execution / session-preserving agent orchestration and `lung` invariants (`0002` context economy, `0006` one core, `0026` code decides / model judges, `0030` one session per task, `0080` state in DB, `0081` no feature flags):

1. **Suspend-on-Ask (Warm Preservation):**
   - A worker that blocks on `needsClarification` (or a mid-flight ask) enters a **`suspended`** state rather than `closing`/`destroyed`.
   - `WorkRun.steps` / `OrchestrateWorkspace` **preserves**:
     - the git worktree (`work`),
     - the branch (`agent/<id>`),
     - the scratch directory (`scratch`, including `journals/`, `build` artifacts, and `orch-spec.json`),
     - the prompt-cache prefix (journal remains at `roundEnded` / `suspended`, never `runEnded`).
   - Only when the ask is **cancelled/abandoned** or the task reaches a **terminal** outcome (`done`, `doneWithAssumptions`, or a non-resumable `blocked` such as `fuse` / `timeout` / `runFailed`) does teardown destroy the worktree and scratch.

2. **Reopenable Sessions (`askAnswered` -> `reopen`):**
   - When `askAnswered` arrives with a typed answer payload, the orchestrator checks that the session is in `suspended` state with a matching `askId` and preserved workspace (`worktreeExists && journalExists`).
   - Reopening injects the answer as a `deliver .owner` event (same mechanism as `SessionRound.continueQueue`, preserving `ctx <+: req.context` for KV/prompt cache hit) and transitions the worker back to `working (round + 1)`.
   - If the preserved worktree or journal was lost while suspended (e.g., host disk wiped), reopening fails closed to `reopenMissingArtifacts` (cannot silently resume in an empty directory; must either clean-retry from `preparing` if confirmed dead, or close `runFailed`).

3. **Liveness Gate Before Retry (Fail-Closed Against Split-Brain):**
   - Before any retry or re-delivery of a task (whether after `leaseLapsed`, `workerGone`, or host tick reattach), the orchestrator evaluates a pure **liveness verdict** over typed observations (`LivenessObs`):
     - **Host/Process observation (`ProcObs`):**
       - `confirmedExited (code : Nat)` — `waitpid`/`tryWait` returned an exit status, or `/proc/<pid>/stat` is `ENOENT` / `Z` / start-time mismatch, AND scope (if any) is inactive.
       - `confirmedAlive` — `/proc/<pid>/stat` exists, not `Z`, start-time matches, AND lease or scope active.
       - `unverifiable (reason : LivenessUnknownReason)` — `/proc` unreadable (other than `ENOENT`), host unreachable, container/systemd scope query failed, or no PID/start record exists to verify.
     - **Retry decision (`RetryGate`):**
       - `confirmedExited` -> **`allowRetry`** (safe to spawn new delivery or reopen).
       - `confirmedAlive` -> **`denyStillAlive`** (do not retry; must stop/reap or wait).
       - `unverifiable _` -> **`denyUnverifiable`** (fail closed: do NOT retry while old worker might still be running; emit escalation/alert or wait for explicit stop/lease expiry with confirmed fence).
   - **Fencing invariant:** Even if a retry is eventually forced after a lease fence, an old worker whose renewal is refused (`renewRefused`) or whose lease is not in `held` (`Reattach.orphan`) is stopped (`TERM` -> grace -> `KILL` -> `stopScope`) before any new work begins, and `Reattach.step` already refuses to stop a worker when the queue snapshot is `none` (`reattach_unreadable_never_stops`).

---

## 3. Specification Architecture (`spec/LungSpec/OrchestrateResume.lean`)

The new unwired specification module `LungSpec.OrchestrateResume` formalizes these two mechanisms as pure, total Lean 4 functions with machine-checked theorems and non-vacuity witnesses:

### Part A: Mid-Flight Ask/Reply & Reopenable Sessions
- `SessionDisposition`: `active | suspended (askId : String) | closed`
- `WorkspaceAction`: `preserveWarm | destroyAll`
- `suspendDisposition`: transitions `active -> suspended askId` on `needsClarification`; `preserveWarm` keeps worktree, branch, scratch, and journal intact.
- `reopenSession`: takes current `SessionDisposition`, incoming `askId`, and `ArtifactCheck` (`worktreePresent`, `journalPresent`, `cacheWarm`).
  - Succeeds (`reopenOk`) iff `disposition = .suspended expectedAsk`, `askId == expectedAsk`, `worktreePresent = true`, and `journalPresent = true`.
  - Returns `.staleAsk` if not suspended or `askId` mismatches (idempotent / rejects duplicate or wrong-ask answers).
  - Returns `.missingArtifacts` if worktree or journal disappeared while suspended (fail-closed).
- `teardownFor`: maps `WorkspaceAction` to `Bool` (`keepWorktree`) — proved that `suspended` never emits `destroyAll` (`suspended_preserves_warm`), and `closed` always emits `destroyAll` (`closed_destroys`).

### Part B: Confirmed-Exit vs. Unverifiable Liveness Before Retry
- `ProcLiveness`: `confirmedExited (exitCode : Option Nat) | confirmedAlive | unverifiable (why : UnverifiableReason)`
  - `UnverifiableReason`: `procUnreadable | hostUnreachable | scopeQueryFailed | missingIdentity`
- `livenessOf`: pure classifier from typed `Reattach.Record`, `Option Reattach.Proc` (plus `procReadOk : Bool` distinguishing confirmed `ENOENT` from unreadable `/proc`), `Option ScopeState` (`inactive | active | unknown`), and `Option Nat` (`waitStatus`).
  - Key rule: if `waitStatus = some code`, it is `confirmedExited (some code)` (kernel waitpid is authoritative).
  - Otherwise, if `procReadOk = false`, it is `unverifiable .procUnreadable`.
  - Otherwise, `Reattach.verdict` gives `reap` -> check `scopeState`: if `.inactive` or `.none` (no scope configured), `confirmedExited none`; if `.active`, `confirmedAlive`; if `.unknown`, `unverifiable .scopeQueryFailed`.
  - If `Reattach.verdict` gives `leave` -> `confirmedAlive`.
  - If `Reattach.verdict` gives `skip` -> `unverifiable .missingIdentity` (record is `< 30s` old without PID, cannot confirm dead).
- `retryGate`: `ProcLiveness → RetryDecision` (`allowRetry | waitAlive | holdUnverifiable`).
  - **Theorems proved:**
    - `retry_requires_confirmed_exit`: `retryGate l = .allowRetry ↔ ∃ c, l = .confirmedExited c`.
    - `unverifiable_never_retries`: `l = .unverifiable r → retryGate l ≠ .allowRetry`.
    - `alive_never_retries`: `retryGate .confirmedAlive ≠ .allowRetry`.
    - `wait_status_allows_retry`: a kernel `waitpid` exit status always yields `allowRetry`.
    - `unreadable_proc_never_retries`: `procReadOk = false` (without `waitStatus`) never allows retry.
    - `unknown_scope_never_retries`: `scope = .unknown` (without `waitStatus`) never allows retry.

---

## 4. Wiring Plan (Follow-up Slices)

Per `docs/decisions/0081-no-feature-flags.md`, `LungSpec.OrchestrateResume` lands first as an unwired proved spec module. Subsequent wiring slices will:
1. **`vbm-orchestrator` & `Lung.Orchestrate`:** Add `suspended (round : Nat) (askId : String)` phase and `askAnswered (askId : String) (answer : String)` event; omit `cleanup` on suspend.
2. **`Lung.WorkMain` & `LungSpec.WorkRun`:** Add `WorkRun.EndIn.preserveWarm : Bool` so `WorkSteps.endActs` skips `wtRemove`, `gitWorktreeRemove`, `branchDelete`, and `rmScratch` when suspended, keeping `runs/<id>/` marked suspended.
3. **`Lung.ServeMain` & `Lung.DispatchRun`:** Replace raw `WorkerGone` / `Reattach.reap` retry triggers with `OrchestrateResume.livenessOf` + `retryGate`, distinguishing `ENOENT` from `/proc` read errors and checking `systemctl` scope liveness before permitting retry.
4. **Postgres (`pool/sql/lung.sql`):** Track `suspended` state on `lung.items` / `lung.asks` so `ask_answered` wakes re-enqueue with `resume_session = true` and warm workspace metadata.
