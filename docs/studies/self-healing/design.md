# Self-healing, then self-optimizing and self-improving: specification design

Status: study and design for decision `docs/decisions/0078-failures-open-investigations.md` (proposed, 2026-11-22). Documents only: no spec, no code, no schema, and no profile changes land with this document.

Read for this design: `AGENTS.md`; decisions `0028` (identity and memory), `0053` (the project steward, duties 7, 11, 12), `0059` (a theory of stewardship), `0070` (amendment A on self-healing; V1–V9), `0073` (memory via Prospecta), `0076` (judged recall, reflective retain, staging), `0080` (all state in Postgres), `0081` (no feature flags; consequence-gated autonomy); `docs/studies/memory-integration/redesign.md`; `docs/studies/steward-state/inventory.md`; `docs/pool-hosts.md`; `docs/limits.md`; `scripts/protected-paths.txt`; `spec/LungSpec/{Outcome,RunFailedCause,Requeue,FleetProject,HealthReport,TelemetryEvent,FlightRecord,StewardPlan}.lean`.

---

## 0. The premise and the worked cases

**Owner's direction (2026-11-22).** "When a worker fails like that, we should queue a work item for investigation and repair. Coupled with good memory, this turns any system into a self-healing, and eventually self-optimizing and self-improving, system. Do it via Lean."

**The five worked cases (measured 2026-11-22).** Every requirement below is tested against these five real failures, in which a person had to notice the repeat, find the cause, and decide the fix:

| # | Observed failure | Today's outcome / telemetry | Root cause | Fix | What the loop must do |
|---|---|---|---|---|---|
| C1 | 11 items in 24 h died `conflictUnresolved` (~40 min, $35 lost) | `blocked(conflictUnresolved)` (or `runFailed/commitFailed` on rebase/push); repeated across items | Every landing edited one shared baseline file | Removed the check that made the file shared | Dedupe all 11 into ONE incident by signature; investigate on repeat; propose non-protected fix item; verify drop in `conflictUnresolved` rate against pre-fix exposure; retain lesson |
| C2 | A run ended `providerStall` after 58 good calls and 26 min | `blocked(providerStall)` (`RunFailedCause.agentFailed .providerStall`), `TelemetryEvent.modelCall` × 58 | Fixed first-byte deadline mistook a thinking model's silence for a dead connection | `CallProgress` (progress judged by model instead of fixed silence deadline) | Signature captures `(providerStall, model, provider, stage)`; judge sees 58 prior good calls in evidence -> not transient noise, worth investigating; proposes config/code fix; retains lesson about thinking-model latency |
| C3 | Three runs ended `runFailed: provider` after many good calls | `blocked(runFailed)`, `RunFailedCause.agentFailed .provider` | One failed TLS read was treated as a verdict rather than a transient transport observation to resume on | Resume same request on transient transport error (`CallProgress.transport_never_closes`) | Signature captures `(runFailed, agentFailed .provider, model, provider, stage)`; 3 runs share one signature -> ONE incident; repeated occurrence triggers investigation; fix lands; watch verifies drop in `runFailed/provider` rate |
| C4 | Six items hit the money fuse mid-proof | `blocked(fuse)`, `RunFailedCause` absent (`kind = fuse`), `TelemetryEvent.modelCall` sum = fuse | Items were too big for one worker (`Steward` factoring / item scope) | Factor big proof items smaller (`StewardPlan` / backlog factoring) | Signature captures `(fuse, stage=rounds, ...)` (without item id); 6 items -> ONE incident; investigation diagnoses item sizing, proposes factoring / backlog split item; retains domain lesson on proof sizing |
| C5 | An item was blocked twice for a fact a sandboxed worker could not fetch | `blocked(missingInput)` or `blocked(noAccess)` twice on the same item/fact | Sandboxed worker has no network (`Jail`) to fetch an external fact | Pre-fetch in `.land/land.d/prepare` hook or supply fact in brief / ask owner | Second occurrence of signature opens investigation; diagnosis notes jail boundary; proposed action classified: if hook/brief fix -> within autonomy; if network/secret/jail policy -> decision request to owner |

**Governing rules (`AGENTS.md`, `0080`, `0081`).**
- *Code decides; a model judges; there is no third way.* Signatures, dedupe, state transitions, autonomy floors, exposure rates, and truth tables are total functions in `spec/`. Plausibly transient, worth investigating, progress continuing, and memory relevance/safety are typed `Judge` questions failing closed. Zero regexes, word lists, or prose matching anywhere.
- *No caps of our own (`docs/limits.md`).* No fixed "open after N failures", no fixed "watch for 7 days", no fixed "max 3 investigations". Existing runaway ceilings (`LUNG_FUSE_USD`, `orchestrate_wall_s`, `LUNG_CALLS_PER_HOUR`) are the only numbers; everything else is a truth table or a comparison against observed exposure.
- *All state in Postgres (`0080`).* Incidents, occurrence links, verification watches, and decision requests live in shared Postgres tables, never in repo JSON or host-local files.
- *No feature flags (`0081`).* Each slice lands its proved spec unwired, then switches `impl/` in one commit and deletes what it replaces.
- *Generic and open source.* Zero host names, project names, people, or forge URLs in `spec/` or `impl/`; all project autonomy limits and routes are data.

---

## 1. The trigger: inbox message only

**Rule:** A block or a typed telemetry anomaly produces **an inbox message** (`Pool` / `Addressing` item addressed `to` the project's triage/steward identity) and nothing else. There is no host systemd timer, no cron job, and no separate daemon (`0080`, `steward-state/inventory.md`). Whichever worker host has slice headroom claims the inbox message and runs it under the project's triage/steward profile.

**Producers (two, both purely typed):**
1. **Run end (`lung.finish` / `lung.reap` / `PoolEvent`):** When an item ends with `Outcome.blocked k _ _` (including `reap` writing `blocked(runFailed, leaseLapsed)`), the same transaction that writes `lung.outcome` enqueues a typed triage trigger message to the project's inbox (`id = triage:<item>:<msg_id>`, idempotent via `lung.sent`).
   - *Supersedes `lung-queue blocks --requeue` polling:* Today `blocks --requeue` is a host-local cron/manual command with a local `CURSORFILE` (`docs/pool-hosts.md`). Once wired, the inbox message on `blocked` replaces `--requeue`'s polling cursor: the triage handler decides (in `spec/LungSpec/Triage.lean`) whether to requeue once (the existing `Requeue` rule for first-time transient infrastructure blocks) AND/OR open/update an incident.
2. **Telemetry anomaly emission (`HealthReport` / `TelemetryEvent`):** When a landing or periodic health projection (`HealthReport` over Postgres/ClickHouse output) detects a typed anomaly (a regressed floor, a rising median wall time, a falling cache share, a growing cost per landing, a `FlightRecord` gap such as `leaseLapsedWithoutReap`, or a `modelCall` cost discrepancy per `0070` Amendment 2 §3), it emits a typed `Anomaly` record and sends one inbox message (`id = anomaly:<project>:<anomaly_kind>:<bucket_key>`).

**Why inbox-only:**
- Any host can run triage; if a host dies mid-triage, the `pgmq` lease lapses and another host takes it.
- No host-local cursor file (`CURSORFILE`) can drift or lose late finishers.
- Every trigger is traceable in `lung.sent` and `lung.outcome`.

---

## 2. The incident: typed record, total signature, state machine, dedupe

### 2.1 Typed record (`Incident`)

Stored in Postgres (`incidents` and `incident_occurrences` tables, `0080`):

```
Incident
  id              : IncidentId          -- deterministic hash/key of (project, signature) for active incident, or seq id
  project         : String              -- project key (data)
  signature       : IncidentSignature   -- total, deterministic key (2.2)
  kind            : IncidentKind        -- failure | performance | process | meta
  state           : IncidentState       -- 8-state machine (2.3)
  occurrenceCount : Nat                 -- >= 1; exact count of linked occurrences
  firstSeenAt     : Nat                 -- epoch seconds of first occurrence
  lastSeenAt      : Nat                 -- epoch seconds of latest occurrence
  firstCommit     : String              -- lung/project commit of first occurrence
  lastCommit      : String              -- commit of latest occurrence
  evidence        : NonEmptyList EvidenceRef  -- typed pointers: outcomeId, runId, flightRecordId, eventSeqRange
  investigationId : Option String       -- active/last investigation item id
  fixItemIds      : List String         -- proposed/landed fix item ids
  suspectCommit   : Option String       -- set when a resolved signature recurs after a landing
  decisionId      : Option String       -- link to open DecisionCard / ask if escalated
```

### 2.2 The signature (`IncidentSignature`)

**Rule:** `signatureOf : IncidentInput -> IncidentSignature` is a **total, deterministic function in `spec/`** over closed typed fields. It **never** reads prose (`Outcome.reason`, `gateStep.summary`, `log.text`, `Intent`, or `Report`).

**Exact fields and why each is included (or excluded):**

| Field | Type | Included? | Why |
|---|---|---|---|
| `project` | `String` | **Yes** | Incidents are scoped to a project's queue, codebase, and autonomy charter; a `conflictUnresolved` in project A is not project B's landing bug. |
| `incidentKind` | `IncidentKind` | **Yes** | Separates `failure` (blocked run), `performance` (health/telemetry anomaly), `process` (manual repetition), and `meta` (failed investigation). |
| `blockKind` | `Option VbmWork.Kind` | **Yes** (for `failure`) | Distinguishes `conflictUnresolved` (C1), `providerStall` (C2), `runFailed` (C3), `fuse` (C4), `noAccess` (C5), `checksFailed`, `budget`, etc. |
| `runFailedCause` | `Option CauseKey` | **Yes** (for `runFailed`) | Projected from `RunFailedCause` without per-instance fields: `setupStep(step, exitCode)`, `badItem`, `leaseLapsed(no holder/count)`, `agentFailed(failureKind)`, `commitFailed(exitCode)`, `workerLeftNoReport(exitCode)`, `orchestratorNoReport(exitCode)`, `unrecorded`. Separates C3 (`agentFailed .provider`) from `setupStep .build 1` or `leaseLapsed`. |
| `model` | `Option String` | **Yes** (when failure is model/provider/stall/fuse) | C2 (`providerStall` on a thinking model) and C3 (`provider` TLS failure) are specific to a model route; excluded for non-model steps like `worktree` or `commitFailed`. |
| `provider` | `Option String` | **Yes** (when model-related) | A provider outage across 30 items on one provider is ONE incident; a failure on provider A does not merge with provider B. |
| `hostClass` | `Option String` | **Yes** (arch/class, **never** host id) | A host-class issue (e.g., `omarchy-desktop` vs `cloud-microvm`) groups together; individual host names are **excluded** so a provider outage or baseline conflict across 5 hosts (C1) dedupes to ONE incident. |
| `failingStage` | `FlightRecord.Phase` | **Yes** | Separates `prepare` / `gate` / `landing` / `rounds` (derived from `FlightRecord.phases` or `RunFailedCause.step`). |
| `commit` | `Option String` | **Contextual / Versioned, NOT primary key** | If `commit` were in the primary signature key, 11 items landing on 11 successive commits with the same `conflictUnresolved` (C1) would create 11 separate incidents! Instead, `commit` and `image` are **recorded on each occurrence** and on the incident (`firstCommit`, `lastCommit`, `suspectCommit`), while the signature groups across commits until `resolved` (and a post-landing repeat **reopens** the resolved incident and names the landing commit as `suspectCommit`). |
| `image` | `String` | **Recorded on occurrence, NOT primary key** | Same reason as `commit`: an image digest bump during an ongoing failure must not split the incident; it is used for attribution in `Verify` and `InvestigationBrief`. |
| `itemId`, `runId`, `msgId`, `reason` prose | — | **Never** | Including item/run ids would prevent dedupe (C1's 11 items, C3's 3 runs, C4's 6 items); reading prose violates `AGENTS.md`. |

**Worked-case check on the signature:**
- **C1 (11 × `conflictUnresolved`):** All 11 have `(project, failure, conflictUnresolved, none, none, none, hostClass, landing)` -> **1 signature, 1 incident, count = 11**.
- **C2 (`providerStall` after 58 calls):** `(project, failure, providerStall, agentFailed .provider, model, provider, hostClass, rounds)` -> **1 signature**.
- **C3 (3 × `runFailed: provider`):** All 3 have `(project, failure, runFailed, agentFailed .provider, model, provider, hostClass, rounds)` -> **1 signature, count = 3**.
- **C4 (6 × `fuse`):** All 6 have `(project, failure, fuse, none, model, provider, hostClass, rounds)` -> **1 signature, count = 6**.
- **C5 (2 × blocked on missing external fact):** Both have `(project, failure, noAccess/missingInput, ..., rounds)` -> **1 signature, count = 2**.
- **Provider outage across 30 items:** All 30 have `(project, failure, runFailed, agentFailed .provider, model, provider, hostClass, rounds)` -> **1 incident, not 30 investigations**.

### 2.3 State machine (`IncidentState`) and proved transitions

```
  [open] ──(claim/start investigation)──> [investigating]
    │                                           │
    │ (no-investigate / transient-resolved)     ├──(diagnosis + fix items queued)──> [fixProposed]
    │                                           ├──(needs owner / meta-failure)────> [escalated]
    │                                           │
  [fixProposed] ──(fix item lands on main)──> [fixLanded]
    │                                           │
    │ (any fix item blocks / rejected)          │ (start watch)
    └──> [escalated]                            ▼
                                           [verifying]
                                                │
                        ┌───────────────────────┼───────────────────────┐
                        ▼                       ▼                       ▼
                   [resolved]              [reopened]              [escalated]
             (rate improved / 0)     (signature recurred        (worse / stall /
                        │             after fixLanded)           storm)
                        │                       │
                        └──(later occurrence)───┘──(re-triage)──> [investigating] / [escalated]
```

**States (8, closed inductive type):**
`open | investigating | fixProposed | fixLanded | verifying | resolved | reopened | escalated`

**Proved transition invariants (`Incident.lean`):**
- `step : IncidentState -> TransitionEvent -> Option IncidentState` (illegal transitions return `none`, never silently coerce).
- `dedupe_preserves_occurrence`: recording an occurrence against an existing non-terminal incident increments `occurrenceCount` by 1, appends `EvidenceRef`, updates `lastSeenAt`/`lastCommit`, and never drops the occurrence.
- `resolved_recurrence_reopens`: a new occurrence matching a `resolved` incident's signature transitions it to `reopened` and sets `suspectCommit := some occurrence.commit` (attributing the regression to the landing).
- `investigating_dedupes`: an occurrence matching an incident in `investigating | fixProposed | fixLanded | verifying` attaches its evidence and increments `occurrenceCount` **without** spawning a second investigation.
- `meta_never_loops`: an incident of `kind = meta` transitions directly to `escalated` and can never enter `investigating`.

---

## 3. When to investigate: truth table over typed facts + Judge

**Principle:** No fixed count (such as "investigate on N=3") decides. Instead, `Triage.decide` is a **total truth table** over:

1. **Typed facts (computed by code):**
   - `incidentState`: `new` (no prior incident for this signature) | `active` (`open`, `investigating`, `fixProposed`, `fixLanded`, `verifying`) | `resolved` (was resolved previously) | `reopened`.
   - `hasVerifiedMemory`: `Bool` — memory recall returned a promoted/verified note for this exact signature (`MemoryRecallJudge`).
   - `isTransientKind`: `Bool` — `blockKind ∈ retryKinds` (e.g., `runFailed`, `noAccess`) AND `occurrenceCount == 1` AND `!isRetry`.
   - `isMeta`: `Bool` — `incidentKind == .meta` (the failed run was itself an investigation).
   - `alreadyRetried`: `Bool` — `Requeue.isRetry itemId`.

2. **Judge's typed answers (via `Lung.Judge.send`, `noul` questions, failing closed):**
   - `isRepeatOrSystemic` (`noul`): given the occurrence's typed telemetry (e.g., 58 good calls before a stall in C2, or a `checksFailed` / `badPath` / `fuse`), is this a systemic fault rather than an isolated one-off?
   - `plausiblyTransient` (`noul`): is this plausibly a transient infrastructure blip (network reset, momentary 503) that a single retry covers?
   - `worthInvestigating` (`noul`): given the cost/impact and evidence, is an investigation worth its spend?

**Truth table (`Triage.decide`, failing toward investigating a REPEAT and NOT spending on a first transient occurrence):**

| Condition | Decision |
|---|---|
| `isMeta == true` | **`escalateImmediate`** (never open an investigation on a failed investigation) |
| `incidentState == active` (`investigating \| fixProposed \| fixLanded \| verifying`) | **`attachEvidenceOnly`** (dedupe: no new investigation; update count & evidence) |
| `hasVerifiedMemory == true` AND `knownFixApplicable` | **`applyOrSuggestKnownFix`** (skip redundant diagnosis; queue/propose the verified fix from memory, or escalate if protected) |
| `incidentState == resolved` (recurrence after resolution) | **`reopenAndInvestigate`** (mandatory: regression after a fix!) |
| `occurrenceCount >= 2` (repeat of an `open` / `reopened` signature) | **`openInvestigation`** (repeat always investigates, even if Judge is unavailable!) |
| `occurrenceCount == 1` AND `isTransientKind` AND `plausiblyTransient == yes` AND `isRepeatOrSystemic == no` | **`requeueOnceOnly`** (existing `Requeue` path; do not spend on an investigation yet) |
| `occurrenceCount == 1` AND (`!isTransientKind` OR `isRepeatOrSystemic == yes`) AND `worthInvestigating == yes` | **`openInvestigation`** (e.g., C2: 1st `providerStall` after 58 good calls, or `fuse` / `badPath`) |
| `Judge` unavailable on 1st occurrence | **`requeueOnceOnly`** if `isTransientKind`, else **`openInvestigation`** (fail closed toward safety: never silently drop a non-transient block) |

**Worked-case check:**
- **C2 (1st `providerStall` after 58 good calls):** `occurrenceCount == 1`, `isTransientKind` is false (`providerStall` is not in default `retryKinds` or Judge sees 58 good calls -> `isRepeatOrSystemic = yes`, `worthInvestigating = yes`) -> **`openInvestigation`** on first occurrence!
- **C3 (1st `runFailed: provider`):** `isTransientKind = true`, `plausiblyTransient = yes` -> **`requeueOnceOnly`**. **2nd `runFailed: provider`:** `occurrenceCount == 2` -> **`openInvestigation`** (regardless of Judge). **3rd `runFailed: provider`:** `incidentState == active` (`investigating`) -> **`attachEvidenceOnly`**.
- **Provider outage across 30 items:** Item 1 -> `requeueOnceOnly`; Item 2 -> `openInvestigation`; Items 3–30 -> `attachEvidenceOnly`. Result: **1 investigation, not 30**.

---

## 4. The investigation item

**Brief generation (`InvestigationBrief.render`):**
A **pure spec function** over typed data only (`Incident`, `List OccurrenceEvidence`, `List RecalledMemory`, `AutonomyPolicy`). Proved theorem (`brief_typed_only`): the brief is constructed solely from typed fields and opaque handle references (`runId`, `journalHandle`, `flightRecord`), never from unvalidated prose decisions.

**Execution:**
- Enqueued as an ordinary `pool` item with `profile = "investigator"` (data, not a new agent kind, `0006`/`0028`).
- **Read-only by default:** the investigator's jail mounts the repository read-only (`LUNG_JAIL_RO=1`) and grants read-only access to Postgres/ClickHouse/R2 evidence handles (`0070` V3). It cannot push commits or mutate state directly.
- **Typed outcome (`InvestigationOutcome`):**
  1. `diagnosed (cause : String) (evidence : List EvidenceRef) (proposals : List ProposedAction) (lesson : Option CandidateNote)` — root cause established, with one or more proposed actions (code items, config changes, or decision requests) and an optional lesson for reflective memory.
  2. `needsOwner (question : String) (evidence : List EvidenceRef) (recommendation : String)` — cannot be resolved within project autonomy; produces a `DecisionCard` (`0081`).
  3. `inconclusive (evidence : List EvidenceRef) (reason : String)` — evidence insufficient; transitions incident to `escalated` (never loops).

---

## 5. The fix and autonomy classification (`AutonomyClass`)

Every `ProposedAction` emitted by an investigation is submitted through the **same queue and the same gate** (`land-direct` / `tier1.sh`). Before enqueueing, `AutonomyClass.classify` (in `spec/`, aligned with `0081-consequence-gated-autonomy.md`) maps each action's typed target and effect to one of two classes:

| Autonomy Class | Condition (typed data only, non-compensatory floors) | Effect |
|---|---|---|
| **`withinAutonomy`** | Target paths are **disjoint** from `scripts/protected-paths.txt` (read from `origin/main`), target is inside the project's repository, action is reversible via `git revert`, touches no secret/credential, and estimated spend ≤ project ceiling | Enqueued as an ordinary worker `pool` item (`fixItemIds` updated; incident moves to `fixProposed`). Lands only if `tier1.sh` + `land-direct` pass. |
| **`mustAskOwner`** | **Any** floor holds: touches any path in `scripts/protected-paths.txt` (gate, lander, `tier1.sh`), edits `AGENTS.md` / charter / decisions, touches a credential or secret, spends beyond ceiling, acts outside the project, or is irreversible (e.g., data deletion, schema drop) | **Never** enqueued as a mutating worker item. Emits a typed `DecisionRequest` (`vbm-card` `DecisionCard`, `0081`) to the owner's inbox with the evidence, alternatives, and recommendation. Incident moves to `escalated` (or `fixProposed` awaiting authorization). |

**Proved theorem (`protected_never_autonomous`):** If `action.paths` intersects `protectedPaths` (or `action.touchesSecret` or `!action.reversible` or `action.outsideProject`), `classify policy action ≠ .withinAutonomy`.

**Worked-case check:**
- **C1 (shared baseline file):** Baseline file is not in `scripts/protected-paths.txt` -> `withinAutonomy` -> worker item queued -> lands through `tier1.sh` -> incident moves to `fixLanded`.
- **C5 (sandboxed worker needs external fact):** If fix is updating `.land/land.d/prepare` -> `withinAutonomy`. If fix requires adding a secret or loosening jail network policy -> `mustAskOwner` -> `DecisionRequest` to owner.

---

## 6. Verification (`Verify`)

Once a proposed fix lands (`fixLanded`, carrying `fixCommit` and `imageDigest`, `0070` V9), the incident transitions to `verifying`.

**How verification works without fixed time windows (`docs/limits.md`):**
- **Exposure-based comparison (`Verify.assess`):** Instead of a hardcoded "wait 7 days", `Verify` compares the signature's **post-fix recurrence rate** against its **pre-fix baseline exposure** from telemetry (`HealthReport` / `TelemetryEvent`):
  - Let `E_before` = exposure before `fixCommit` (number of runs in the same `(project, stage/route)` since `firstSeenAt`, with `K_before` occurrences of the signature).
  - Let `E_after` = exposure after `fixCommit` (number of runs since `fixCommit`, with `K_after` occurrences).
  - **Code decides on exact arithmetic (no floats, integer ratios/counts):**
    - If `K_after > 0` and post-fix rate `K_after / E_after` is not strictly lower (or Judge confirms the same root cause recurred): **`reopen`** (`suspectCommit := some fixCommit`).
    - If `K_after == 0` and `E_after ≥ E_before` (at least as much exposure as produced the failure before, with zero recurrences; or Judge confirms recovery on sufficient comparable exposure): **`resolve`**.
    - Otherwise (`E_after < E_before` and `K_after == 0`): **`continueWatching`** (stays in `verifying`, evaluated on each new relevant outcome/health projection).
- **Commit attribution (`0070` V9):** Every telemetry event carries `commit` and `image`; `Verify` attributes both improvement and regression directly to `fixCommit`. Rollback of a bad fix is `git revert <fixCommit>` (`0081`).

---

## 7. Memory: reflective retain and judged recall

Integrates directly with `docs/decisions/0076-memory-is-judged-and-reflective.md` and `docs/studies/memory-integration/redesign.md`:

1. **What is retained (`IncidentLesson`):**
   When an incident reaches `resolved` (or `escalated` with a confirmed diagnosis), the reflective retain step (`MemoryReflect`) formulates a typed `Note` (`docs/studies/memory-integration/redesign.md` §3.3) carrying:
   - `signature`: the exact `IncidentSignature` (provenance key)
   - `cause`: concise diagnosed root cause
   - `fix`: what resolved it (commit / pattern / owner decision)
   - `verified`: `Bool` (`true` only when `IncidentState == .resolved` via `Verify`; `false` if unverified)
   - `appliesWhen`: typed scope (project, model, hostClass, stage)
   - `evidence`: non-empty `EvidenceRef` pointing to the incident, fix commit, and verification outcome.
2. **How it is retained:**
   Judged (`durable`, `supported`, `new`, `secret`, `private`, `bank` choice) -> written to the **staging bank** (`MemoryStage`) -> reviewed by an independent reviewer item (`MemoryPromote`) -> promoted to the class bank (`lung-class-<profile>`) if general (e.g., C2 thinking-model stall, C3 TLS resume) or domain bank (`lung-domain-<project>`) if project-specific (e.g., C1 baseline file, C4 proof item sizing).
3. **How the next triage recalls it:**
   When `Triage` runs on a new occurrence, `MemoryRecallJudge` queries the attached banks using `IncidentSignature` + brief. If a **promoted, verified** note matches the signature (`useful = yes, misleads = no`), `Triage` skips redundant root-cause exploration (`applyOrSuggestKnownFix`): it either queues the verified fix pattern (if `withinAutonomy`) or attaches the verified lesson directly to the `DecisionRequest` / `InvestigationBrief`. A repeat of a `resolved` signature is therefore **measured as a regression** (not rediscovered from scratch).

---

## 8. Self-optimizing and self-improving

The same incident-and-memory machinery handles non-failure anomalies and process improvements without a second loop:

1. **Self-optimizing (`IncidentKind.performance`):**
   - `HealthReport` computes exact metrics over outcomes and `TelemetryEvent`: median/p90 `wallS`, `cacheShare`, `costPerLanding`, `busyMicro` (idle host capacity), and `gateStep.millis`.
   - When a metric regresses beyond its baseline or degrades across commits (`Health.status` or `StewardPlan` floor regression), a `performance` anomaly inbox message is emitted with signature `(project, performance, metricName, hostClass, stage)`.
   - Triage dedupes it into a `performance` incident, opens an investigation (comparing `FlightRecord` / `TelemetryEvent` before and after the suspect commit), proposes an optimization item (e.g., caching, factoring, route choice), verifies recovery on `HealthReport`, and retains the optimization lesson.
2. **Self-improving (`IncidentKind.process`, `0053` duty 11):**
   - `0053` duty 11: *"A duty that was done twice by hand becomes a line in [AGENTS.md, decisions, skills] or a program."*
   - When the same manual intervention (`DecisionRequest` resolution, manual rescue, or repeated `needsOwner` pattern) occurs twice with the same typed signature, `Triage` opens a `process` incident whose investigation proposes mechanising the rule (a spec/script/skill item, or a `mustAskOwner` decision card if it touches protected paths or charters).

---

## 9. Safety of autonomy

1. **No repair storm and no recursion:**
   - **Meta-failure rule:** If an item with `profile = "investigator"` (or a fix item spawned by an investigation) fails (`blocked`), it produces an incident of `kind = .meta`, which transitions immediately to `escalated` (`meta_never_loops`) and **never** opens a nested investigation.
   - **Dedupe:** Active incidents (`investigating | fixProposed | fixLanded | verifying`) absorb all matching occurrences without spawning new investigations.
   - **Progress judgment:** `Judge` checks whether an investigation or fix loop is making progress (same `Judge` pattern as `SpendQuestions` / `CallProgress`).
   - **Only existing runaway ceilings (`docs/limits.md`):** `LUNG_FUSE_USD` (money fuse), `orchestrate_wall_s` (wall budget), and `LUNG_CALLS_PER_HOUR` (call breaker). No new arbitrary retry counts.
2. **Impenetrable boundaries (what the loop may NEVER do):**
   - Never edit `scripts/protected-paths.txt`, `scripts/tier1.sh`, `scripts/tier1-clean`, `scripts/land-direct`, or signing keys.
   - Never edit `AGENTS.md`, project charters, or its own `AutonomyClass` floors.
   - Never read or emit secrets/credentials; never bypass `tier1.sh` or `land-direct`.
   - Never run an un-gated mutating worker from triage: every code change goes through the queue and the gate.
3. **Audit trail:**
   Every transition (`opened`, `deduped`, `investigationQueued`, `diagnosed`, `fixProposed`, `escalated`, `fixLanded`, `verified`, `resolved`, `reopened`) emits a typed `TelemetryEvent` and is recorded in Postgres (`incident_events`), attributable by `commit` and `image`.

---

## 10. The Lean specification: modules, theorems, ports, and slices

### 10.1 Modules (in `spec/LungSpec/`, `incubating: candidate vbm-self-heal` where general)

| Module | Responsibility | Key theorems (each with a non-vacuity `example` witness) |
|---|---|---|
| `IncidentSignature.lean` | `IncidentKind`, `CauseKey`, `IncidentSignature`, `signatureOf` | `signatureOf_total` (total over all inputs), `signatureOf_deterministic` (pure function of typed fields), `signatureOf_ignores_prose` (changing `reason`/`summary`/`itemId` leaves signature unchanged), `signatureOf_groups_provider_outage` (witness: two items on same provider/model/stage produce equal signatures) |
| `Incident.lean` | `IncidentState`, `Incident`, `Occurrence`, `step`, `recordOccurrence` | `step_legal_only` (no illegal state transition), `dedupe_preserves_occurrence` (count increments, evidence non-empty, no new incident created for active signature), `resolved_recurrence_reopens` (resolved + new occurrence -> `reopened` with `suspectCommit`), `meta_never_investigates` (`kind = meta` -> `escalated`, never `investigating`) |
| `Triage.lean` | `TriageFacts`, `TriageJudge`, `TriageDecision`, `decide` | `decide_total`, `decide_meta_escalates`, `decide_active_dedupes`, `decide_repeat_always_investigates` (2nd+ occurrence of open/reopened always opens investigation, even when Judge is `unavailable`), `decide_first_transient_requeues` (1st transient occurrence with Judge `plausiblyTransient = yes` -> `requeueOnceOnly`) |
| `InvestigationBrief.lean` | `BriefInputs`, `render`, `InvestigationOutcome` | `render_typed_only` (output depends only on typed incident, evidence handles, recalled notes, autonomy policy), `render_deterministic` |
| `AutonomyClass.lean` | `ProposedAction`, `AutonomyFloor`, `AutonomyDecision`, `classify` | `protected_never_autonomous` (any action touching `protectedPaths`, secrets, outside project, irreversible, or over ceiling -> `mustAskOwner`), `non_protected_reversible_autonomous` (non-vacuity witness of `withinAutonomy`) |
| `Verify.lean` | `Exposure`, `VerifyVerdict`, `assess` | `assess_total`, `assess_reopens_on_recurrence` (`K_after > 0` -> `reopen`), `assess_resolves_on_clean_exposure` (`K_after = 0 ∧ E_after ≥ E_before` -> `resolve`), `assess_no_premature_resolve` (`E_after < E_before` -> `continueWatching`) |

### 10.2 Ports

1. **Queue / Inbox port (`vbm-work` / Postgres `pgmq`):** Enqueues triage triggers, investigation items, and proposed fix items; receives outcomes.
2. **State Database port (Postgres, `0080`):** Stores `incidents`, `incident_occurrences`, `incident_events`, and `decision_cards` (`0081`) transactionally.
3. **Telemetry & FlightRecord port (`TelemetryEvent`, `FlightRecord`, `HealthReport`):** Supplies `K_before`, `E_before`, `K_after`, `E_after`, commit/image attribution, and performance anomalies.
4. **Memory port (`vbm-memory` / Prospecta, `0073`/`0076`):** Judged recall by signature and reflective retain into staging -> promoted banks.
5. **Judge port (`Lung.Judge`):** Evaluates `isRepeatOrSystemic`, `plausiblyTransient`, `worthInvestigating`, and progress checks, failing closed.

### 10.3 Order of slices (smallest real loop first, and what each deletes)

| Slice | What lands | Real end-to-end behaviour | What it deletes |
|---|---|---|---|
| **S1: Signature & Incident spec** | `IncidentSignature.lean`, `Incident.lean` (unwired) | Proved signature + 8-state machine + dedupe | — |
| **S2: Triage, Brief, AutonomyClass specs** | `Triage.lean`, `InvestigationBrief.lean`, `AutonomyClass.lean` (unwired) | Proved truth table, brief builder, protected-path floor | — |
| **S3: Smallest first live loop** | Postgres `incidents` table + inbox trigger on `blocked` + `Triage` + read-only `investigator` profile + `DecisionCard` output | **2nd occurrence of a signature posts ONE read-only investigation item whose diagnosis becomes a `DecisionCard` for the owner** | Deletes manual `lung-queue blocks --requeue` cron/cursor polling (`CURSORFILE` in `BlockDigest`/`Requeue` replaced by inbox trigger) |
| **S4: Autonomous fix submission** | Wire `AutonomyClass` so `withinAutonomy` proposals enqueue ordinary worker items through `tier1.sh` / `land-direct` | Safe non-protected fixes (e.g. C1, C4) are queued and landed automatically | Deletes manual rescue-item filing for non-protected fixes |
| **S5: Verification (`Verify.lean`) & Commit Attribution** | Wire `Verify.lean` over `TelemetryEvent`/`HealthReport` exposure; wire `reopen` + `suspectCommit` | Landed fixes are watched against pre-fix exposure and resolved or reopened automatically | Deletes manual post-fix watching |
| **S6: Memory integration (`0076`)** | Wire `IncidentLesson` into `MemoryReflect` / `MemoryStage` and signature recall into `Triage` | Verified fixes are remembered and applied/suggested on next triage | Deletes unverified/manual incident notes |
| **S7: Self-optimizing & Self-improving** | Wire `HealthReport` anomalies (`performance`) and repeated manual asks (`process`) into the same `Triage` trigger | Performance regressions and repeated manual duties open investigations automatically | Deletes manual health-report triage |
