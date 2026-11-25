# Application Framework Architecture and Lifecycle (Part 3 of 4)

Status: architecture and lifecycle specification (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.

Depends on Part 1 (`docs/framework/01-inventory.md`) and Part 2 (`docs/framework/02-contract.md`), whose strict status vocabulary (**SPECIFIED**, **BUILT**, **WIRED**, **RUNNING**, **PLANNED**, **MISSING**) is used throughout. Every claim about code cites the file where it was observed; unverified external inputs are noted in the final section.

---

## 1. The Fractal Coordination Model

Everything in the framework—from a single worker executing one task, through a project steward, portfolio steward, and organisation steward, to an investigator or conversational being—is an instance of **one coordination unit** (`0006`, `0028`, `0029`, `0053`, `0080`). There are no distinct agent implementations, no per-role code paths, and no host-local control loops.

### 1.1 The Coordination Unit

At every level `L`, the unit is the same ephemeral process running the same verified core (`LungSpec.AgentCore` / `lung-agent`) over shared Postgres + `pgmq` (`pool/sql/lung.sql`, `0080`):

| Aspect | Invariant Shape Across Every Level | Existing Specs & Status |
|---|---|---|
| **Process** | Ephemeral instance of a data `WorkProfile` on any host with slice headroom (`VbmDispatcher.Pool.ready`). | `LungSpec.{WorkProfile,Roles}`, `VbmDispatcher.{Tick,Run}` (**RUNNING**) |
| **Address & identity** | Optional `to` identity (a name for memory banks + orientation `AGENTS.md`, no per-identity lock); nameless workers omit `to` and supply `profile`. | `LungSpec.{Addressing,Identity,Instances}` (**WIRED** / flagged) |
| **Inputs** | One claimed `pgmq` inbox item (`intent`, `done_when`, `files`, `deps`, `needs`, `Addressing`) + Postgres `StatePort` snapshot + judged memory recall (`0076`). | `LungSpec.{WorkItem,Addressing,PlanState,MemoryPlan}` (**SPECIFIED** / **BUILT**) |
| **Outputs** | Exactly one closed `VbmWork.Outcome` (`done`, `doneWithAssumptions`, `blocked(kind, reason)`, `needsClarification(question, default)`), signed journal (`VbmJournal`), telemetry (`TelemetryEvent`), and reflective memory notes. | `VbmWork.Outcome` (**RUNNING**); `LungSpec.{TelemetryEvent,MemoryRetain}` (**BUILT** / **PLANNED**) |
| **Delegation** | Any level delegates downward by enqueuing a child item (`send` -> `pgmq` via `Addressing`) with `reply_to = <own_identity>`, `keys` (disjointness), and `deps` (DAG). | `LungSpec.{SendTool,StewardWakes.attachSteward}` (**SPECIFIED**) |
| **Reporting** | Child completion (`lung.finish` or `lung.reap`) atomically records `lung.outcome` and enqueues an `outcomeWake` item addressed to `reply_to` (`Addressing.reply`, `replyTo = none`). | `LungSpec.{Delivery,StewardWakes}` (**SPECIFIED**, unwired) |
| **Escalation** | When an action hits a constitutive floor, exceeds learned `cut` (`vbm-impact`), trips a circuit (`Pace.circuit`), or regresses a floor (`Health.status`), the level emits a typed `Ask` / 7-part `DecisionCard` (`vbm-card`) addressed upward (parent steward or accountable human). | `LungSpec.{PlanState.Ask,StewardPlan.Ask}` (**SPECIFIED**); `vbm-impact`, `vbm-card` (**PLANNED**) |
| **Steering** | An item with `about = <running_item_id>` is held unclaimable while the target runs and delivered at the target's next turn boundary; once ended, it becomes normally claimable. | `LungSpec.Addressing` (**WIRED**) |

**What differs between levels is strictly data:** `organisation -> portfolio -> project -> initiative -> item` hierarchy rows (`docs/studies/state-db/schema.md`), the identity's `AGENTS.md` orientation, its attached memory scopes (`class`, `domain`, `identity`), its `WorkProfile` toolset, and its `vbm-impact` `cap`/`cut` bounds.

### 1.2 The Typed Message Alphabet

All coordination crosses the queue and `StatePort` as typed records—never prose log parsing (`0026`, `AGENTS.md`):

- **Work & Wake Envelopes (`LungSpec.Addressing`, `LungSpec.StewardWakes`):** `outcomeWake` (worker finished/reaped), `timerWake` (delayed `pgmq` visibility message; replaces cron/timers), `askAnswered` (human/delegate resolved an `Ask`), `wakeHint` (`pg_notify` advisory only), and `steer` (`about = running_item_id`).
- **Dispatcher Machines (`VbmDispatcher.{Pool,Tick,Run}`):** `Tick` (`Local` host PSI/memory/disk readings -> `choose` -> `claim` with fencing `generation` -> `started | skipped | idle | lostRace`); `Run` (`beat` -> `renew` -> `finish` idempotent on retry, or `leaseLost` on refused renewal). **RUNNING**.
- **Orchestrator Machine (`VbmOrchestrator`):** `step : Config -> State -> Event -> State × List Action` across `preparing -> working(round) -> validating(round) -> judging(round) -> terminal` (`landed`, `blocked`, `needsClarification`), bounded only by `fuse` and wall deadline (`0040`). **RUNNING**.
- **Outcomes (`VbmWork.Outcome`):** 4 closed `Tag`s and 19 closed `Kind`s (`6` model-claimable such as `readOnlyPath`, `protectedPath`, `redBase`, `missingInput`, `noAccess`, `contradiction`; `13` harness-only such as `fuse`, `timeout`, `checksFailed`, `reviewFindings`, `conflictUnresolved`, `providerStall`, `unpriced`). **RUNNING**.
- **Steward Plan (`LungSpec.StewardPlan`):** `Inputs` (`backlog`, `held`, `queued`, `rows`, `charter`, `spend`, `floors`, `readings`, `goals`, `freeSlots`) -> `List Action` (`submit`, `askOwner`, `plan`, `alert`, `quiet`). **SPECIFIED** (unwired).

---

## 2. How the Five Autonomous Loops Follow From the Fractal Unit

Because every level shares the same queue, `StatePort`, `Judge` port, `VbmJournal`, and `vbm-impact` gate, higher-order autonomous behaviours emerge by composing the unit rather than building separate subsystems:

| Loop | Trigger & Typed Signals | What Decides (Code in `spec/`) | What Judges (Model via `Judge` / Agent) | Where It Stops | Status |
|---|---|---|---|---|---|
| **Factory (any work)** | Item enqueued -> `VbmDispatcher.Tick` claims by `needs`, `deps`, `keys`, PSI headroom. | `VbmDispatcher.Pool.choose`, `VbmOrchestrator.step`, `LungSpec.Spend`, `VbmWork.Outcome`. | Agent executes; `OrchJudge` decides convergence across rounds (`0040`). | `landed` / `done`, `fuse` (`LUNG_FUSE_USD`), wall deadline, `protectedPath`, or `needsClarification`. | **RUNNING** (worker/orchestrator); **SPECIFIED** (`Backlog.select` unwired) |
| **Self-building** | `outcomeWake` / `timerWake` to project steward -> `StewardPlan.plan` reads `PlanState`, `Health`, `Pace`. | `Health.status` (floor regression), `Pace.circuit` (2-strike stop), `Backlog.select` (disjoint `files`), `Pace.decide` (`freeSlots` vs `ready`). | Steward model factors goals into small disjoint items (`0053`, Duty 3); `lung-agent review` vets diffs (`0031`). | Regressed floor, open circuit, empty `ready` + nothing to plan (`quiet`), or `askOwner`. | **RUNNING** (manual queue feed + `land-direct`); **SPECIFIED** (`StewardPlan` unwired) |
| **Self-healing (`0078`)** | `blocked` / `reap` outcome (`outcomeWake`) or `HealthReport` / `FlightRecord` `Anomaly` -> triage identity. | `IncidentSignature.signatureOf` dedupes into 8-state `Incident`; `Triage.decide` truth table; `AutonomyClass.classify`. | `Judge` (`noul`) evaluates transient vs. systemic; `investigator` profile diagnoses read-only; `Verify` compares post-fix rate. | First transient occurrence (requeue once, no spend); `mustAskOwner` (`DecisionCard`) if fix hits protected/secret/irreversible floor; `escalated` on repeat after fix. | **WIRED** (manual `blocks --requeue`); **PLANNED** (`Incident`/`Triage`/`Verify` **MISSING**) |
| **Self-optimizing** | `HealthReport` (`spentPico`, `rounds`, cache share, wall time), `ProviderFailover` health, `Backlog` critical path (`0059`). | Smith's rule (`weight / cost`), Graham's critical-path bound (`0059`), `Failover.choose` (`0072`), `CallProgress` stream probe. | Steward factors critical-path bottlenecks (`0047`); `Judge` routes `fast`/`everyday`/`frontier` (`RouteRun`) and stream stalls (`CallProgress`). | Charter `budget` / `fuse`, `allowance_ledger` floor (`0071`), or owner `cap` on charter/model changes. | **RUNNING** (claim-time `Route` + `Judge`); **SPECIFIED** (`ProviderFailover`); **BUILT** (`CallProgress` off); **PLANNED** (`0059`, `0071`) |
| **Self-improving (`0076`, `0081`)** | Run end (`MemoryReflect`) + independent `OutcomeFact` (`reverted`, `red_main`, `incident_reopened`) + human `AskAnswer`. | `MemoryRecallJudge` truth table (`useful` && `!misleads`); `vbm-impact` `Learn.step` (`cut`, `streak`); `MemoryStage` promotion rules. | Reflector formulates evidence-cited `Note`s; `Judge` vets admission, bank routing, and secret check; `JudgeShadow` scores shadow runs. | Uncited/unjudged notes rejected; `0076` forbids enabling `LUNG_MEMORY` until judged; `cut` cannot cross `cap` or floors. | **BUILT** (unjudged `Lung.Memory` off); **PLANNED** (`0076` redesign, `vbm-impact`) |

---

## 3. Autonomy Under Risk and Consequence

Autonomy is **not** a static charter list (`docs/charters/*.json`, slated for deletion) and **not** a boolean feature flag (`0081-no-feature-flags.md`). It is a proved, event-sourced routing function (`vbm-impact`, `0081-consequence-gated-autonomy.md`, `docs/studies/impact/{model,learning,libraries}.md`).

### 3.1 Who Decides Which Action

For any proposed action `a` in a closed catalogue (17 classes in `LungSpec`, e.g., `code.land`, `queue.requeue`, `host.roll`, `charter.edit`), `vbm-impact` evaluates:
1. **Deterministic rule-based floors (code, never a model):** checks `origin/main` protected paths, credential refs, `Spend.Pico` against `LUNG_FUSE_USD` / `unpriced`, and reversibility (`git revert` / additive `pgroll`). Any hit sets `floored = true` (rank `4 = unbounded`).
2. **Blind `Judge` assessor:** rates ordinal consequences (`Likelihood`, `Severity`, `Irreversibility`, `Cost`, `Time`, `Reach`, `Uncertainty`) into a discrete `Risk` rank (`0..3`, or `4` if floored; uncertainty pushes risk up; worst consequence wins; failed/undecodable `Judge` fails closed to `unassessed`).
3. **Routing against `effectiveCut`:** `cut ≤ cap ≤ 3` for key `(accountable_human, project, action_class, profile_level)`:
   - `floored` or `unassessed` -> **`human`** (always, via 7-part `DecisionCard` in `vbm-card`).
   - `rank < effectiveCut` -> **`agent`** (autonomous execution; emits independent observation window).
   - `rank == effectiveCut` (the frontier) -> **`human`** (or **`delegate`** if non-floored and policy permits, though `delegate` answers never count as frontier evidence).
   - `rank > effectiveCut` -> **`human`**.

### 3.2 How the Learned Line Moves

`Learn.step` (`docs/studies/impact/learning.md` §1.2) is asymmetric by proof:
- **Down at once (`harmful(r)`):** One independent harm (`reverted`, `red_main`, `incident_reopened`, `regression`, or `owner_flag`) on an autonomous decision (`r < cut`) immediately sets `cut := cut - 1` and `streak := 0`.
- **Up slowly (`clean(r)` + `auditPass`):** Only a frontier decision (`r == cut`) answered as proposed by the **accountable human** (never a `delegate`, theorem `delegate_never_frontier`; never rubber-stamped) whose independent observation window closes cleanly increments `streak`. Off-frontier easy wins (`r < cut`) leave `streak` unchanged (`clean_off_frontier`). Raising `cut` by `1` (never above `cap ≤ 3`) requires `auditReady` (owner-configured `min_frontier_evidence`) plus a sampled `auditPass`.
- **Resets & decay:** `newDefinition` (new assessor model or class definition) lowers `cut` by `1` and clears `streak`; `decay` (measured inactivity relative to project cadence) lowers `cut` toward `start`, never raising it; `explicitCut` / `setCap` are human-authored overrides. Every change emits an inbox notice with a one-tap undo.
- **Kill switch:** `impact_shadow_all` forces all routing back to `human` immediately (`0081`).

### 3.3 Evidence Gates From Shadow to Autonomous (Never a Calendar)

Per `docs/studies/self-governance/handover.md` and `docs/studies/impact/learning.md`, a duty or action class moves from **shadow** (proposing actions to `steward_shadow_proposals` without mutating) to **autonomous** only on **measured evidence**, never elapsed calendar days:

| Transition Gate | Required Measured Evidence | What Disqualifies / Resets |
|---|---|---|
| **Shadow -> Frontier (`cut = 0 -> 1`)** | `0` missed must-asks on labelled replay (seeded from historical `red_main`/reverts) + owner-configured `JudgeShadow` / shadow agreement rate over measured cadence. | Any missed constitutive floor or `harmful` replay miss. |
| **Frontier raise (`cut -> cut + 1`)** | `streak >= min_frontier_evidence` (accountable human frontier answers only, non-rubber-stamped) + sampled `auditPass` with `0` faults, subject to `cut < cap`. | `override`, `harmful(r)`, `delegate` answer, rubber-stamp flag, or `newDefinition`. |
| **Duty handover (`handover.md`)** | Duty-specific zero-defect gates: e.g., Work Register (`0` missing threads, `0` stale blockers, `0` self-asserted evidence); Queue-Feeding (`>= 95%` agreement on disjointness/pacing, `0` `red_main` from mis-sized/conflicting submissions); Triage (`0` wrong-class auto-fixes). | Any `red_main`, duplicate escalation, or missed regression. |

### 3.4 What Never Becomes Autonomous

Two boundaries are permanently `human` (`0081`, `docs/studies/self-governance/handover.md` §3):
1. **The 7 Constitutive Floors (`vbm-impact` `Policy`, unreachable by learning via `floor_survives_learning`):**
   - `floor-protected-path` (`.land/*`, `scripts/tier1*`, `scripts/protected-*`, keys)
   - `floor-credential` (secret values, scopes, OAuth/App grants)
   - `floor-unrecoverable` (non-additive `pgroll` drops, history rewrites, unrecoverable deletes)
   - `floor-outside-project` (cross-project/cross-tenant writes, external systems)
   - `floor-cap` (raising `LUNG_FUSE_USD`, `budget`, or `autonomy_cap`)
   - `floor-rule-meaning` (editing `AGENTS.md`, charters, or decision definitions)
   - `floor-commitment` (external commitments, production/release declarations, public posts)
2. **Permanent Owner & Oversight Boundary:** Charter/goal weights, `autonomy_cap`, incident escalation when a fix fails twice, and onboarding/retiring projects.

---

## 4. The App Lifecycle

Every lifecycle transition is **typed data**, **one command**, or **an inbox message** (`docs/studies/cloud-parity/onboarding.md`, `0080`, `0082`).

| Stage | Data (DB / Git) | Command | Inbox Message / Event | Status |
|---|---|---|---|---|
| **1. Init & Onboard** | `ServiceDecl` JSON (`tenant`, `org`, `portfolio`, `project`, `charter`, `provider`, `secrets`, `steward`, `execution`); Postgres `tenants`..`charters` rows; `.land/` + `.lung/` vendored in repo (`software_forge`). | `lung-onboard --decl service.json` (idempotent; validates `LungSpec.ServiceDecl`, runs `StatePort` upsert, verifies broker secret refs & queue connectivity). | Enqueues initial `timerWake` to `<project>-steward`. | **MISSING** (`ServiceDecl`, `lung-onboard`); **RUNNING** (`vbm-land` init) |
| **2. Define** | `goals`, `initiatives`, `charters`, `provider_profiles`, `allowance_ledger` in Postgres (`0080`); `AGENTS.md` + `.agents/skills/` in repo. | `StatePort` transactions / `gateway` `POST /v1/commands` (`submit_work`, `answer_ask`). | `askOpened` / `askAnswered` wakes steward to update `PlanState`. | **SPECIFIED** (`PlanState`, `ProviderProfile`, `Gateway`); **PLANNED** (`StatePort` SQL) |
| **3. Build** | `items` (`files`, `deps`, `needs`) in `PlanState`; `.land/land.conf` (`LAND_TEST_CMD`, `LAND_RC_CMD`, `LAND_INERT`). | `lung-serve` / `lung-dispatch` -> `lung-work` -> `lung-orchestrate` -> `land-direct` (`land-release --rc` for releases). | `lung.send` -> `claim` -> `renew` -> `finish` -> `outcomeWake` to `reply_to`. | **RUNNING** (build/gate/land); **SPECIFIED** (`Backlog.select` unwired) |
| **4. Run** | Runtime `Deployment` binding (`0056`), tenant-scoped `WorkProfile`, RLS policies (`state-db/schema.md`). | Same `lung-agent` / `lung-serve` binaries with runtime credential broker & toolset (no code-edit tools). | Inbox `to = <being/advisor>` or `Gateway` command -> `ChatTrace` SSE + `outcome`. | **SPECIFIED** (`Tenant`, `Deployment`, `ChatTrace`); **PLANNED** (runtime products) |
| **5. Evolve** | `pool/migrations/NNNN_<name>.json` (`pgroll`, `0082`); `.land/pins.lock` pin bumps (`land-pin`). | `pgroll start` -> rolling host/container deploy (`StatePort.schemaVersion` `search_path`) -> `pgroll complete`; `land-direct` for code/pins. | `newDefinition` event on `vbm-impact` if assessor/class changed; `Incident` on regression. | **RUNNING** (`land-pin`); **PLANNED** (`pgroll` `0082`) |
| **6. Observe** | `VbmJournal` (hash-chained, HMAC-signed), `TelemetryEvent` (17+1 kinds), `FlightRecord`, `HealthReport`. | `lung-telemetry ship` (ClickHouse), `lung-queue health`, `lung-trace RUN` (CH + object store), `Gateway` `fleet.v1`..`chat.v1`. | `TelemetryEvent` stream; `Anomaly` inbox message to triage on regression or gap. | **RUNNING** (journals, `HealthReport`); **BUILT** (`lung-telemetry` off); **PLANNED** (`FlightRecord`, `Gateway`) |
| **7. Retire** | `InitiativeStatus.abandoned`, `ItemStatus.cancelled`, `Quals.draining = true`, `pgroll` contract drop (flagged `floor-unrecoverable`). | `lung-queue drain` / `cancel`; `pgroll` contract migration; revoke broker scopes. | `drain` -> drain exports evidence before host terminates (`0033`). | **RUNNING** (`cancel`, `draining`); **PLANNED** (evidence export, `pgroll`) |

---

## 5. Tenancy and Deployment Shapes

One codebase (`LungSpec.Deployment` + `LungSpec.Tenant`, **SPECIFIED** unwired) serves **local fleet**, **cloud tenant**, and **mixed** deployments (`0056`, `0070`, `0080`, `docs/studies/cloud-parity/inventory.md`). What is identical everywhere: Postgres + `pgmq` schema, `pgroll` migrations, RLS policies, `VbmDispatcher`/`VbmOrchestrator`/`LungSpec.AgentCore` logic, `VbmWork.Outcome` alphabet, and `Gateway` `*.v1` contracts. Only the **port adapters** and **connection/secret pointers** differ:

| Port / Concern | Local Fleet | Cloud Tenant | Mixed (e.g., Local Control + Cloud Workers, or Local + Managed DB) |
|---|---|---|---|
| **Queue & `StatePort`** | LAN Postgres + `pgmq`, `PGPASSFILE` / `h_<id>` role (`pool/sql/lung.sql`). | Managed Postgres (e.g., Supabase) + `pgmq`, TLS `verify-full`, polling fallback if pooler drops `LISTEN`. | Shared managed Postgres reached by both local hosts and cloud workers over TLS (`0080`). |
| **Compute & `JailPort`** | Fixed Linux hosts: `systemd --user` cgroup slice + `bwrap --unshare-all` + `lung-protected`. | Ephemeral Linux containers / microVMs (`linux/amd64`), per-run scoped tokens, `JailPort` container adapter. | Host `needs` labels (`"lean"`, `"gpu"`, `"cloud"`) route items via `VbmDispatcher.Pool.choose` to matching pools. |
| **Credentials (`SecretBroker`)** | Operator secret manager (`doppler run`, local key files)—**BUILT** ad-hoc. | Runtime Credential Broker minting short-lived per-run LLM keys, GitHub App tokens (`≤10m`), and storage tokens—**MISSING**. | Each pool binds its own `secrets` adapter in `Deployment`; builder pools never hold runtime/customer credentials (`0056`). |
| **Evidence & `TelemetrySink`** | Host-local `$LUNG_HOME` journals + `lung-telemetry` (currently off). | Object storage (e.g., R2) per-run prefix + ClickHouse `(tenant, ts)` sink—**PLANNED**. | Cloud workers must export evidence before container exit (`0033`); local hosts may share the same R2/ClickHouse sink. |
| **Build Cache (`0069`)** | Local Lake artifact cache + per-host build serialisation lock. | Object-store (R2) content-addressed Lake cache adapter—**MISSING**. | Same content hash; local and cloud workers share or mirror cache entries. |
| **Tenancy & Isolation** | Single-owner `h_<id>` roles today (**RUNNING**); `Tenant` + Postgres RLS (**PLANNED**). | Strict RLS per `tenant_id` / `project_id`; `Tenant.allowed` forbids cross-tenant `write` and requires explicit directional `read`/`send` edges. | Untenanted builder subjects (`Tenant.allowed_untenanted_none`) cannot access tenanted customer data (`0056`). |

---

## 6. Failure and Recovery: Fail-Closed Rules and What Waits

The framework never guesses, never silently drops work, and never falls back to local state files (`0080`, `0081`):

| Failure Condition | Rule (Fail Closed) | What Waits / Recovers | Spec / Code Pointer |
|---|---|---|---|
| **Shared Postgres unreachable** | Wait and fail closed; **never** fall back to a local file, spool, or cache (`0080`). | `VbmDispatcher.Tick` ends the tick without claiming; `StatePort` operations refuse. | `0080`, `VbmDispatcher.Tick` (**RUNNING** for queue) |
| **`pgroll` schema version mismatch** | Binary's compiled `StatePort.schemaVersion` `search_path` fails on missing view/version; refuses to run. | Rolling deploy completes or `pgroll rollback` restores previous versioned view. | `0082`, `docs/studies/pgroll/spike.md` (**PLANNED**) |
| **`Judge` unreachable or undecodable** | Returns `unjudged` / `unassessed`; truth tables (`Judge.decide1/2`) reject memory injection, round continuation, or autonomous routing. | Memory skips candidate (`0076`); `vbm-impact` routes to `human` (`0081`); orchestrator blocks (`runFailed`). | `LungSpec.{Judge,JudgeWire}` (**RUNNING**); `vbm-impact` (**PLANNED**) |
| **Unpriced model call or spend fuse** | `Spend.callCost` stops `unpriced`; `LUNG_FUSE_USD` hard-stops the run (`Outcome.blocked .fuse`). | Nothing extends `fuse`; item awaits steward triage (`0078`) or owner budget action. | `LungSpec.{Spend,RunLimits}` (**WIRED**) |
| **Worker crash or `pgmq` lease loss** | `Run` receives refused `renew` (`leaseLost`), stops worker, cleans up, reports nothing; `VbmJournal` preserves hash-chained steps; `lung.reap` closes exhausted deliveries. | Another host claims after visibility timeout (`120 s`); `--recover FILE` replays intact journal prefix; `reap` triggers `Triage`. | `VbmDispatcher.Run`, `VbmJournal`, `Lung.Store` (**RUNNING**) |
| **Human silence on `Ask` / `DecisionCard`** | `SilenceDefault` is strictly `wait` or `declineAndPark`—**never** `accept` (`0081`). | Initiative stays `waitingDecision` (`PlanState`) until accountable human answers; delayed `timerWake` reminds per policy. | `LungSpec.PlanState.SilenceDefault`, `vbm-card` (**SPECIFIED** / **PLANNED**) |
| **Autonomous harm or assessor drift** | `harmful(r)` immediately lowers `cut := cut - 1`, `streak := 0`; `impact_shadow_all` routes everything to `human`. | Affected class waits for accountable human frontier answers + `auditPass`. | `docs/studies/impact/learning.md`, `0081` (**PLANNED**) |
| **Lander conflict, race, or red base** | `land-direct` exits `11` (conflict), `12` (protected path), `17` (race); `VbmOrchestrator` feeds back whole report or blocks. | Exit `17` retries; exit `11` rebases; exit `12` blocks (`protectedPath`); red `main` is reverted by `git revert` (`triage-red`). | `.land/land-direct`, `VbmOrchestrator` (**RUNNING**) |

---

## Candour & Unverified Claims

- **External / absent inputs:** `docs/plan/70-components.md` is not present in this checkout, and `witt3rd/vbm` (`lib/*/card.toml`) is unreachable in this sandbox; hub library descriptions (`vbm-impact`, `vbm-card`, `vbm-strategy`, `vbm-scoreboard`) rely on `docs/decisions/` and `docs/studies/`.
- **Not executed here:** No `lake build`, `scripts/tier1.sh`, live Postgres/`pgroll`, or fleet host probes were run in this sandbox; **RUNNING** statuses cite repository measurements (`docs/verified-map.md`, `docs/studies/self-governance/duties.md`, `docs/studies/cloud-parity/inventory.md`).
- **Unwired / planned subsystems:** `StewardPlan`, `StewardWakes`, `PlanState`, `Backlog`, `Pace`, `Tenant`, `Deployment`, `ProviderProfile`, `Gateway`, `FlightRecord`, `vbm-impact`, `vbm-card`, `0076` reflective memory, `0078` self-healing (`Incident`/`Triage`/`Verify`), `0082` `pgroll`, and `ServiceDecl`/`lung-onboard` are **SPECIFIED** (unwired), **PLANNED**, or **MISSING** as marked above.
