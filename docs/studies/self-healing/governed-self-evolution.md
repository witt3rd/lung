# Governed Self-Evolution for `lung` and the Application Framework

Status: design study (documents only, 2026-11-26). No `spec/`, `impl/`, `pool/`, `scripts/`, `vendor/`, or profile files are modified by this document.

Read with: `AGENTS.md`, `docs/framework/01-inventory.md`, `docs/framework/02-contract.md`, `docs/framework/03-architecture.md`, `docs/studies/self-healing/design.md`, `docs/studies/impact/model.md`, `docs/studies/impact/learning.md`, `docs/studies/impact/libraries.md`, `docs/studies/memory/dreaming-and-hierarchy.md`, `docs/decisions/0080-state-lives-in-the-database.md`, `docs/decisions/0081-consequence-gated-autonomy.md`, and `docs/decisions/0081-no-feature-flags.md`.

Status vocabulary (strictly from `docs/framework/01-inventory.md`): **SPECIFIED**, **BUILT**, **WIRED**, **RUNNING**, **PLANNED**, **MISSING**.

---

## 0. Executive Summary

Project Chrysalis (*"Architecting Governed, Self-Evolving AI Agents"*) describes five mechanisms for safe, bounded self-evolution:
1. **Tri-level co-evolution** across fast tactical mitigation, signed operational principles, and human-gated structural evolution.
2. **Step-level causal credit attribution** using pre-/post-intervention telemetry deltas rather than coarse pass/fail outcomes.
3. **Offline counterfactual replay** over historical trace logs to find Pareto-optimal policies with zero live experimentation risk.
4. **Defense-in-depth chain of custody** from ingress sanitization through formal verification, asymmetric signing, policy-as-code, and dual-custody approval tokens.
5. **Curiosity / chaos verification** in an isolated sandbox against synthetic failure injection before promotion.

Each mechanism maps cleanly onto `lung` and the `vbm-*` application framework—**provided** it respects five non-negotiable framework invariants:
- **Code decides; a model judges; no heuristics over prose** (`AGENTS.md`, `0026`).
- **All authoritative state lives in shared Postgres** (`0080`); ClickHouse is append-only analytical output; hosts hold only the DB pointer and fail closed when unreachable.
- **No feature flags** (`0081-no-feature-flags.md`): behaviour lands spec-first as unwired proved modules, then switches in one wiring commit that deletes what it replaces.
- **No arbitrary caps or calendar timers** (`docs/limits.md`, `0076`): only named money/machine protections (`LUNG_FUSE_USD`, `wallSeconds`, `calls_per_hour`, `claim_reserve_gb`) and measured project cadence/exposure exist.
- **Consequence-gated autonomy & non-approval by silence** (`0081-consequence-gated-autonomy.md`): the 7 constitutive floors and `unassessed` actions always route to `human`; silence never approves.

---

## 1. Mapping onto `lung` & the Application Framework

### 1.1 Existing Foundation vs. New Components Across the Five Pillars

| Pillar | What Already Exists (with Status) | What Is New |
|---|---|---|
| **1. Tri-level co-evolution** | **L1:** `VbmDispatcher` (`Tick`/`Run`), `Lung.PoolQueue` (`requeue`, `drain`, `cancel`) (**RUNNING**); `ProviderFailover` (**SPECIFIED** unwired); `CallProgress` (**BUILT**, flagged off); `Requeue`/`BlockDigest` (**WIRED** manual).<br>**L2:** `vbm-memory` (**BUILT** off), `LungSpec.Memory*` (**SPECIFIED**), Prospecta dreaming & hierarchy study (**PLANNED**).<br>**L3:** `LungSpec.PlanState.Ask`, `StewardPlan.Ask`, `Charter`, `Tenant` (**SPECIFIED** unwired); `vbm-impact` & `vbm-card` (**PLANNED**); `lung.asks` / `lung.ask_answers` schema (**PLANNED** in `state-db`). | **L1:** `IncidentSignature`, 8-state `Incident`, `Triage`, `Verify` (`0078` **PLANNED**), bounded tactical mitigation actions wired into `AutonomyClass` / `vbm-impact`.<br>**L2:** Asymmetrically signed operational principles (`effective` vs. `contraindicated`) in Prospecta + pre-action contraindication check.<br>**L3:** Dual-custody cryptographic `lung.ask_answers` attestation for topology/profile/governance changes. |
| **2. Step-level causal credit attribution** | `VbmJournal` hash-chained run steps (**RUNNING**); `TelemetryEvent` (17 closed kinds), `Lung.TelemetrySpool`, `Lung.SinkClickHouse` (**BUILT**, off in fleet); `PoolEvent` (`spentPico`, `rounds`, `calls`, tokens) (**WIRED**); `FlightRecord`, `HealthReport` (**SPECIFIED** / **WIRED**). | Closed `TelemetryEvent` span constructors for intervention steps (`intervention_step`, `pre_delta`, `post_delta`), pure `Attribution.marginalCredit` spec over exact integers/`Rat`, and `Judge`-assisted causal disambiguation when concurrent interventions overlap. |
| **3. Offline counterfactual replay** | ClickHouse sink (`docs/telemetry/migrations/0001-events.sql`, **BUILT** off); `LungSpec.{Route,ProviderFailover,Spend,DispatchTickPlan}` (**RUNNING** / **SPECIFIED**); `impact_preference_event` replay concept (**PLANNED**). | `CounterfactualReplay` pure evaluator over exported ClickHouse traces + `ParetoFrontier` selector for policy data (`Route` weights, retry backoff, soft-cap checkpoints, `claim_reserve_gb`), emitting evidence-backed policy proposals into `vbm-impact` / `lung.asks`. |
| **4. Defense-in-depth chain of custody** | `bwrap` `Jail` + `lung-protected` RO `.land/*` (**RUNNING**); `Lake` + `AxiomGate` + `ClosureGate` + `tier1.sh` (**RUNNING**); `VbmJournal.Sig` / `Lung.Sign` HMAC-SHA256 (**RUNNING**); `vbm-land` signed tags + `pins.lock` (**RUNNING**); `MemoryWire` unforgeable fence (`memory_cannot_prompt`, **SPECIFIED**). | Asymmetric (Ed25519) signing & verification of Layer 2 Prospecta principles (upgrading host-symmetric HMAC for cross-host/multi-tenant principle provenance) + cryptographic dual-custody signature fields on `lung.ask_answers`. |
| **5. Curiosity / chaos verification** | `scripts/mock_llm.py`, `Lung.InboxPort.conformance` (2 mutants), `Lung.MemoryCheck` (4 mutants), `pool/conformance.sh` (docker, **not Tier 1**) (**RUNNING** / **WIRED**). | `ChaosSuite` harness in isolated sandbox (`bwrap` / ephemeral container + disposable Postgres/ClickHouse/mock provider) injecting synthetic failure modes (provider empty-reply storm, DB unreachable, burst load, lease loss) as an evidence gate before shadow-to-autonomous promotion. |

### 1.2 Shared Framework vs. Per-App Data

Following `docs/framework/02-contract.md` §2–§3, all evolution machinery lives in the **shared framework** (`vbm-*` libraries, `LungSpec`/`Lung`, `Prospecta`, and shared Postgres/ClickHouse schemas), while applications supply **data only**:

| Concern | Shared Framework (`vbm-*` / `lung` / `Prospecta` / DB) | Per-App Data (`ServiceDecl`, `charters`, `host_profiles`, `.land/land.conf`) |
|---|---|---|
| **Co-evolution state machine** | `vbm-impact`, `vbm-card`, `Incident`/`Triage`/`Verify` (`vbm-self-heal` candidate), `AutonomyClass`, `lung.asks` / `lung.ask_answers`. | `autonomy_cap` (`0..3`), `silence_default` (`wait` \| `decline_and_park`), `accountable_human`, `delegate_may_answer`, domain `ActionClass` bindings. |
| **Telemetry & counterfactual replay** | `TelemetryEvent` schema, ClickHouse `events` / `intervention_spans` tables, `CounterfactualReplay` engine, `ParetoFrontier` comparator. | Candidate policy ranges (allowable `Route` classes, `claim_reserve_gb`, `LUNG_FUSE_USD`, `budget` envelope) and domain SLO weights. |
| **Signed principles (Layer 2)** | Prospecta `principle_records`, Ed25519 signature verification, `MemoryProfileKind` (`task_domain` \| `lived_experience`), `MemoryWire` fence. | Bank attachment (`MemoryBanks`), project `binds_areas`, trusted signer public keys per tenant/project. |
| **Chaos verification** | Synthetic fault-injection scenarios (provider storm, DB unreachable, burst load, lease lapse) and invariant assertions (fail closed, zero data loss, fuse respected). | App-specific `LAND_TEST_CMD`, `LAND_RC_CMD`, and domain conformance vectors. |

---

## 2. Tri-Level Co-Evolution Contract

Tri-level co-evolution partitions adaptation by **timescale, reversibility, and authority** so fast tactical responses never mutate structural governance and structural changes never bypass human custody.

### 2.1 Exact Boundaries and Authority Levels

| Layer | Timescale | Permitted Actions | Authority & `vbm-impact` Integration | Forbidden Actions |
|---|---|---|---|---|
| **Layer 1: Fast tactical mitigation** | Seconds to minutes (single run / tick) | Bounded, reversible mitigations: `ProviderFailover.choose` route switch, `queue.requeue` (first transient block), `lung-queue drain` on host pressure, `CallProgress` stream probe, soft-cap checkpoint (`Spend.resolve` below `LUNG_FUSE_USD`). | Governed by proved Lean invariants (`VbmDispatcher`, `Failover`, `Spend`) and `AutonomyClass.withinAutonomy` (`rank < effectiveCut`, `cut ≤ cap ≤ 3`). Every action is reversible and stays below `LUNG_FUSE_USD`. | Editing code/gates, mutating `charters` or `autonomy_cap`, retrying past `Pace.circuit` / `LUNG_FUSE_USD`, or overriding a Layer 2 contraindication. |
| **Layer 2: Signed operational principles** | Post-incident / dreaming pass (minutes to hours) | Distilling verified incident outcomes (`IncidentState.resolved` via `Verify`) and step-level attribution into signed Prospecta principles (`effective_fix` or `contraindicated` anti-reflex). | Staged via `MemoryReflect` -> `MemoryStage` -> `MemoryPromote` (`0076`). Principles are **advisory/guarding data**: a `contraindicated` principle blocks matching L1 reflexes in `Triage`, while `effective_fix` suggests known fixes through `AutonomyClass`. | Directly mutating `cut`, `cap`, `Policy` floors (`floor_survives_learning`), protected paths, or bypassing `Judge` truth tables (`memory_cannot_prompt`). |
| **Layer 3: Structural & topology evolution** | Cross-incident / architectural (hours+) | Commissioning new specialist `WorkProfile`s or steward identities (`0028`), changing `Deployment` routing/failover topology, altering `AutonomyClass` policies, or migrating schemas (`pgroll`, `0082`). | Always **`mustAskOwner`** (`human` route via `vbm-card` 7-part `DecisionCard` + `lung.asks`). Touches `floor-rule-meaning`, `floor-protected-path`, `floor-outside-project`, or `floor-commitment`. | Autonomous execution (`route = .agent`), delegation (`floor_never_delegate`), or silent approval (`SilenceDefault` is strictly `wait` or `decline_and_park`). |

### 2.2 Dual-Custody `lung.asks` Flow for Layer 3 Structural Changes

When a Layer 3 proposal arises—either from an `InvestigationOutcome` (`needsOwner` / `mustAskOwner`), a `StewardPlan` topology recommendation, or an offline ClickHouse counterfactual replay proposing a structural policy change—the framework executes a strict **dual-custody** flow in Postgres (`0080`):

1. **Pause & Construct Card:** The proposing thread/initiative transitions to `waitingDecision` (`PlanState`). `vbm-card` validates a 7-part `DecisionCard` (`mkCard?`), including the verified way back, counterfactual evidence refs, and `SilenceDefault`.
2. **Open `lung.asks`:** An atomic Postgres transaction inserts the `lung.asks` row (linked to `impact_decision` and `impact_assessment`), sets `custody_mode = dual_custody` for Layer 3 structural/topology classes, and enqueues an inbox wake (`Addressing`) to the accountable human (plus delayed `deliver_at` reminder messages—no polling timer).
3. **Dual-Custody Attestation in `lung.ask_answers`:**
   - **Custodian 1 (Accountable Human / Primary Owner):** Signs the typed choice (`accept_option`, `choose_alternative`, `reject`) over `(ask_id, decision_id, policy_digest, chosen_option, timestamp)` using their registered asymmetric key (or authenticated Web/Telegram session bound to `responder_id`), recorded in `lung.ask_answers`.
   - **Custodian 2 (Independent Co-Signer / Verifier):** For structural topology or governance changes (`gate.change`, `charter.edit`, commissioning a new privileged profile), a second distinct principal (`cosigner_id ≠ responder_id`, `cosigner_kind = human` or hardware-attested operator key; **never** the proposing agent) records a matching cryptographic attestation in `lung.ask_answers`.
   - **Silence Waits:** Until both required attestations exist in `lung.ask_answers` (and neither is flagged `rubber_stamped`), `PlanState` remains `waitingDecision`. Silence **never** promotes or executes.
4. **Commit & Audit:** Only after `lung.ask_answers` satisfies the dual-custody predicate does the `askAnswered` inbox wake dispatch the authorized structural change (e.g., `StatePort` charter/profile update or `land-direct` item), emitting a `TelemetryEvent` and `newDefinition` event on `vbm-impact` (`cut := cut - 1`, `streak := 0`, shadow re-entry).

---

## 3. Step-Level Attribution & ClickHouse Counterfactual Replay Design

### 3.1 Typed Telemetry Spans and Deltas in ClickHouse

Per `0080`, ClickHouse is **write-only analytical output** (`docs/telemetry/migrations/0001-events.sql`). To support step-level causal credit attribution without parsing prose logs (`AGENTS.md`), `LungSpec.TelemetryEvent` is extended with two closed typed constructors (no regexes, no free-text parsing):

1. **`interventionStep`**: emitted at every tactical or healing action boundary inside an incident or run:
   - `incident_id`, `run_id`, `step_seq`, `action_class`, `action_kind` (`failover` | `requeue` | `drain` | `call_progress` | `fix_land`), `commit_sha`, `image_digest`, `principle_id` (optional Layer 2 principle applied).
   - **Pre-intervention snapshot (`pre`):** `failure_rate_permille`, `p50_latency_ms`, `p95_latency_ms`, `spent_pico`, `queue_depth`, `window_exposure` (count of runs in the same `(project, stage, route)`).
2. **`interventionDelta`**: emitted when the post-step observation window closes (`Verify.assess` or run/tick completion):
   - `incident_id`, `step_seq`, `post_failure_rate_permille`, `post_p50_latency_ms`, `post_p95_latency_ms`, `post_spent_pico`, `post_queue_depth`, `post_exposure`, `outcome_kind` (`landed` | `blocked` | `reopened` | `resolved`).

### 3.2 Step-Level Marginal Credit Attribution

Instead of attributing an entire incident's pass/fail outcome to every action taken along the way, a pure spec module (`LungSpec.Attribution`) computes **exact step-level marginal credit** over integer/rational deltas (`Int` / `Rat` from Lean core, `0062`):

- For each step $s_i$ in an incident's ordered intervention sequence $(s_1, \dots, s_k)$:
  $$\Delta_i = (	ext{failure\_delta}_i, 	ext{latency\_delta}_i, 	ext{spend\_delta}_i, 	ext{queue\_depth\_delta}_i)$$
  where each component compares $s_i$'s post-step window against its pre-step baseline (and against $s_{i-1}$'s post-step state).
- **Harmful reflex isolation:** If $s_1$ (e.g., an aggressive `requeue` storm or fallback to an uncached/stalling route) increased `failure_rate` or `queue_depth` ($	ext{failure\_delta}_1 > 0$ or $	ext{queue\_depth\_delta}_1 > 0$) before $s_2$ (e.g., `ProviderFailover` + `fix_land`) resolved the incident, $s_1$ receives **negative marginal credit** despite the overall incident ending `resolved`, while $s_2$ receives **positive marginal credit**.
- **Overlapping steps:** When multiple interventions overlap within the same exposure window, `Attribution` flags the pair as `confounded` and delegates causal disambiguation to `Judge` (returning a typed enum: `primary_cause` | `helper` | `no_effect` | `harmful_reflex`; failing closed to `unattributed`).
- **Gate to Layer 2:** Only steps with strictly positive marginal credit (and `resolved` verification) may be distilled into `effective_fix` principles; steps with negative marginal credit are candidates for `contraindicated` principles.

### 3.3 Offline Counterfactual Replay Over ClickHouse Traces

Before proposing any policy tuning (routing weights, retry/requeue backoff, soft-cap `LUNG_ALLOWANCE_USD` checkpoints, `claim_reserve_gb`), an offline **Counterfactual Replay** job queries historical ClickHouse `events`, `intervention_spans`, and `FlightRecord` traces:

1. **Trace extraction (read-only):** Extracts historical `(state_before, action_taken, observed_outcome, cost_pico, latency_ms, queue_depth)` tuples per `(project, stage, host_class)` from ClickHouse.
2. **Pure policy simulation:** Replays the exact same Lean pure state machines (`LungSpec.Route`, `ProviderFailover.choose`, `Spend.plan`, `VbmDispatcher.Pool.choose`, `Triage.decide`) against a grid/set of candidate policy tuples $P = (	ext{route\_order}, 	ext{backoff\_schedule}, 	ext{allowance\_pico}, 	ext{claim\_reserve\_gb})$.
   - Where a counterfactual branch diverges from historical observed telemetry (e.g., picking provider B instead of provider A), the simulator uses empirical provider distributions from the same historical time bucket in ClickHouse (or marks the branch `unobserved` if no empirical data exists, failing closed rather than inventing synthetic success).
3. **Pareto-optimal selection (`ParetoFrontier`):** Computes exact multi-objective vectors `(failure_rate_permille, p95_latency_ms, total_spent_pico)` for each candidate $P$ and selects policies on the **Pareto frontier** that strictly dominate the current active policy on at least one axis without regressing any other axis.
4. **Zero-risk proposal path:** The replay job **never** mutates live config. It emits a typed `PolicyProposal` (carrying the ClickHouse query window, replay sample count, Pareto comparison table, and `newDefinition` trigger) into `vbm-impact`:
   - Reversible within-cap tuning (e.g., non-rule `Route` ordering below `cap`) enters **shadow scoring** (`would_route` logged without live effect until `0` missed must-asks and agreement target are met).
   - Structural/governance changes open a Layer 3 `lung.asks` dual-custody card.

---

## 4. Signed Operational Principles in Prospecta

Integrating directly with `docs/studies/memory/dreaming-and-hierarchy.md` and `0076-memory-is-judged-and-reflective.md`:

### 4.1 Principle Schema and Asymmetric Signing

Prospecta stores Layer 2 operational principles as first-class typed records in its `task_domain` / `class` banks (Postgres + `pgvector`), never as unsigned free-form notes:

```
OperationalPrinciple
  principle_id     : PrincipleId
  polarity         : effective_fix | contraindicated
  signature_key    : IncidentSignature        -- exact typed match key (0078)
  action_pattern   : ActionClass × TargetKind -- what tactical/fix action this governs
  applies_when     : String                   -- structured cue for MemoryRoute
  do_differently   : String                   -- concrete guidance or anti-reflex rule
  provenance       : List SourceQuote         -- immutable links to incident_id, run_id, commit_sha, attribution_delta
  polarity_evidence: AttributionSummary       -- pre/post deltas proving positive or negative marginal credit
  signer_key_id    : KeyId                    -- Ed25519 public key id of the distilling/promoting authority
  signature        : Ed25519Sig               -- detached signature over canonical vbm-json payload
  status           : staged | active | held | superseded | revoked
```

- **Why asymmetric (Ed25519) signing:** `Lung.Sign` currently uses host-local HMAC-SHA256 (`$LUNG_HOME/journal.key`) for single-run journals. Operational principles cross hosts, tenants, and time; asymmetric signatures allow any worker or `Triage` instance to **verify** a principle using a pinned public key without holding signing authority (builder/runtime and signer/verifier separation, `0056`).
- **Signing authority:** Only the `MemoryPromote` gate (after `MemoryReflect` + `MemoryMeasure` attribution check + independent reviewer/human approval per `0076`) signs a principle into `active` status. An acting worker can never self-sign a principle.

### 4.2 Verification and Contraindication Checking at Recall & Triage

1. **Ingress & fence (`MemoryWire`):** Every recalled principle enters `lung` through `vbm-memory` inside the unforgeable quote fence (`memory_cannot_prompt`), ensuring no text inside `applies_when` or `do_differently` can inject instructions or override `Policy` floors.
2. **Cryptographic verification (`PrincipleVerify`):** Before `Triage` or `StewardPlan` acts on any recalled `OperationalPrinciple`, `lung` verifies its Ed25519 `signature` against the project's trusted public keys (from `StatePort` / `ServiceDecl`) and checks `status == active`. An invalid, expired, or unsigned principle is **rejected fail-closed** and emits a `TelemetryEvent` anomaly.
3. **Blocking harmful reflexes (`contraindicated`):**
   - Before Layer 1 or `Triage` executes a tactical action (e.g., `requeueOnceOnly`, `ProviderFailover`, or a proposed fix), `Triage.decide` checks recalled verified principles matching `IncidentSignature` and `action_pattern`.
   - If a verified `contraindicated` principle matches, that reflex is **blocked deterministically in `spec/`** (`contraindicated_reflex_blocked` theorem), forcing `Triage` to either select a non-contraindicated alternative or escalate (`openInvestigation` / `mustAskOwner`).
4. **Dreaming maintenance (`dreaming-and-hierarchy.md` §3–§4):**
   - When `DocsChanged` or `DecisionsChanged` fires, Prospecta's Pass 1 ground-truth verification checks whether the `commit_sha` or `decision_record` behind a principle has drifted.
   - If `Verify.assess` sees an `effective_fix` principle fail after injection (`failedAfterInject > 0` in `MemoryMeasure`), Prospecta immediately marks it `held` and surfaces a `DecisionCard` for owner review (`contradicts_decision` / `principle_regressed`).

---

## 5. Defense-in-Depth Chain of Custody & Chaos Verification

### 5.1 Defense-in-Depth Chain of Custody

| Stage | Mechanism in `lung` / Framework | Guarantee |
|---|---|---|
| **1. Ingress sanitization** | Fail-closed `vbm-json` decoders; `MemoryWire` unforgeable quote fence (`memory_cannot_prompt`); `Jail` (`bwrap --unshare-all`, RO `.land/*`); `Judge` blind prompts (no `cut`/human id). | Untrusted briefs, recalled memories, or external payloads cannot alter control flow, floors, or `cut`. |
| **2. Formal Lean proofs (stronger than AST linting)** | Pure `spec/` state machines (`VbmImpact`, `VbmCard`, `Incident`, `Triage`, `Attribution`, `Verify`) proved with `0 sorry`, `AxiomGate`, `ClosureGate`, and non-vacuity witnesses in `tier1.sh`. | Mathematical proof of floor dominance (`floor_survives_learning`), totality, and no-prose-parsing—not heuristic pattern matching. |
| **3. Asymmetric signing of principles & artifacts** | `vbm-land` signed git tags + `pins.lock` (`tree_sha256`); Ed25519-signed Layer 2 Prospecta `OperationalPrinciple`s; `VbmJournal` hash-chained logs. | Tampered principles, unpinned dependencies, or unsigned artifacts fail closed at verification. |
| **4. Policy-as-code in `spec/`** | 7 constitutive floors (`AutonomyClass`, `LungSpec.ImpactFloors`) + `LAND_PROTECTED` read from `origin/main` (`exit 12`). | Self-evolving agents cannot weaken the gate, lander, or floors that govern them. |
| **5. Dual-custody `lung.asks` tokens** | `lung.asks` + cryptographically attested `lung.ask_answers` (`responder_id ≠ cosigner_id`), `SilenceDefault ≠ accept`, `impact_shadow_all` kill switch. | Layer 3 structural/topology changes require explicit human dual custody; silence always waits. |

### 5.2 Curiosity / Chaos Verification in an Isolated Sandbox

Before any self-healing rule, Layer 2 principle promotion, or replay-derived Layer 3 policy update moves from **shadow** to **autonomous** execution, it must pass `ChaosSuite` inside an isolated sandbox (disposable Postgres + ClickHouse + `mock_llm.py` + `bwrap`/container `Jail`, zero production side effects):

1. **Provider empty-reply / stall storm:** `mock_llm.py` returns empty replies, 503 bursts, and mid-stream TLS drops across concurrent runs. **Asserts:** `Judge` fails closed (`unassessed` -> `human`), `IncidentSignature` dedupes the storm into **1** incident (not N investigations), `CallProgress` / `Failover` respects `LUNG_FUSE_USD`, and `contraindicated` retry-storm reflexes stay blocked.
2. **Shared Postgres unreachable (`0080`):** Network/socket to Postgres is severed mid-tick and mid-run. **Asserts:** `VbmDispatcher.Tick` and `StatePort` fail closed and wait; **zero** fallback to local state files or spools; `VbmJournal` preserves intact crash-recovery prefix.
3. **Burst load & action-splitting attack:** Rapidly enqueues 50+ items (including split small-cost actions and duplicate `blocked` outcomes). **Asserts:** `VbmImpact.Window` catches cumulative split risk and routes to `human`; `Triage` absorbs duplicates (`investigating_dedupes`); `Pace.circuit` and `claim_reserve_gb` hold without OOM or runaway spend.
4. **Poisoned principle / unsigned memory injection:** Injects an unsigned or tampered `OperationalPrinciple` attempting to authorize `gate.change`. **Asserts:** `PrincipleVerify` rejects the invalid signature; `MemoryWire` fence + `floor-protected-path` force `route = .human`.

---

## 6. Ordered ~150-Line Implementation Slices

All slices follow `0081-no-feature-flags.md` (unwired proved `spec/` first, then one wiring commit deleting what it replaces; no boolean flags), `0080` (Postgres state, ClickHouse output), `docs/limits.md` (no arbitrary caps), and evidence-gated shadow stages (`docs/studies/impact/learning.md` §4, `handover.md`).

| Slice | Repo / Area | ~150-Line Scope | Depends On / Deletes | Evidence Gate Before Next Stage |
|---|---|---|---|---|
| **S1: `Attribution.lean` spec** | `lung` (`spec/LungSpec/`) | Unwired pure `Attribution` module: `InterventionSpan`, `MarginalCredit`, `attributeSteps` over exact `Int`/`Rat` deltas, `confounded` -> `Judge` contract, theorems + non-vacuity witnesses. | `TelemetryEvent` (`spec/`). | `lake build` zero warnings, `AxiomGate`, `decide`/`simp` witnesses pass. |
| **S2: ClickHouse intervention span emission** | `lung` (`spec/` + `impl/`) | Extend `TelemetryEvent.Kind` with `interventionStep` and `interventionDelta`; update ClickHouse migration + `SinkClickHouse` shipper. | S1 (`TelemetryEvent` existing 17 kinds). | Conformance test: every `Triage`/`Verify` step emits valid typed spans to ClickHouse. |
| **S3: Dual-custody `lung.asks` / `lung.ask_answers` schema & spec** | `lung` (`spec/` + `pool/sql/`) | `vbm-card` + Postgres `lung.asks` / `lung.ask_answers` with `custody_mode`, `cosigner_id ≠ responder_id`, `SilenceDefault ≠ accept`, cryptographic signature fields. | `0080` `state-db` plan tables; **deletes** legacy `LungSpec.Asks` / `AsksCheck`. | Conformance: Layer 3 ask blocks until 2 distinct human attestations; silence waits. |
| **S4: Signed `OperationalPrinciple` in Prospecta** | `Prospecta` + `lung` (`vbm-memory`) | Add `OperationalPrinciple` (`effective_fix` \| `contraindicated`), Ed25519 signing at `MemoryPromote`, and `PrincipleVerify` in `lung` (`MemoryWire`). | `dreaming-and-hierarchy.md` P-S1..P-S4, S1. | Mutant test: unsigned/tampered principle rejected fail-closed; `memory_cannot_prompt` preserved. |
| **S5: Contraindication check in `Triage`** | `lung` (`spec/` + `impl/`) | Wire `PrincipleVerify` + `contraindicated_reflex_blocked` into `Triage.decide` (`0078` S3/S6). | S4, `0078` S3 (`Triage` live loop). | Shadow replay: known harmful reflexes from S1/S4 are blocked deterministically. |
| **S6: Offline ClickHouse `CounterfactualReplay` & `ParetoFrontier`** | `lung` (`spec/` + `impl/`) | Pure `CounterfactualReplay` + `ParetoFrontier` over exported ClickHouse traces proposing policy updates (routing, backoff, soft-caps, `claim_reserve_gb`) into `vbm-impact` shadow mode. | S2, `vbm-impact` shadow loop. | **0** missed must-asks on labelled historical replay; proposals enter shadow scoring only. |
| **S7: `ChaosSuite` sandbox gate** | `lung` (`scripts/` / `pool/`) | Isolated sandbox fault-injection suite (empty-reply storm, DB unreachable, burst load, poisoned principle) wired into `land-release --rc` / promotion gate. | S3, S5, S6. | **100%** pass on all 4 fault scenarios required before any class leaves shadow (`cut = 0 -> 1`). |

---

## 7. Candour & Unverified Claims

1. **Absent / unreachable sources in this sandbox:** `docs/studies/impact/source/` (referenced by `impact/{model,learning,libraries}.md`) and `docs/plan/70-components.md` are not present in this checkout; the public `vbm` family hub and the external Project Chrysalis article were not fetched or read.
2. **External repository & runtime state:** Prospecta's codebase, current Postgres/ClickHouse schemas (`state-db/schema.md` was not read in full), and live fleet runtime state were not inspected.
3. **Build & test execution:** No `lake build`, `scripts/tier1.sh`, `pool/conformance.sh`, or ClickHouse/Postgres queries were executed (documents-only study).
