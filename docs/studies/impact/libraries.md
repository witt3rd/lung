# Impact system for lung, part 3 of 3: the libraries, the Lean plan, and a real first loop

Status: study (documents only, 2026-11-22). No `spec/`, `impl/`, `pool/`, `scripts/`, profile, or charter is changed here.

**Scope.** Part 3 of 3 defines the factoring of the impact system into `vbm-*` family libraries versus lung-specific bindings, the port plan for the generic Lean model (`docs/studies/impact/source/lean/`), the Lean modules, theorems, ports, conformance suites, and typed database tables, the small spec-first implementation slices starting with a real shadow-rating loop, and the class-by-class rollout plan.

Parts 1 and 2 (`docs/studies/impact/model.md`, `docs/studies/impact/learning.md`) define the risk model, action catalogue, rule-computed floors, assessor contract, key hierarchy, typed outcome facts, learned-line update rules, 7-part decision card, shadow scoring, and evaluation plan.

---

## 1. The libraries: placement and cohesion

Applying the placement questions (`AGENTS.md`: core/`Std` first → `vbm-*` family hub → product-specific) and the cohesion rule (**few** directories in the public family hub repository, one cohesive area per directory):

### 1.1 Evaluation of the four candidates

| Candidate | Scope | Merge or separate? | Decision |
|---|---|---|---|
| **1. Risk model** (scales, consequence, floors, risk function & table as data, routes, effective cut, monotonicity/dominance theorems) | Pure judgment from typed consequences to `Risk`, `Decision`, `Route` | **Core of `vbm-impact`** | Merge 1 + 2 + 4 into **`vbm-impact`** |
| **2. Learned line** (event-sourced `(cut, cap, streak, start)`, update rule, fold, safety theorems, deterministic explanation) | Adaptive cut state machine over `Risk`, `Policy`, `Key`, `Event` | **Merge with 1**: `Learn` directly references `Policy`, `Action`, `verdict`, `floorTouched`, and `Risk` in `floor_survives_learning` and `learning_safety`. Splitting them forces a thin wrapper or duplicate types. | Merge into **`vbm-impact`** |
| **3. Decision request and card** (7-part `DecisionCard`, total validator, 4-stage lifecycle, `silence_default`, answer superseding, reminder state, card budget/batching) | Human-in-the-loop ask/card lifecycle and UI/channel contract | **Separate directory `vbm-card`**: has a distinct lifecycle (open → answered/superseded → executed/verified) and serves *any* human confirmation or ask flow, even without adaptive risk learning. Reconciles lung's `Asks.lean`, `StewardPlan.Ask`, and `decisions.v1`. | **`vbm-card`** |
| **4. Shadow and evaluation machinery** (shadow verdict scoring, missed must-ask counter, agreement rate, calibration, labelled replay) | Scoring `would_route` against human answers and independent outcomes | **Merge with 1 + 2**: shadow scoring and calibration operate directly on `Route`, `Risk`, `Learn.Event`, and `OutcomeFact`. A separate library would only re-export `vbm-impact` types. | Merge into **`vbm-impact`** |

**Result: two cohesive directories in the family hub (`vbm-impact` and `vbm-card`), not four.**

### 1.2 Library specifications

#### `vbm-impact`
- **Scope (one sentence):** Pure, product-free risk rating from typed consequences with non-compensatory floors, event-sourced adaptive cut learning bounded by an accountable human's cap, shadow scoring, and deterministic log explanation.
- **Dependencies on existing family libraries:**
  - `Init` / `Std` (ordinal ranks, `Nat` arithmetic, `List`).
  - `vbm-json` (`LeanJson.Value` canonical serialization and fail-closed decoders so `vbm-impact` compiles to both native and freestanding `wasm32`).
  - `vbm-decision` (typed decision-model bands / `Judgment` fail-closed contract for assessor inputs and window closure).
  - `vbm-journal` (append-only hash-chained event-log contract for `impact_preference_event` and auditability).
  - `vbm-forecast` (measured cycle-time / cadence intervals for observation-window and decay sizing without hardcoded day counts).
  - `vbm-scoreboard` (attention and autonomous-harm guard metrics projected onto the project scorecard).
  - `vbm-probability` / `vbm-areas` (optional calibration / area-boundary abstractions where used by shadow evaluation).
- **Second consumer proving generality:** `vbm-orchestrator` / `vbm-dispatcher` (gating autonomous recovery, retry, or host-roll actions in any automated operations harness) and any domain-specific product built on the family (such as a financial or operational workflow engine gating agent-proposed mutations).

#### `vbm-card`
- **Scope (one sentence):** Generic, channel-independent 7-part decision card, total validity check, 4-stage execution lifecycle, non-approval-by-silence semantics, answer superseding, and card-budget/batching rules.
- **Dependencies on existing family libraries:**
  - `Init` / `Std`.
  - `vbm-json` (canonical `DecisionCard` and `Answer` serialization for `decisions.v1` and `wasm32` gateway).
- **Second consumer proving generality:** `vbm-gateway` / shared UI `Confirmation` machine (`docs/studies/shared-ui/gateway.md`) and `vbm-decision` interactive clarification flows across any product that asks a human to confirm or choose among options.

### 1.3 What stays in lung (`LungSpec` and `impl/Lung/`)

1. **Action classes catalogue (`LungSpec.ImpactClasses`)**: the 17 concrete `ActionClass` values (`code.land`, `repo.protected`, `gate.change`, `charter.edit`, `queue.manage`, `flag.toggle`, `model.switch`, `host.roll`, `profile.edit`, `schema.migrate`, `secret.manage`, `spend.extend`, `spend.overCap`, `repo.publish`, `data.delete`, `comms.outward`, `decision.delegate`, `decision.escalate`) mapped to `vbm-impact` class ids.
2. **Deterministic floor extractors (`LungSpec.ImpactFloors`)**:
   - `floor-protected-path`: diff paths checked against `scripts/protected-paths.txt` / `.land/*` read from `origin/main`.
   - `floor-cap`: exact `LungSpec.Spend.Pico` comparison against `LUNG_FUSE_USD`, charter budget envelope, and `unpriced` (`unknown = true`).
   - `floor-unrecoverable`: verified way back (`git revert` for `main` landings, verified down-migration, vs. history rewrite / secret disclosure / public flip / destructive drop).
   - `floor-credential`, `floor-outside-project`, `floor-rule-meaning`, `floor-commitment`.
3. **Assessor wiring to the Judge port (`LungSpec.ImpactJudge`)**: builds the blind `Judge` request (omitting `cut`, `cap`, and accountable human), enforces independent model family, decodes typed `Likelihood` / `Severity` / `Uncertainty`, and fails closed to `unassessed` (rank 4).
4. **Key and hierarchy binding (`LungSpec.ImpactKey`)**: maps `(accountable_human, project, class, profile_level)` and computes `min(org_ceiling, portfolio_ceiling, project_policy_ceiling, human_cap, learned_cut, 3)` from typed charter/hierarchy tables.
5. **Independent outcome sources (`LungSpec.ImpactOutcomes`)**: translates `.land/land-direct` landings, `BlockDigest` blocks, `git revert`, CI/RC `red_main`, self-healing `incident_reopened`, telemetry `(commit_sha, image_digest)` regressions, and `owner_flag` into `vbm-impact` `OutcomeFact`s, enforcing `recorder_id ≠ acting_agent`.
6. **Accountable-human mapping & channel adapters (`impl/Lung/`)**: resolves charter/domain owner, renders `vbm-card` into `decisions.v1` and Telegram inline buttons, and schedules delayed-message reminders via `LungSpec.Addressing`.

---

## 2. Port of the source Lean model

The source (`docs/studies/impact/source/lean/ImpactGate/*.lean`, ~900 lines, zero `sorry`, ~60 theorems) is the owner's own work, free to publish in the family. Below is the exact disposition of every component.

### 2.1 Ported unchanged (into `VbmImpact.Risk` and `VbmImpact.Learn`)

- **Ordinal scales & ranks**: `Likelihood`, `Severity`, `Irreversibility`, `Cost`, `Time`, `Reach`, `Uncertainty`, `Risk`, `Risk.ofRank`, `Risk.rank_ofRank`, `Decision`, `Route`.
- **Core risk algebra**: `Consequence`, `levelOf` (reference 4×5 matrix), `likelihoodUp`, `severityUp`, `aggravation`, `baseLevel`, `floored`, `consequenceRank`, `maxRank`, `floorTouched`, `actionRank`, `actionRisk`, `verdict`, `route`, `effectiveCut`.
- **All risk theorems**: `Irreversibility.rank_le`, `Cost.rank_le`, `levelOf_mono`, `levelOf_le_three`, `baseLevel_le_three`, `consequenceRank_le_four`, `consequenceRank_eq_four`, `floored_mono`, `consequenceRank_mono`, `uncertainty_never_lowers`, `actionRank_mono`, `actionRank_le_four`, `actionRisk_rank`, `verdict_mono_risk`, `threshold_mono`, `unbounded_reserved`, `rank_four_reserved`, `reserved_class_dominates`, `unrecoverable_dominates`, `over_cap_dominates`, `unassessed_reserved`, `floor_touched_reserved`, `verdict_iff`, `decision_exclusive`, `route_agent_iff`, `floor_never_delegate`, `effective_cut_narrows`, and all 7 field-wise `*_mono` theorems.
- **Core learning state machine & theorems**: `Learn`, `Learn.Valid`, `Learn.step`, `Learn.run`, `Store`, `Store.step`, `Store.run`, `step_valid`, `run_valid`, `floor_survives_learning`, `harmful_lowers`, `harmful_reserves_frontier`, `raise_only_by_audit`, `clean_off_frontier`, `decay_never_raises`, `new_definition_lowers`, `potential_step`, `potential_run`, `cut_bound_mul`, `cut_bound`, `store_policy_unchanged`, `store_learn_run`, `learning_safety`.
- **Scenario witnesses**: `A1`–`A14` and `L1`–`L8` ported to `VbmImpact.Table` / `Tests`.

### 2.2 Adapted

1. **Table as data**: `levelOf` becomes the default reference `RiskTable`, while `Policy` accepts any `table : Nat → Nat → Nat` accompanied by a `Monotone2 table` proof (or checked finite 4×5 array) so calibration updates never invalidate monotonicity.
2. **Typed `ClassId` and profile levels**: `Class := Nat` remains the generic index in `vbm-impact`, while `Policy` carries hierarchical ceilings (`orgCeiling`, `portfolioCeiling`, `projectCeiling`) and `effectiveCutHierarchy` proves narrowing across all levels.
3. **Delegate exclusion in `Learn.step`**: `Event.clean` carries `responderKind : ResponderKind` (`.human | .delegate`). `Learn.step` ignores `.delegate` for `streak`, upgrading the source's prose rule into theorem `delegate_never_frontier`.
4. **Human-authored `explicitCut`**: modelled explicitly in `Learn.step` (with `Valid` preservation) so "decide this kind alone up to ..." and "always ask me" are part of the fold.
5. **No hardcoded tuning constants**: `N` (`minFrontierEvidence`), shadow thresholds, and reminder cadences are passed as owner-owned `PolicyData` (never baked-in defaults); observation window and decay triggers come from measured project cadence + `Judge` closure.

### 2.3 New

1. **Key & hierarchy (`VbmImpact.Key`)**: `(accountableHuman, project, classId, profileLevel)` and `effectiveCutHierarchy`.
2. **Typed outcome facts (`VbmImpact.Outcome`)**: `OutcomeKind` (`landed`, `blocked`, `reverted`, `redMain`, `incidentReopened`, `regression`, `ownerFlag`), `OutcomeFact` with `recorder ≠ actingAgent` predicate.
3. **Shadow & calibration (`VbmImpact.Shadow`)**: `ShadowRecord`, `ShadowScore`, `missedMustAsk`, `agreementPermille`, `graduationReady`, and `KillSwitch` state.
4. **Windowed risk (`VbmImpact.Window`)**: accumulates `costPico` and composes `Reach`/aggravation over an active window per `(identity, project, class)` to defeat action splitting.
5. **Deterministic explanation (`VbmImpact.Explain`)**: renders the plain-language explanation directly from the `impact_preference_event` fold and `Policy`.
6. **Decision card (`vbm-card`)**: `DecisionCard` (7 required parts), total `mkCard?` validator, `Stage` (`proposed | authorized | executed | verified`), `SilenceDefault` (`wait | declineAndPark`, never `accept`), `Answer` with `supersedes` and `rubberStamped` flag, and `CardBudget` / batching.

---

## 3. Lean modules, theorems, ports, and typed tables

### 3.1 Modules and theorems

#### In `vbm-impact`

| Module | One-line purpose | Key theorems & proof obligations | Non-vacuity witnesses |
|---|---|---|---|
| `VbmImpact.Risk` | Ordinal scales, floors, monotone risk table, routes, hierarchical `effectiveCut` | `consequenceRank_mono`, `actionRank_mono`, `uncertainty_never_lowers`, `floor_touched_reserved`, `floor_never_delegate`, `effective_cut_narrows`, `effectiveCutHierarchy_narrows` | `A1`–`A14` (`decide` / `simp`), `example` of `Policy` with custom monotone table |
| `VbmImpact.Learn` | Event-sourced `(cut, cap, streak, start)`, fold, `ResponderKind`, `explicitCut` | `run_valid`, `floor_survives_learning`, `harmful_lowers`, `raise_only_by_audit`, `clean_off_frontier`, `cut_bound`, `delegate_never_frontier`, `explicitCut_valid` | `L1`–`L8` + `delegate` clean event leaving `streak = 0` |
| `VbmImpact.Window` | Windowed cost (`Pico`) and reach accumulation against action splitting | `windowed_mono` (adding an action to the window never lowers combined risk), `split_eventually_reserves` | Concrete 3-item split sequence crossing `cut` |
| `VbmImpact.Shadow` | Shadow verdict scoring, missed must-ask tracking, graduation gate, kill switch | `kill_switch_reserves_all` (when active, `route = .human` for all actions), `missed_must_ask_blocks_graduation` | Shadow batch with 1 missed must-ask failing `graduationReady` |
| `VbmImpact.Explain` | Deterministic plain-words explanation from `impact_preference_event` fold | `explain_floored_mentions_rule`, `explain_total` (every valid fold yields a non-empty explanation) | Sample fold producing expected explanation string |

#### In `vbm-card`

| Module | One-line purpose | Key theorems & proof obligations | Non-vacuity witnesses |
|---|---|---|---|
| `VbmCard.Types` | 7-part `DecisionCard`, `Stage`, `SilenceDefault` (no `accept`), `Answer` | `mkCard_total_valid` (missing any of the 7 parts returns `none`), `silence_never_accept` | Valid 7-part card + rejected 6-part card (`none`) |
| `VbmCard.Lifecycle` | `proposed → authorized → executed → verified`, first-valid-wins, `supersedes`, reversal | `supersedes_preserves_prior` (append-only), `unrecoverable_stop_no_undo_promise`, `rubber_stamped_excluded_from_frontier` | Reversal at `authorized` vs `executed` (`undoable`) vs `unrecoverable` |
| `VbmCard.Budget` | Per-human card budget, batching of homogeneous non-floored cards, priority ranking | `overflow_never_auto_approves` (overflow batches, never routes to `agent`), `floored_never_batched_out` | Queue exceeding `cardBudget` keeping floored card surfaced |

#### In `LungSpec` (lung-specific bindings)

| Module | One-line purpose | Key theorems & proof obligations | Non-vacuity witnesses |
|---|---|---|---|
| `LungSpec.ImpactClasses` | Closed 17-class `ActionClass` enum and mapping to `VbmImpact.ClassId` | `constitutive_classes_floored` (`gate.change`, `charter.edit`, `secret.manage`, `data.delete`, `repo.publish` always floored) | Every constitutive class evaluates to `.human` at `cut = 3` |
| `LungSpec.ImpactFloors` | Rule extractors for `protected-paths.txt`, `Spend.Pico` (`Spend.Limits`), and `git revert` reversibility | `protected_path_floored`, `over_fuse_or_unpriced_floored`, `unverified_way_back_unrecoverable` | Concrete diff touching `scripts/tier1.sh` → `floor-protected-path` |
| `LungSpec.ImpactJudge` | Blind `Judge` request builder and fail-closed decoder to `Likelihood`/`Severity`/`Uncertainty` | `judge_request_omits_cut_and_human`, `failed_judge_is_unassessed` (routes to `.human`) | Timeout / `[]` consequences → `unassessed` → `.human` |
| `LungSpec.ImpactOutcomes` | Independent outcome adapter (`landed`, `blocked`, `reverted`, `red_main`, `incident_reopened`, `regression`, `owner_flag`) | `self_outcome_rejected` (`recorder_id = acting_agent` refused) | Acting agent attempting `clean` rejected |

### 3.2 Ports and conformance suites

1. **`ImpactStatePort`** (shared Postgres database, same SQL locally and in cloud):
   - *Contract*: append-only writes for `impact_assessment`, `impact_decision`, `impact_answer`, `impact_outcome`, `impact_preference_event`; transactional CAS/unique constraints; `recorder_id ≠ acting_agent` enforced.
   - *Conformance suite*: fold replay of `impact_preference_event` reproduces `Learn` state and `impact_decision` byte-for-byte; duplicate `idempotency_key` is a no-op; self-recorded `clean` outcome is rejected; `supersedes_answer_id` preserves prior answers.
2. **`ImpactInboxPort`** (`LungSpec.Addressing` + `LungSpec.Gateway`):
   - *Contract*: delivers `DecisionCard`s to `decisions.v1` and channel adapters (Web, Telegram); enqueues delayed reminder messages (`deliver_at`); ingests `impact_answer`, `setCap`, `explicitCut`, and `killSwitch` commands; emits raise/lower announcements with one-tap undo.
   - *Conformance suite*: 7-part card roundtrips through `vbm-json`; delayed reminder no-ops when decision is already answered; Telegram inline button emits identical command JSON to Web; channel adapters parse zero prose.
3. **`ImpactJudgePort`** (`LungSpec.Judge`):
   - *Contract*: invokes an independent model family with typed action/target facts (never `cut`, `cap`, or human name); returns typed `Likelihood`, `Severity`, `Uncertainty`, or `failed`.
   - *Conformance suite*: outage/timeout/malformed JSON/empty list all produce `unassessed` → `route = .human`; blind-prompt check confirms `cut` and human id are absent.
4. **`ImpactTelemetryPort`** (`TelemetrySink`):
   - *Contract*: emits typed `impact_*` events with `commit_sha`, `image_digest`, `key`, `reason_code`, and `would_route`; consumes `reverted`, `red_main`, `incident_reopened`, and `regression` joins.
   - *Conformance suite*: every decision and shadow rating emits a valid typed event; join by `(commit_sha, image_digest)` triggers `harmful` on autonomous decisions.

### 3.3 Typed database tables (exact state)

All exact state lives in Postgres (`docs/decisions/0080`):

- **`impact_policy`**: `(tenant, project, class_id, profile_level)` → `org_ceiling`, `portfolio_ceiling`, `project_ceiling`, `human_cap`, `delegate_may_answer`, `silence_default`, `min_frontier_evidence`, `shadow_mode`, `kill_switch`, `updated_at`, `updated_by`.
- **`impact_assessment`**: `assessment_id` (PK), `action_id`, `acting_agent`, `consequences` (JSONB typed array), `rule_facts` (JSONB: protected paths, target env, verified way back, `cost_pico`, `unpriced`), `assessor_id`, `assessor_model`, `assessor_version`, `created_at`.
- **`impact_decision`**: `decision_id` (PK), `action_id`, `assessment_id` (FK), `accountable_human`, `project`, `class_id`, `profile_level`, `contributing_limits` (JSONB), `effective_cut`, `risk_rank`, `verdict`, `route`, `would_route` (shadow), `reason_code`, `stage` (`proposed | authorized | executed | verified`), `created_at`.
- **`impact_answer`**: `answer_id` (PK), `decision_id` (FK), `responder_id`, `responder_kind` (`human | delegate`), `accountable_human`, `choice`, `note`, `supersedes_answer_id` (nullable FK), `presented_at`, `answered_at`, `rubber_stamped` (bool), `created_at`.
- **`impact_outcome`**: `outcome_id` (PK), `decision_id` (FK), `outcome_kind`, `commit_sha`, `image_digest`, `recorder_id` (`CHECK (recorder_id <> acting_agent)`), `window_ref`, `created_at`.
- **`impact_preference_event`**: `event_id` (PK), `accountable_human`, `project`, `class_id`, `profile_level`, `event_kind`, `before_state` (JSONB), `after_state` (JSONB), `reason`, `evidence_refs` (JSONB array), `created_at`.

---

## 4. Implementation slices (small, spec-first, real loop early)

| Slice | What lands | Spec / impl | Real thing that runs / what is deleted |
|---|---|---|---|
| **1. Pure core (`vbm-impact` + `vbm-card`)** | `VbmImpact.{Risk, Learn, Shadow, Explain}` and `VbmCard.{Types, Lifecycle, Budget}` with zero `sorry` and `A1`–`A14`, `L1`–`L8` witnesses | Spec only (`vbm-*` hub) | Compiles and passes `decide` witnesses in Tier 1. |
| **2. First real loop: Shadow Rating** | `LungSpec.{ImpactClasses, ImpactFloors, ImpactJudge, ImpactOutcomes}` + `ImpactStatePort` tables + `decisions.v1` card rendering. **Every self-healing proposed fix and every protected-path change** is rated by rule + independent `Judge`, routed 100% to `owner` as a `DecisionCard`, and scored against the owner's answer (`would_route` vs answer), with `impact_shadow_all` kill switch live. | Spec + minimal `impl/` wiring | **Real loop runs end-to-end on live self-healing & protected-path items.** |
| **3. Labelled replay seed** | Convert the owner's 6 repeated corrections + historical asks/reverts/`red_main` into typed replay fixtures; run 3x replay gate in CI/eval. | Eval harness + fixtures | Verifies **0 missed must-asks** before any class leaves shadow. |
| **4. Anti-splitting, rubber-stamp guard & reminders** | Add `VbmImpact.Window` (windowed `Pico` + reach), `presented_at`/`answered_at` rubber-stamp flag, and delayed-message reminders via `Addressing`. | Spec + `impl/` | Replaces any ad-hoc polling or timer idea for open cards. |
| **5. Learned line for `code.land` (one project)** | Enable `route` for `code.land` within one project after shadow graduation; wire `ImpactTelemetryPort` joins (`reverted`, `red_main`, `incident_reopened`, `regression`). | `impl/` + charter migration | **Deletes** static `"autonomy": {"alone": [...]}` from migrated `docs/charters/*.json`. |
| **6. Sampled audit, explanation & one-tap undo** | Enable `auditPass` card + `VbmImpact.Explain` + raise/lower inbox announcement with one-tap undo. | `impl/` + UI/Telegram | Owner can inspect *"why is the line here?"* and reverse any raise in one tap. |
| **7. Delegate routing & legacy cleanup** | Enable `delegate` route for non-floored operational classes (`queue.manage`, `host.roll` staging). | `impl/` + cleanup | **Deletes** `spec/LungSpec/Asks.lean`, `impl/Lung/AsksCheck.lean`, `Ledger.Backend`, `LUNG_LEDGER`, and ad-hoc autonomy tables. |

---

## 5. Rollout plan and risks

### 5.1 Class-by-class order (lowest risk first)

1. **Always `human` (constitutive floors, never autonomous):** `gate.change`, `repo.protected` (`.land/*`, `protected-paths.txt`, keys), `charter.edit`, `secret.manage`, `data.delete`, `spend.overCap`, `repo.publish`, `comms.outward` (new external commitments).
2. **Wave 1 (shadow → autonomous up to `cap = 2`):** `code.land` (ordinary Tier-1-passing changes within project), `queue.manage` (resubmit/split within capacity).
3. **Wave 2 (shadow → autonomous up to `cap = 2`):** `flag.toggle` (with verified exit), `schema.migrate` (additive in dev/staging only).
4. **Wave 3 (shadow → `delegate` or `cap = 1..2`):** `host.roll`, `profile.edit` (non-rule tuning), `model.switch` (always starts in shadow via `newDefinition`).

### 5.2 Gate at each step (what the owner decides)

Every class starts in **shadow mode** and graduates only when:
1. Labelled replay (including the owner's 6 corrections) has **0 missed must-asks** across 3 runs.
2. Live shadow scoring meets the owner-configured sample floor and agreement target with **0 missed must-asks**.
3. The **owner** explicitly sets: the class's `cap`, `min_frontier_evidence`, `silence_default` (`wait` or `declineAndPark`), `delegateMayAnswer`, and `card_budget`, and flips `shadow_mode = false` for that `(project, class)`.
4. The **kill switch** (`impact_shadow_all`) is verified by drill before graduation.

### 5.3 Risks and mitigations

| Risk | How it arises | Mitigation in the design |
|---|---|---|
| **Rubber-stamping** | Tired owner taps *accept as proposed* on every card, inflating `streak` and raising `cut`. | `presented_at`/`answered_at` timing & batch-accept guard sets `rubber_stamped = true` (excluded from `clean(cut)`); `auditPass` re-reads a sample with independent `Judge` pre-screening; `delegate_never_frontier` excludes delegate answers. |
| **Over-reserving** | Too many low-value cards cause the owner to stop reading. | Per-human `cardBudget` with batching of homogeneous non-floored cards and priority ranking (critical-path & floored first); clean frontier acceptances raise `cut` up to `cap`; never solved by auto-approving. |
| **Non-independent assessor** | Acting agent and assessor share a model family, context, or prompt-injection surface. | Assessor must be a different model family with blind input (no `cut`, no human name); rule-computed floors override any model score; `newDefinition` lowers `cut` by 1 and forces shadow on model swap; autonomous harm rate exceeding budget triggers `harmful` + shadow re-entry. |
