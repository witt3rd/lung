# Operations and Safety Reference

Status: consumer reference (documents only, 2026-11-25). No `spec/`, `impl/`, `pool/`, or `scripts/` files are modified by this document.

Depends on `docs/framework/02-contract.md`, `docs/framework/03-architecture.md`, `docs/framework/04-roadmap.md` (§3.2), `docs/decisions/0054-telemetry.md`, `docs/decisions/0056-tenant-isolation.md`, `docs/decisions/0070-cloud-parity.md`, `docs/decisions/0080-state-lives-in-the-database.md`, `docs/decisions/0081-consequence-gated-autonomy.md`, `spec/LungSpec/ImpactClasses.lean`, `spec/LungSpec/ImpactFloors.lean`, `spec/LungSpec/ImpactKey.lean`, `spec/LungSpec/ImpactJudge.lean`, `spec/LungSpec/ImpactLearn.lean`, `spec/LungSpec/ImpactOutcomes.lean`, `spec/LungSpec/ImpactShadow.lean`, `spec/LungSpec/ImpactWindow.lean`, `spec/LungSpec/ImpactCard.lean`, `spec/LungSpec/BrokerMint.lean`, `spec/LungSpec/FlightRecord.lean`, `spec/LungSpec/TelemetryEvent.lean`, `impl/Lung/ScopePreflight.lean`, `cloud/broker/src/index.ts`, and `pool/migrations/0014_impact_tables.json`.

**Strict 6-state status vocabulary** (used throughout):
- **SPECIFIED**: Lean specification and proofs exist in `spec/LungSpec/` or `vendor/vbm-*/` (zero `sorry`).
- **BUILT**: Implemented in `impl/Lung/`, `cloud/`, `pool/`, or `scripts/`, tested in isolation or unwired.
- **WIRED**: Connected into product binaries (`lakefile.lean`) or pool/lander scripts.
- **RUNNING**: Observed live in the local fleet (cited from repository records, not probed from this sandbox).
- **PLANNED**: Exists only as a decision (`docs/decisions/`) or study (`docs/studies/`).
- **MISSING**: Neither specified nor implemented, or blocked on unverified inputs.

---

## 1. Overview & Implementation Status

This reference documents the operational safety controls, human-in-the-loop escalation contract, credential isolation, and run-debugging model for applications built on `lung`.

| Surface | Status | Source |
|---|---|---|
| **7 constitutive floors & impact risk model (`ImpactClasses`, `ImpactFloors`, `ImpactKey`, `ImpactJudge`, `ImpactLearn`, `ImpactOutcomes`, `ImpactWindow`)** | **SPECIFIED** (unwired from `impl/`; 0 `sorry`) | `spec/LungSpec/Impact*.lean` |
| **7-part `DecisionCard`, `SilenceDefault`, rubber-stamp guard, card budget (`ImpactCard`)** | **SPECIFIED** (unwired; 0 `sorry`) | `spec/LungSpec/ImpactCard.lean` |
| **Shadow routing, missed must-asks, `impact_shadow_all` kill switch (`ImpactShadow`)** | **SPECIFIED** (unwired; 0 `sorry`) | `spec/LungSpec/ImpactShadow.lean` |
| **Impact Postgres tables (`0014_impact_tables`)** | **BUILT** (migration JSON) / **PLANNED** (`vbm-impact` & `vbm-card` extraction, live wiring) | `pool/migrations/0014_impact_tables.json` |
| **Per-run credential broker (`BrokerMint`, `ScopePreflight`, `@lung/credential-broker`)** | **SPECIFIED** (`BrokerMint`) / **BUILT** (`ScopePreflight`, `cloud/broker/src/index.ts`) / **PLANNED** (live cloud deploy) | `spec/LungSpec/BrokerMint.lean`, `impl/Lung/ScopePreflight.lean`, `cloud/broker/src/index.ts` |
| **Telemetry events & `FlightRecord` reconstruction (`TelemetryEvent`, `FlightRecord`)** | **SPECIFIED** (0 `sorry`) / **BUILT** (`lung-telemetry` shipper, off by default) / **PLANNED** (`flight.v1` gateway & console) | `spec/LungSpec/FlightRecord.lean`, `spec/LungSpec/TelemetryEvent.lean` |

---

## 2. Consequence-Gated Autonomy & the 7 Constitutive Floors (`vbm-impact`)

Every action proposed by any agent (`worker`, `project_steward`, `portfolio_steward`, `org_steward`, `being`) is classified into the closed 18-constructor `ActionClass` enumeration (`LungSpec.ImpactClasses.ActionClass`) and evaluated before execution. Typing `ActionClass` as a closed sum prevents misspelled or ad-hoc class names from bypassing floors.

### 2.1 The 7 Constitutive Floors (Non-Compensatory, Non-Learnable)

A floor is a deterministic rule over typed facts computed in Lean (`LungSpec.ImpactFloors.extractFloors`)—**never** guessed by a model. Any triggered floor sets `floored = true`, forces risk rank `4` (`unbounded`), and routes strictly to `.human` (`floored_never_agent_or_delegate`, `floor_survives_learning`).

| # | Floor Reason (`reason_code`) | Deterministic Trigger (`ImpactFloors`) | Plain-Words Meaning (`why_yours`) |
|---|---|---|---|
| 1 | **`floor-protected-path`** | Any proposed diff path (normalized via `Feasibility.normalize`) matches `LAND_PROTECTED` / `scripts/protected-paths.txt` read from `origin/main` (`.land/*`, gate/lander scripts, `*.signers`, `*.pub`). | Touches protected gate or lander paths, which are always yours. |
| 2 | **`floor-credential`** | Action creates, rotates, stores, prints, or changes scope of any secret, token, key, or credential store entry (`disclosesCredential` or `secretManage`). | Creates, rotates, or modifies credentials, which are always yours. |
| 3 | **`floor-unrecoverable`** | `WayBack` is `.noneRecorded`, non-fast-forward `gitRevert`, unverified `downMigration`, or any destructive flag (`historyRewrite`, `publicRepoFlip`, `nonAdditiveDrop`, `deletesCitedRecord`). Fails closed to `.unrecoverable`. | Cannot be undone, so it is always yours. |
| 4 | **`floor-outside-project`** | `outsideProject = true` (publishing a repo, outward external comms beyond a scoped thread, or mutating shared/external infra outside project scope). | Acts outside the project boundary, which is always yours. |
| 5 | **`floor-cap`** | Spend reaches `Spend.Limits.fuse` (`LUNG_FUSE_USD`) or `charterEnvelopePico`, or is `unpriced` (`Account.unknown = true` or `proposedCostPico = none` → `CostBand.overCap`). | Past the hard money cap or unpriced, which is always yours. |
| 6 | **`floor-rule-meaning`** | `touchesGovernance = true` (changes a charter, goal, cap, reserved class list, `ActionClass`, or gate definition). | Changes a charter, cap, or gate definition, which is always yours. |
| 7 | **`floor-commitment`** | `commitsPeopleOrMoney = true` or `externalCommitment = true` (new financial/external obligation or answering for a floored item). | Commits people or money, which is always yours. |

Five `ActionClass` values are **unconditionally constitutive** (`isConstitutive = true`): `gateChange`, `charterEdit`, `secretManage`, `dataDelete`, and `repoPublish` (`constitutive_classes_floored`).

### 2.2 Hierarchical Cut, Blind Assessor, Anti-Splitting & Learning

- **Key & narrowing (`ImpactKey`):** Learned lines are keyed by `(accountable_human, project, action_class, profile_level)`. Effective cut narrows strictly down the hierarchy:
  ```text
  effectiveCut = min(org_ceiling, portfolio_ceiling, project_ceiling, human_cap, learned_cut, 3)
  ```
  Accountable-human resolution (`resolveAccountableHuman`) reads typed domain/project ownership and fails closed (`none` → waits) if unconfigured; an acting agent never selects its own accountable human.
- **Blind `Judge` assessor (`ImpactJudge`):** When no rule-level floor fires, an independent model family (`assessorFamily ≠ actingFamily`) rates ordinal `Likelihood`, `Severity`, and `Uncertainty` without seeing `cut`, `cap`, or `accountable_human`. Unreachable, undecodable, or empty replies fail closed to `.unassessed` (rank `4` → `.human`).
- **Windowed anti-splitting (`ImpactWindow`):** Cumulative `totalCostPico` and `worstReach` (`self | team | outsiders`) are tracked per `(identity, project, actionClass)` window. Any `unpriced` entry or cumulative spend `≥ fuse` forces rank `4` → `.human`, defeating action splitting (`split_eventually_reserves`).
- **Independent outcomes & asymmetric learning (`ImpactOutcomes`, `ImpactLearn`):** Outcome recording enforces `recorder_id ≠ acting_agent` (both in Lean and Postgres `CHECK`). One `harmful` outcome on an autonomous decision lowers `cut` by 1 and resets `streak = 0`. Raising `cut` (up to `human_cap ≤ 3`) requires `minFrontierEvidence` (`N > 0`, owner-configured) clean frontier answers by the accountable human (never `delegate`, never `rubberStamped`) plus an owner-confirmed `auditPass`.

---

## 3. The 7-Part `DecisionCard` (`vbm-card` / `ImpactCard`)

Every action routed to `.human` (floored, `unassessed`, or `risk_rank ≥ effective_cut`) surfaces as a typed `DecisionCard` (`LungSpec.ImpactCard`) persisted in `lung.asks` / `lung.impact_decision` and rendered identically by web (`decisions.v1`) and Telegram (`Gateway`) without numeric risk scores.

### 3.1 Required 7 Parts (Total Validation)

`ImpactCard.mkCard?` fails closed (`none`) if any part is missing or malformed:

1. **The question:** One sentence stating what is being decided and what happens if accepted.
2. **Why it is yours:** One sentence naming the exact `reason_code` (one of the 7 floors, `unassessed`, or `at-or-above-cut` in plain words).
3. **What could go wrong:** Worst consequence in plain words (likelihood, severity, reversibility and how the way back was verified, formatted `Pico` cost against allowance, elapsed time, and `Reach`).
4. **The options:** Typed list containing **exactly one** `recommended` option, at least one `smallest` option, and at least one `declineAndPark` option.
5. **If you do not answer (`SilenceDefault`):** Closed 2-variant enum (`wait` | `decline_and_park`) plus reminder schedule. **`accept` is unrepresentable** (`silence_never_accept`).
6. **Your controls:** Decision actions (*Accept as proposed*, *Choose another option*, *Say no*) plus line controls (`explicitCut`, `setCap(0)`) shown only when not floored.
7. **Evidence:** Linked IDs of assessed facts, prior answers in this key, and current line state.

### 3.2 Lifecycle, Superseding, Rubber-Stamp Guard & Card Budget

- **4-stage lifecycle (`Stage`):** `proposed` → `authorized` → `executed` → `verified`.
- **Append-only answers & reversal:** Answering emits a typed `impact_answer` inbox event; a later human answer appends a new row with `supersedes_answer_id` (`supersedes_preserves_prior`). Reversing at `authorized` cancels execution; at `executed`/`verified`, `undoable`/`costly` enqueues the verified way back, while `unrecoverable` records non-reversibility without promising undo (`unrecoverable_stop_no_undo_promise`).
- **Rubber-stamp & delegate guards:** Answers flagged `rubber_stamped = true` (suspiciously fast acceptance relative to the owner's own baseline or batch-accept without inspection) or answered by a `delegate` still resolve the immediate card, **but are excluded from frontier evidence** (`rubber_stamped_excluded_from_frontier`, `delegate_excluded_from_frontier`).
- **Card budget (`applyCardBudget`):** When open cards exceed the owner-configured `card_budget`, floored cards always remain `surfaced` (`floored_never_batched_out`) and overflow non-floored cards are `batched` for review—never auto-approved (`overflow_never_auto_approves`). Reminders use delayed inbox messages (`deliver_at`), never polling daemons.

---

## 4. Shadow-First Rollout & Kill Switches (`impact_shadow_all`)

Every action class and every new or swapped assessor model begins in **shadow mode** (`impact_policy.shadow_mode = true`).

### 4.1 Shadow Mode & Graduation Gate

- **In shadow:** Rule extractors and the blind `Judge` run normally and record `would_route` in `impact_decision`, while `actualRoute` never routes to `.agent` (`shadow_never_routes_agent`).
- **Missed must-ask:** Any record where `would_route = .agent`, yet the accountable human answered `override`/`reject` or the independent outcome was harmful (`reverted`, `red_main`, `incident_reopened`, `regression`, `owner_flag`).
- **Graduation (`ImpactShadow.graduationReady`):** Requires owner-configured `minRated > 0`, `total ≥ minRated`, `agreementPermille ≥ minAgreementPermille`, and **strictly `missedMustAsks = 0`** (`missed_must_ask_blocks_graduation`).

### 4.2 The `impact_shadow_all` Kill Switch

1. **Activation:** Setting `KillSwitch.globalActive = true` (`impact_shadow_all = true`, or per-`ActionClass` `kill_switch = true` in `lung.impact_policy`) immediately forces `actualRoute = .human` for every proposed action (`kill_switch_reserves_all`).
2. **In-flight behaviour:** Already-authorized actions complete or honour their cancellation rules; all new proposals route to `.human` while continuing to log shadow assessments (`would_route`) for diagnosis.
3. **Audit trail:** Triggering the kill switch emits an immediate notification to the accountable human and appends an `impact_preference_event`.
4. **Companion operational stops:**
   - **Landing hold:** `.land/land-direct --hold "<reason>" --owner <name> --for <duration>` halts all landings to `main` (lifted with `--release`).
   - **Memory off:** Setting `LUNG_MEMORY=0` (or removing `memory` from the host profile) disables memory injection on the next claimed item while leaving existing notes intact.

---

## 5. Credential Broker Security Model (`BrokerMint` & `@lung/credential-broker`)

Lung enforces strict **builder/runtime separation (`0056`)**: builder hosts never hold runtime or customer credentials, runtime agents never edit code, and worker environments never receive ambient secret-manager CLIs (`doppler`) or raw secret values.

### 5.1 Credential References vs. Secret Values

- **Only safe `Ref` names (`[A-Za-z0-9._-]+`)** appear in `service.json` (`ServiceDecl`), `host_profiles`, `impact_policy`, and logs. `ServiceDecl.decode` refuses inline secret prefixes (`sk-`, `cfk_`, `ghp_`, `glpat-`, `-----BEGIN `) before any I/O.
- **Three `CredentialSource` modes (`ProviderProfile`):** `scope` (local scoped key), `login` (OAuth file, e.g. `Lung.Copilot`), and `broker` (ephemeral per-run minting via HTTP).
- **Worker jail (`LungSpec.Jail` / `bwrap`):** Clears environment variables, mounts `.land/*` and `.lung/*` read-only (`lung-protected`), and isolates the guest from host credential files.

### 5.2 Per-Run Minting, Bounded Scope & Total Revocation

`cloud/broker/src/index.ts` (`@lung/credential-broker`, backed by Cloudflare Secrets Store and authenticated via constant-time `BROKER_BEARER_TOKEN`) implements two short-lived minting ports:

1. **Per-run OpenRouter key (`POST /v1/openrouter/mint`, `POST /v1/openrouter/revoke`):**
   - `LungSpec.BrokerMint.mintRequestOf` verifies `.broker` source, `binding.project = project`, `binding.ref = ref.val`, matching `allowance.id`/`unit`, and a strictly positive `AllowanceLedger` reservation (`itemReserved > 0`).
   - The minted key is named `project:runId` (`minted_named_by_run`), capped at `limit = itemReserved` (`broker_limit_eq_reservation`), and written to a `0600` credential file (`ScopePreflight.writeKeyFile`), never placed in process `Env` or logs.
   - `BrokerMint.endRevokes` is **total** (`revoke_total`): every `RunEndEvent` (`completed`, `workerFailed`, `workerGone`, `workerStopped`, `leaseLapsed`, `deadline`, `brokerUnreachable`) produces a `RevokeRequest` to `POST /v1/openrouter/revoke`.
2. **Short-lived single-repo GitHub App token (`POST /v1/github/mint`):**
   - Enforces `ttl_seconds ≤ 600` (10-minute hard ceiling), single-repository scope (no owner slash or `..`), and permissions restricted to `contents: read|write` and `metadata: read`.
3. **Fail closed (`blockedNoAccess`):** If the broker is unreachable, misconfigured, or refuses, `ScopePreflight.mintKey` returns `BrokerOutcome.blockedNoAccess` (`"noAccess"`). The harness **never** falls back to a shared or ambient key.
4. **Least-privilege storage credentials:** Telemetry shippers hold `INSERT`-only credentials; `lung-telemetry migrate` refuses to run with the shipper's credential variable (`TelemetryMigrate`).

---

## 6. Debugging Runs with `flight.v1` & `FlightRecord`

When a run blocks, stalls, or disappears, operators reconstruct its execution from immutable storage (`TelemetryStore` + `EvidenceStore`) without SSHing into worker hosts.

### 6.1 Reconstruction & Phase Model (`LungSpec.FlightRecord`)

`FlightRecord.reconstruct` takes all `TelemetryEvent.Event` rows for a `run_id` (delivered at-least-once in any order) and produces a deterministic, permutation-invariant timeline (`reconstruct_perm`):

1. **Validation & dedupe:** Refuses `noEvents`, `mixedRuns` (events from multiple runs), or `conflict seq` (two distinct events sharing `(run, seq)`—an emitter bug or store corruption). Sorts by `seq` and deduplicates identical redeliveries.
2. **7 ordered phases (`Phase.all`):**
   `enqueue` (`enqueued`) → `claim` (`claimed`) → `prepare` (`prepared`) → `rounds` (`roundStarted`, `roundEnded`, `toolCall`, `modelCall`) → `gate` (`gateStep`) → `landing` (`landed`) → `end` (`landed`, `blocked`, `infraFailure`, `reaped`).
3. **Whole-run events:** `leaseBeat`, `leaseLapsed`, `resourceSample`, `log`, `loss`, and `memoryCall` attach across the run rather than to one phase.
4. **Evidence pointers (never inlined):** Prompts, hash-chained `VbmJournal` bodies, and full stdout/stderr live in `EvidenceStore` (object store / `$LUNG_HOME/runs/<id>/`) and appear in `flight.v1` only as scoped pointers/URLs (`0054` principle 7).

### 6.2 Reading `gaps` & Diagnosing Failures

`FlightRecord.gaps` reports every missing or unexplained condition in deterministic order (`Complete r` holds iff `gaps r = []`):

| Gap Constructor | Condition | What to Check |
|---|---|---|
| **`missingSeq n`** | Sequence number `n` (`1 ≤ n < max_seq`) has no event. | Check `loss` events in the same run and `TelemetrySpool` backlog on the worker host. |
| **`startedNeverEnded phase`** | `phase` has events, no later phase has events, and `phase ≠ end`. | Run is still in flight, or the worker died silently inside `phase`. |
| **`failureWithoutReason`** | An `infraFailure` event carries `reason = .unknown`. | Inspect scoped stderr/container exit status; add a typed `InfraReason` if recurring. |
| **`leaseLapsedWithoutReap`** | `leaseLapsed` has no subsequent `reaped`, or a dead worker (`infraFailure` with no `landed`/`blocked`) lacks both `leaseLapsed` and `reaped`. | Reaper / lease-expiry path stalled or orphaned worktree/lock (`V8` rule `dead_complete`). |
| **`endedWithoutOutcome`** | A `reaped` event exists with none of `landed`, `blocked`, or `infraFailure`. | Run terminated without recording how it stopped. |
| **`claimedWithoutHeartbeat`** | `claimed` exists with no `leaseBeat` in the run. | Worker died before its first `30 s` lease heartbeat or heartbeat emission failed. |

**Operator triage sequence:**
1. Check `Refusal` first (`conflict seq` indicates duplicate-seq corruption; `mixedRuns` indicates a query filter bug).
2. Inspect `gaps` in order; `dead_complete` guarantees a dead worker's record is `Complete` only when its `InfraReason` is named and its `leaseLapsed` was closed by `reaped`.
3. Inspect the `end` event (`blocked (blockKind)` or `infraFailure (reason)`), `modelCall` (`costPico`, `promptTokens`, `cachedTokens`, `millis`), and `gateStep` (`exitCode`, `millis`), then follow the scoped `EvidenceStore` pointer for verbatim journal/log inspection.
