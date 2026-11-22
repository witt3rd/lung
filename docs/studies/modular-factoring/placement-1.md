# Modular factoring, study 2 of 3 (part 1): placement of clusters K01, K02 and K03

Scope: **K01, K02 and K03 only** (149 of lung's 402 own modules; 35,715 of 93,416 lines) from `docs/studies/modular-factoring/inventory.json`. Clusters K04–K12, `HUB`, the 19 singletons, and the full-repo synthesis are left to parts 2 and 3.

**Constraint on external sources (recorded up front):** `gh api repos/witt3rd/vbm/contents/...` could not run (`gh` is not authenticated in this sandbox), `raw.githubusercontent.com` is unreachable, and `docs/plan/70-components.md` is not in this checkout. All judgments against the `vbm-*` family therefore rely on the nine vendored library trees in `vendor/` (`vbm-context`, `vbm-dispatcher`, `vbm-journal`, `vbm-json`, `vbm-llm`, `vbm-memory`, `vbm-orchestrator`, `vbm-simd`, `vbm-work`), `.land/tool/lean/LandLedger.lean`, and the accepted/proposed decisions in `docs/decisions/` (notably 0047, 0058, 0059, 0062, 0063, 0067). Any library that exists in `witt3rd/vbm` (`lib/*`) without being vendored here (`vbm-scoreboard`, `vbm-strategy`, `vbm-decision`, `vbm-forecast`, `vbm-prob`, `vbm-areas`, `vbm-sort-core`, `vbm-sink-laws`, ...) is flagged in "What could not be decided" for the owner.

**Owner's rule applied (2026-11-22):**
1. "A new library" means a new directory `lib/<name>/` in the public `witt3rd/vbm` hub (validated as its own area), never a new repository.
2. A generic feature added to an existing library is upstreamed to `lib/<name>/` in `witt3rd/vbm`.
3. Products (`lung`) stay separate private repositories.
4. Keep the family cohesive and few: extending an existing library beats creating a new one (decision 0063).
5. Do not test what has been proven: a test exists only for what Lean cannot see (a process or I/O boundary), never for a pure Lean decision a theorem states.

---

## 1. Placement table (K01, K02, K03)

Verdicts use the four required categories:
- **exists-and-duplicated**: already provided by Lean core/`Std` or an existing `vbm-*` library (defect by the rule of two / decision 0062; delete or replace).
- **upstream**: general and belongs in an existing `vbm-*` library directory `lib/<name>/` in `witt3rd/vbm` (extend its area).
- **new library `lib/<name>`**: general, coherent, no existing library owns it; include second consumer (or mark `incubating` if stability or second consumer is unconfirmed).
- **private**: specific to `lung` (its host profiles, pool SQL/systemd/git wiring, binaries, or process-boundary conformance suites).
- *(For pure-Lean `*Check` modules that re-test proved theorems without crossing an I/O boundary, the verdict is **private (delete — redundant test)** per owner's point 3.)*

### K01 — Pool, dispatch, serve, fleet view, and stewardship specs (59 modules: 37 spec, 22 impl [10 check-only, 12 non-check]; 6 unwired; 18,042 lines)

| Slice | Modules (count) | Verdict | Evidence & Reasoning |
|---|---|---|---|
| **K01.a — Dispatcher & queue I/O boundaries and executables** | `Lung.Dispatch`, `Lung.DispatchExe`, `Lung.DispatchHost`, `Lung.DispatchMain`, `Lung.DispatchRun`, `Lung.DispatchRunCli`, `Lung.DispatchTick`, `Lung.PoolQueue`, `Lung.PoolRows`, `Lung.QueueExe`, `Lung.ServeExe`, `Lung.ServeMain` (12) | **private** | Process/I/O boundaries (`psql` over `Lung.Http`, `systemd` scopes, `IO.Process`, `Std.Time` clock, CLI entrypoints) binding `VbmDispatcher` to `lung`'s host profile and `pool` database. |
| **K01.b — Dispatcher & serve boundary conformance suites** | `Lung.DispatchCheck`, `Lung.DispatchHostCheck`, `Lung.DispatchRunCheck`, `Lung.DispatchRunCliCheck`, `Lung.DispatchTickCheck`, `Lung.PoolChooseCheck`, `Lung.PoolQueueCheck`, `Lung.ReattachCheck`, `Lung.ServePlanCheck` (9) | **private** | Process/FS boundary tests (`IO.Process` / `IO.FS`) exercising `psql`, `systemctl`, and CLI/run-dir boundaries that Lean proofs cannot see. |
| **K01.c — Pure JSON row decode check** | `Lung.PoolRowsCheck` (1) | **private (delete — redundant test)** | Pure Lean (`no IO.Process`, `no IO.FS`); tests `LungSpec.PoolRowsRead` decoding in memory, which is already proved in `PoolRowsRead`. |
| **K01.d — Pool/dispatch/serve JSON decoders & CLI plans** | `LungSpec.BlocksProgram`, `LungSpec.DispatchHostRead`, `LungSpec.DispatchRunCliRead`, `LungSpec.DispatchRunRead`, `LungSpec.DispatchRunWorld`, `LungSpec.DispatchTickPlan`, `LungSpec.DispatchTickRead`, `LungSpec.PoolEvent`, `LungSpec.PoolRowsRead`, `LungSpec.QueueCli`, `LungSpec.QueueConn`, `LungSpec.Reattach`, `LungSpec.Requeue`, `LungSpec.RunSpecRead`, `LungSpec.ScopeSweep`, `LungSpec.ServePlan`, `LungSpec.ServeRead`, `LungSpec.ServeReattach`, `LungSpec.ServeRun`, `LungSpec.ServeTick`, `LungSpec.ServeWatch` (21) | **private** *(candidate `upstream` to `lib/vbm-dispatcher` for `PoolEvent` / `Requeue`)* | Encode `lung`'s host-profile JSON schema (`QueueConn`, `ServePlan`), `psql` row shapes (`PoolRowsRead`), `systemd` `systemctl --user show` grammar (`ScopeSweep`, `ServeReattach`, `ServeWatch`), and `lung-queue`/`lung-serve`/`lung-dispatch` CLI plans (`BlocksProgram`, `QueueCli`). `PoolEvent` and `Requeue` (one-time retry on infra block over `VbmWork` kinds) could upstream to `lib/vbm-dispatcher` if another product shares the pool-row/retry protocol; kept `private` until a second consumer exists. |
| **K01.e — Fleet view & console read-model** | `LungSpec.FleetView`, `LungSpec.FleetProject`, `LungSpec.FleetViewRun`, `LungSpec.FleetPublish` (4) | **private** | `FleetProject` and `FleetView` map `lung`'s `PoolRowsRead` + `Charter` + `Requeue` into the console's `FleetView` JSON contract; `FleetViewRun` and `FleetPublish` are `lung-queue` subcommand programs. Specific to `lung`'s pool/console schema. |
| **K01.f — Steward backlog & pace** | `LungSpec.Backlog` *(unwired)*, `LungSpec.Pace` (2) | **upstream** → `lib/vbm-dispatcher` | `Backlog` (DAG readiness, cycle detection, greedy conflict-free selection over `files`/`keys`, priority+id tie-breaking) and `Pace` (feed-to-capacity + 2-strike circuit breaker) operate purely on abstract item ids, file keys, and `freeSlots` — zero `lung` vocabulary. Direct companions to `VbmDispatcher.Pool` (`keysFree`, `depsMet`, `prec`). Extending `lib/vbm-dispatcher` avoids a new library (decision 0063). |
| **K01.g — Project charter** | `LungSpec.Charter` *(unwired)* (1) | **new library `lib/vbm-strategy`** *(or `lib/vbm-scoreboard`)* | Pure data spec of project goals, rolling spend budgets (`Budget`), append-only versioned charter history, and escalation rules (`needsOwner`). Names no host, repo, or `lung` type. Second consumer: any product managed by a steward/console (decision 0055/0059). Cohesive with `Strategy` and `Flow`. |
| **K01.h — Scoreboard ratchet & health** | `LungSpec.Scoreboard` *(unwired)*, `LungSpec.Health` *(unwired)* (2) | **upstream** → `lib/vbm-scoreboard` *(verify in hub)* | `Scoreboard` is the incubated core for `vbm-scoreboard` (decision 0058: `Metric`, `check`, `bank`, `reset`, `history`, `progress`). `Health` explicitly duplicates `Scoreboard`'s `Direction`, `Reading`, `Floor`, `Verdict`, `Entry` ("local copies... when `Scoreboard` lands, delete the copy"): **exists-and-duplicated** once `Scoreboard` is imported, and its `status`/`progressOf`/`order` belong in `lib/vbm-scoreboard`. |
| **K01.i — Stewardship theory: Strategy & Flow** | `LungSpec.Strategy` *(unwired)*, `LungSpec.Flow` *(unwired)* (2) | **new library `lib/vbm-strategy`** *(per decision 0059)* | `Strategy` (goal trees, outcome/leading/guard measures, assumptions/open questions with owners, coverage proofs) and `Flow` (Little's law `little_identity`, queue saturation, order-statistic `quantile`, interval `forecast`) are designated in decision 0059 to extract to `vbm-strategy` (depending on `vbm-scoreboard`). Zero `lung` vocabulary; second consumer: other owner products (decision 0059). |
| **K01.j — Steward plan & block digest** | `LungSpec.StewardPlan` *(unwired)*, `LungSpec.BlockDigest` (2) | **private** *(incubating)* | `StewardPlan` composes `Backlog`, `Pace`, `Charter`, `Health`, and `BlockDigest` into `lung`'s steward action list. `BlockDigest` decodes `lung-queue outcomes` JSON rows (`atMicros`, `(at, msgId)` cursor). Specific to `lung`'s outcome/steward protocol until a second product adopts the same steward loop. |
| **K01.k — Fleet metrics & health report** | `LungSpec.Metrics` *(unwired)*, `LungSpec.HealthReport`, `LungSpec.HealthRun` (3) | **exists-and-duplicated (partial)** + **private** | **Core defect (decision 0062):** `LungSpec.Metrics` defines a local `structure Ratio` (lines 35–38) instead of using Lean core `Rat` (`Init.Data.Rat`). `Metrics` (block rate, latency, cache hit over `PoolRowsRead.OutRow`/`Snap`) and `HealthReport`/`HealthRun` (aggregate fleet report over `FleetProject.Row` and `lung-queue health`) are specific to `lung`'s pool rows. Delete `Ratio` in `Metrics` in favor of `Rat`; keep the pool-row aggregations `private`. |

### K02 — Agent interpreter, spend, and the conformance suites (52 modules: 5 spec, 47 impl [43 check-only, 4 non-check]; 0 unwired; 6,759 lines)

| Slice | Modules (count) | Verdict | Evidence & Reasoning |
|---|---|---|---|
| **K02.a — Agent interpreter & out-of-line store** | `Lung.Interp`, `Lung.ModelCall`, `Lung.Store`, `Lung.Footprint` (4) | **private** | `Interp` drives `LungSpec.System.hostStep` with I/O; `ModelCall` calls `Lung.Llm.chatReply`; `Store` binds `VbmContext.Excerpt` to `Lung.Jnl` + filesystem mirror; `Footprint` is `lung`'s `lung-footprint` measurement binary. All are `lung`-specific I/O boundaries/binaries. |
| **K02.b — Interpreter loop & task-verify specs** | `LungSpec.InterpRun`, `LungSpec.InterpStep`, `LungSpec.TaskVerify` (3) | **private** | `InterpRun`/`InterpStep` specify `Lung.Interp.drive` decisions over `LungSpec.System`/`Outcome`/`Spend`. `TaskVerify` specifies `scripts/task`'s `LUNG_VERIFY` and jail read-only mounts. Specific to `lung`'s agent loop and `scripts/task`. |
| **K02.c — Spend accounting, allowance, fuse & judge** | `LungSpec.Spend` (1) | **upstream** → `lib/vbm-orchestrator` *(or `lib/vbm-decision`)* | Exact picodollar `callCost`, allowance checkpointing, absolute `fuse`, and fail-open/extend `table` over a `Judge` decision. Zero `lung` vocabulary; `VbmOrchestrator` already models `fuse` and `Judge` verdicts. Extending `lib/vbm-orchestrator` (or `lib/vbm-decision`) avoids a new micro-library. |
| **K02.d — Lander `affects` closure spec** | `LungSpec.Affects` (1) | **upstream** → `vbm-land` *(or `lib/vbm-areas`)* | States `LAND_AFFECTS_CMD` (file classification + transitive Lean import closure with fuel). Already a general `vbm-land` / `vbm-areas` concern (decision 0048), not `lung`-specific; `vbm-land` stays its own repo, so upstream to `vbm-land` (or `lib/vbm-areas` if `vbm-areas` owns import-closure). |
| **K02.e — Check binary & registry** | `Lung.Check`, `Lung.Registry` (2) | **private** | `lung-check` runner (`IO.Process` parallel window + `gate-cache.sh` + `--item-files` CLI) and its generated `Registry` aggregate. (`Registry` is a known overlap hub — 94 direct imports — that should be split or kept minimal per decision 0047.) |
| **K02.f — Process/FS boundary check suites** | `Lung.AffectsCheck`, `Lung.BacklogCheck`, `Lung.CharterCheck`, `Lung.CopilotLoginCheck`, `Lung.InstancesCheck`, `Lung.LanderCheck`, `Lung.ReasoningCheck`, `Lung.TaskVerifyCheck`, `Lung.WorkItemCheck` (9) | **private** | Exercise real process/filesystem boundaries (`IO.Process` or `IO.FS`: `scripts/lean-affects.sh`, `docs/backlog/*.json`, `docs/charters/*.json`, Copilot credential store, instance/journal/lander dirs, `scripts/task`). |
| **K02.g — Pure-Lean check suites (redundant over proved specs)** | `Lung.AsksCheck`, `Lung.CallsCheck`, `Lung.ChatRequestCheck`, `Lung.CliPlanCheck`, `Lung.DeviceFlowCheck`, `Lung.InboxFilesCheck`, `Lung.InstancesReadCheck`, `Lung.InstructionsPlanCheck`, `Lung.JournalOpenCheck`, `Lung.LandedCheck`, `Lung.LimitsCheck`, `Lung.MailboxCheck`, `Lung.ModelPlanCheck`, `Lung.OffCheck`, `Lung.OutcomeCheck`, `Lung.PairingCheck`, `Lung.ProjectionCheck`, `Lung.ProvenanceCheck`, `Lung.PyStrikeCheck`, `Lung.ReadingCheck`, `Lung.RebuildCheck`, `Lung.RecordsCheck`, `Lung.RefusalCheck`, `Lung.ReplyCheck`, `Lung.RoleQueueCheck`, `Lung.SayCheck`, `Lung.SettleCheck`, `Lung.SetupPlanCheck`, `Lung.ShowCheck`, `Lung.SignCheck`, `Lung.ToolPortsCheck`, `Lung.WireErrorCheck` (32) | **private (delete — redundant tests)** | **32 pure-Lean modules** (`no IO.Process`, `no IO.FS`) that re-run `LungSpec.*` functions in memory against `Legacy` copies or fixed inputs. Per owner's point 3 ("DO NOT TEST WHAT HAS BEEN PROVEN: a test exists only for what Lean cannot see (a process boundary), never for a decision a theorem states"), these are candidates for deletion (moving any missing edge-case coverage into `example` / `decide` witnesses inside the corresponding `spec/` modules). |

### K03 — Work setup, telemetry, and work launch (38 modules: 21 spec, 17 impl [11 check-only, 6 non-check]; 0 unwired; 10,914 lines)

| Slice | Modules (count) | Verdict | Evidence & Reasoning |
|---|---|---|---|
| **K03.a — Work & telemetry executables and I/O boundaries** | `Lung.SinkClickHouse`, `Lung.TelemetryExe`, `Lung.TelemetryShip`, `Lung.TelemetrySpool`, `Lung.WorkExe`, `Lung.WorkMain` (6) | **private** | Process/HTTP/spool I/O boundaries (`Lung.Http` ClickHouse adapter, spool file reader/cursor, `lung-telemetry` and `lung-work` binaries). |
| **K03.b — Work & telemetry boundary conformance suites** | `Lung.IdentityCheck`, `Lung.TelemetryShipCheck`, `Lung.WorkBranchCheck`, `Lung.WorkEnvCheck`, `Lung.WorkLaunchCheck`, `Lung.WorkOutcomeCheck`, `Lung.WorkProfileCheck`, `Lung.WorkPromptCheck`, `Lung.WorkSetupCheck`, `Lung.WorkSpecCheck` (10) | **private** | All 10 use `IO.Process` or `IO.FS` (testing `git` branch/worktree, `jq`, `pool/claim` parity, ClickHouse/spool FS, identity files). Valid boundary tests. |
| **K03.c — Pure work-plan check suite** | `Lung.WorkPlanCheck` (1) | **private (delete — redundant test)** | Pure Lean (`no IO.Process`, `no IO.FS`); tests `LungSpec.WorkPlan` composition in memory, which is already proved in `WorkPlan`. |
| **K03.d — Work launch, setup, profile & journal drive** | `LungSpec.JournalDrive`, `LungSpec.MemoryBanks`, `LungSpec.RepoUrl`, `LungSpec.RunFailedCause`, `LungSpec.WorkBranch`, `LungSpec.WorkCalls`, `LungSpec.WorkEnd`, `LungSpec.WorkEnv`, `LungSpec.WorkLaunch`, `LungSpec.WorkOutcome`, `LungSpec.WorkPlan`, `LungSpec.WorkProfile`, `LungSpec.WorkPrompt`, `LungSpec.WorkSetup`, `LungSpec.WorkSpec`, `LungSpec.WorkSteps` (16) | **private** | Encode `lung`'s `pool/claim` / `lung-work` setup state machine, host-profile `repo_url`/`memory` bank rules, `LUNG_*` env vars, `agent/<id>-N` git branch naming, and `lung-agent` launch command. Specific to `lung`'s pool worker and host profile. |
| **K03.e — Telemetry events, lifecycle, flight record & shipper** | `LungSpec.TelemetryEvent`, `LungSpec.TelemetryLifecycle`, `LungSpec.TelemetryShip`, `LungSpec.FlightRecord` (4) | **private** *(incubating; split candidate)* | Explicitly marked `incubating: none (specific to lung's telemetry)` in their headers (`TelemetryEvent` encodes lung's 17 harness event kinds; `TelemetryLifecycle` maps `VbmDispatcher` + `JournalEvents`; `FlightRecord` reconstructs a run from those 17 kinds; `TelemetryShip` binds `QueueConn`/`ServeRun`/`BlockDigest` profiles). Keep `private` unless a second product adopts the same telemetry event schema. |
| **K03.f — Evidence store & telemetry sink port laws** | `LungSpec.SinkLaws` (1) | **new library `lib/vbm-sink-laws`** *(incubating, or **upstream** → `lib/vbm-journal`)* | Marked `incubating: candidate vbm-sink-laws` in header: `EvidenceConforms` (append-only hash-chained chunk store over `VbmJournal`, with `firstBad` tamper location and resume) and `TelemetryConforms` (idempotent at-least-once delivery, counted-loss backpressure) are completely generic over abstract keys/chunks — zero `lung` vocabulary. **Cohesion note (decision 0063):** rather than a standalone `lib/vbm-sink-laws`, the evidence-store laws extend `lib/vbm-journal` naturally, and only the generic counted-loss sink laws would need a new directory (or wait for a second consumer). |

---

## 2. Target architecture (partial — K01, K02, K03 only)

*(Full architecture, dependency DAG across all 41 clusters + `HUB`, remaining `lung` module count, and full area partition belong in part 3 synthesis. Below is the K01–K03 contribution.)*

### Libraries touched by K01–K03
1. **`lib/vbm-dispatcher`** *(existing, extend)*: absorbs `LungSpec.Backlog` (DAG readiness + conflict-free selection) and `LungSpec.Pace` (feed-to-capacity + 2-strike circuit breaker). Depends only on `Init` + `VbmWork`.
2. **`lib/vbm-scoreboard`** *(existing per decision 0058, extend)*: absorbs `LungSpec.Scoreboard` and the non-duplicated parts of `LungSpec.Health` (`status`, `progressOf`, `order`). Depends only on `Init`.
3. **`lib/vbm-strategy`** *(new hub directory per decision 0059)*: owns `LungSpec.Strategy`, `LungSpec.Flow`, and `LungSpec.Charter` (plus `Schedule` / `RiskOrder` from remaining clusters). Depends on `lib/vbm-scoreboard` (and `Init`).
4. **`lib/vbm-orchestrator`** *(existing, extend)*: candidate home for `LungSpec.Spend` (exact picodollar accounting + fuse + judge table), keeping `vbm-orchestrator` as the single owner of task-cycle money/fuse rules.
5. **`vbm-land`** *(existing separate repo, extend)*: candidate home for `LungSpec.Affects` (lander `LAND_AFFECTS_CMD` import-closure spec).
6. **`lib/vbm-journal`** *(existing, extend) or **`lib/vbm-sink-laws`** *(new, incubating)*: owns `LungSpec.SinkLaws` (`EvidenceConforms` + `TelemetryConforms`).

### What remains private in `lung` from K01–K03
- **Executables & I/O boundaries (22 impl):** `lung-dispatch`, `lung-queue`, `lung-serve`, `lung-work`, `lung-telemetry`, `lung-footprint`, `lung-check` (`Interp`, `ModelCall`, `Store`, `SinkClickHouse`, `TelemetryShip`, `TelemetrySpool`, `PoolQueue`, etc.).
- **Boundary conformance suites (28 check-only impl):** the 9 K01, 9 K02, and 10 K03 suites that exercise `IO.Process` or `IO.FS`.
- **Product-specific specs (48 spec):** K01's 27 pool/dispatch/serve/fleet/steward/metrics specs, K02's 3 interpreter/task-verify specs, and K03's 20 work-setup/telemetry specs (minus `SinkLaws`, plus `TelemetryEvent`/`FlightRecord`/`TelemetryShip`/`TelemetryLifecycle`).

### Natural areas within K01–K03
- **Area `dispatch-queue-serve` (K01 private):** `Dispatch*`, `Pool*`, `Queue*`, `Serve*`, `Reattach`, `Requeue`, `ScopeSweep`, `Fleet*`, `HealthReport`/`HealthRun`. Clean boundary: talks to `lib/vbm-dispatcher` and `K03.work-outcome` (`WorkOutcome`, `RunFailedCause`, `WorkSpec`, `PoolEvent`).
- **Area `work-launch` (K03 private work):** `Work*`, `RepoUrl`, `MemoryBanks`, `RunFailedCause`, `JournalDrive`.
- **Area `telemetry` (K03 private telemetry):** `Telemetry*`, `FlightRecord`, `SinkClickHouse`.
- **Area `agent-interp` (K02 private):** `Interp`, `ModelCall`, `Store`, `InterpRun`, `InterpStep`, `TaskVerify`, `Footprint`.
- **Area `check` (K02 boundary suites):** `Lung.Check` + `Lung.Registry` + the 28 retained process/FS suites. Splitting `Lung.Registry` (94 imports) per area would eliminate the single largest test-selection hub in K02.

---

## 3. What would be deleted from `lung` (K01–K03)

1. **Redundant pure-Lean `*Check` modules (34 modules):** 1 in K01 (`Lung.PoolRowsCheck`), 32 in K02 (`Lung.AsksCheck` through `Lung.WireErrorCheck` listed in K02.g), and 1 in K03 (`Lung.WorkPlanCheck`). None cross an `IO.Process` or `IO.FS` boundary; their assertions belong as `example`/`decide` witnesses in the proved `spec/` modules (owner's point 3).
2. **Duplicated definitions (2 modules / definitions):**
   - `LungSpec.Metrics.Ratio` (delete in favor of Lean core `Rat`).
   - `LungSpec.Health`'s local copies of `Direction`, `Reading`, `Floor`, `Verdict`, `Entry` (delete once `vbm-scoreboard` is vendored; merge `Health` into `lib/vbm-scoreboard`).
3. **Extracted to `witt3rd/vbm` or `vbm-land` (8 modules):** `LungSpec.Backlog`, `LungSpec.Pace`, `LungSpec.Scoreboard`, `LungSpec.Health`, `LungSpec.Strategy`, `LungSpec.Flow`, `LungSpec.Charter`, `LungSpec.SinkLaws` (plus `LungSpec.Spend` and `LungSpec.Affects` if upstreamed).

---

## 4. What could not be decided (for the owner)

1. **Hub registry & guidelines check (`witt3rd/vbm`):** Because `gh` is unauthenticated and `raw.githubusercontent.com` is unreachable in this sandbox, I could not read `witt3rd/vbm/registry` or `guidelines/{library-design,code-placement,factor-for-disjointness}.md`. The owner (or a connected run) must verify:
   - Whether `lib/vbm-scoreboard`, `lib/vbm-strategy`, `lib/vbm-decision`, `lib/vbm-areas`, `lib/vbm-sink-laws`, or `lib/vbm-sort-core` already exist in `witt3rd/vbm/registry`.
   - Whether `LungSpec.Charter` belongs in `lib/vbm-strategy` (with `Strategy` and `Flow`) or in `lib/vbm-scoreboard` (with `Scoreboard` and `Health`).
   - Whether `LungSpec.Spend` should upstream to `lib/vbm-orchestrator` or to `lib/vbm-decision`.
   - Whether `LungSpec.SinkLaws` should extend `lib/vbm-journal` (for `EvidenceConforms`) or become `lib/vbm-sink-laws` (incubating).
   - Whether `LungSpec.Affects` should upstream to `vbm-land` (as `LAND_AFFECTS_CMD`'s spec) or to a `lib/vbm-areas` directory in `witt3rd/vbm`.
2. **Pure-Lean `*Check` oracle parity:** Of the 34 pure-Lean `*Check` modules flagged for deletion, several (e.g., `CallsCheck`, `AsksCheck`, `RefusalCheck`) compare `LungSpec` functions against `Legacy` copies to guard wire/prompt-cache byte compatibility. The owner should confirm whether byte-for-byte regression against `Legacy` is still needed or can be replaced by `example` golden witnesses inside `spec/` (zero `impl/` test modules).
