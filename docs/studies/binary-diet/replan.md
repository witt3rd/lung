# Binary diet, study 2 of 2: replan after W3 type-flow contradiction

Status: study only (no product code changed). Measured on tree `c18ac8c` against Lean 4.35.0 and vendored `vbm-json` `v0.2.1` (`.land/pins.lock`). Supersedes the W1–W7 pilot order in [`slices.md`](slices.md).

## Why W3 blocked

1. **Distinct public types across module boundaries:** `Lean.Json` / `Lean.JsonNumber` and `LeanJson.Compat.Json` / `LeanJson.Compat.JsonNumber` are distinct Lean inductives/structures. Switching a module from `import Lean.Data.Json` to `import LeanJson.Compat` changes the public type of every declaration in that module whose signature mentions `Json` or `JsonNumber`.
2. **W3's fanout:** W3 flipped `LungSpec.Permille`, `LungSpec.JudgeWire`, `LungSpec.JudgeRun`, `LungSpec.ReviewWire`, and `LungSpec.RouteRun`. Those modules sit inside a **139-module connected component** of `Json`-exchanging modules and have direct callers outside `lung-work` (`Questions`, `ReviewTool`, `JudgeRead`, `RouteRead`, `JudgeRound`, `JudgeReport`, `JudgeShadow`, `JudgeSteps`, `SpendCall`, `OrchJudge`, `Lung.Judge`, and more), including **74 cross-module theorem-statement `Json` edges** across the repository. A bottom-up, few-modules-per-slice order without a boundary strategy cannot build green at intermediate steps.
3. **Tree growth since `inventory.md`:** Slices **A1–A4** from [`slices.md`](slices.md) have already landed (`skeleton` is 4,452,496 bytes with 0 `Lean.*` importers; `Lung.Http` and `Lung.JudgeReportMain` are decoupled from the `LungSpec` umbrella; `vendor/vbm-json` is at `v0.2.1` with `LeanJson.Compat`). Meanwhile, `lung-work` (`Lung.WorkExe`) grew from 35 to **63** `Lean.Data.Json` importers (**78** modules in its `Json`-exchange graph, 195 modules total) because `Lung.WorkMain -> Lung.ProviderConfig -> Lung.PoolQueue -> LungSpec.StewardAgreement -> LungSpec.StewardShadow` now pulls in the pool/steward/serve stack and `VbmDispatcherWire`.

---

## 1. Connected components of `Json`-exchanging modules

### Method

Computed directly from the compiled Lean 4.35.0 environment (`.lake/build/lib/lean/*.olean`) via `lake env lean --run` over `LungSpec`, `Lung`, `Lung.Check`, `LungSpec.Ledger`, and every executable root (`Lung.WorkExe`, `Lung.OrchestrateExe`, `Lung.QueueExe`, `Lung.ServeExe`, `Lung.DispatchExe`, `Lung.TelemetryExe`, `Lung.JudgeReportExe`, `Lung.StewardExe`, `Lung.Sim`, `Lung.CoreMain`):

1. Collect every constant `c` whose type (`ci.type.getUsedConstants`) references `` `Lean.Json `` or `` `Lean.JsonNumber ``.
2. For every constant `d` in a product/vendor module `A` (excluding `Lean.*`, `Init.*`, `Std.*`, `Lake.*`, `VbmJournal*`), record a directed edge `A -> B` whenever `d`'s type or body (`ci.value?`) references a `Json`-typed constant `c` defined in module `B ≠ A`.
3. Take undirected connected components over the resulting **186** modules and **231** directed edges (verified acyclic: 0 cycles).
4. Cross-check against source imports: **124** product/vendor modules import `Lean.Data.Json` (excluding tests/proofs/vectors). **10** of those have zero `Json` usage in their own declarations (`Lung.Env`, `Lung.Route`, `Lung.Sim`, `Lung.PoolChooseCheck`, `Lung.Python`, `LungSpec.HealthReport`, `LungSpec.Instructions`, `LungSpec.OrchestrateWorkspacePlan`, `LungSpec.Ledger`, and `LungSpec.Money` which already uses `LeanJson.Value`). `Lung.OrchestrateLander` only re-exports `LungSpec.OrchestrateLanderRead.Summary.ofJson`.

### Component table

("json lines" = lines matching `Lean.Data.Json|Json|toJson|fromJson|ofJson|mkObj|getObjVal|getStr?|getNat?|getBool?|getArr?|getInt?|getNum?|setObjVal!|TreeMap`—the approximate edit surface.)

| Component | Modules | In `lung-work` | Total lines | Json lines | Members / summary |
|---|---:|---:|---:|---:|---|
| **Comp 1** | 139 | 56 | 41,649 | 3,945 | Core wire/spec/driver graph (`Outcome`, `Codec`, `JudgeRun`, `JudgeWire`, `WorkMain`, `VbmOrchestratorWire`, `VbmDispatcherWire`, `Questions`, `ReviewTool`, `JudgeRead`, `RouteRead`, `JudgeRound`, `JudgeReport`, `JudgeShadow`, `JudgeSteps`, `SpendCall`, `OrchJudge`, `Lung.Judge`, etc.) |
| **Comp 2** | 9 | 6 | 3,024 | 361 | `BlockDigest`, `BlocksProgram`, `RegisterView`, `RegisterRun`, `Requeue`, `StewardShadow`, `StewardRun`, `Lung.StewardShadow`, `Lung.StewardShadowCheck` |
| **Comp 3** | 6 | 5 | 1,902 | 172 | `QueueConn`, `Charter`, `FleetPublish`, `FleetViewRun`, `Lung.PoolQueue`, `Lung.CharterCheck` |
| **Comp 4** | 5 | 1 | 587 | 37 | `LungSpec.Instances`, `InstancesRead`, `Lung.Instances`, `InstancesCheck`, `InstancesReadCheck` |
| **Comp 5** | 3 | 2 | 1,294 | 198 | `LungSpec.ProviderProfile`, `LungSpec.ProviderConfig`, `Lung.WorkStepsCheck` |
| **Comp 6** | 2 | 1 | 885 | 43 | `LungSpec.Backlog`, `Lung.BacklogCheck` |
| **Comp 7** | 2 | 1 | 456 | 28 | `LungSpec.Calls`, `Lung.CallsCheck` |
| **Comp 8** | 2 (+1 re-export) | 0 | 385 | 15 | `LungSpec.OrchestrateLanderRead`, `Lung.OrchestrateLanderCheck` (+ `Lung.OrchestrateLander` `export`) |
| **Comp 9** | 2 | 0 | 435 | 16 | `LungSpec.TelemetryMigrate`, `Lung.TelemetryMigrate` |
| **Comp 10** | 2 | 0 | 721 | 44 | `LungSpec.AgentProgress`, `LungSpec.ProcProgress` |
| **Comp 11** | 2 | 2 | 732 | 93 | `LungSpec.Decisions`, `LungSpec.DecisionsRun` |
| **Comp 12** | 2 | 0 | 346 | 18 | `LungSpec.MeshConfig`, `LungSpec.MeshPlan` |
| **Singletons (10)** | 10 | 2 | 2,869 | 437 | `ClaimPlan` (38, work), `StewardAgreement` (51, work), `SpendRead` (4), `Deployment` (32), `MemoryObs` (76), `ScoreboardFormat` (118), `DeviceFlowCheck` (20), `DispatchRunCliCheck` (21), `WireReplyCheck` (69), `WorkPromptCheck` (8) |
| **Dead imports (10)** | 10 | 2 | — | 10 | `HealthReport` (work), `OrchestrateWorkspacePlan` (work), `Instructions`, `Ledger`, `Money`, `Env`, `Route`, `Sim`, `PoolChooseCheck`, `Python` |

---

## 2. Boundary strategy: bridge vs. whole-component flip vs. abstract boundary

### What `vendor/vbm-json` (`LeanJson.Compat`) provides and does not

`vendor/vbm-json` `v0.2.1` provides `LeanJson.Compat` (`Value`, `Classes`, `Print`, `Parse`): `Json`, `JsonNumber`, `SMap` (sorted unique `List (String × α)` with `SMap.WF` and `get?_insert` / `mkObj_wf` theorems), `mkObj`, all accessors (`getObjVal?`, `getStr?`, `getNat?`, `getInt?`, `getBool?`, `getNum?`, `getArr?`, `getObj?`, `setObjVal!`, `mergeObj`), `ToJson`/`FromJson`, `compress`, `pretty`, and `parse`.

It does **not** provide `Bridge.ofLean` / `toLean` (and cannot inside `LeanJson.*`, because `vbm-json`'s Tier 1 enforces `Init`-only imports in `LeanJson/`), nor `deriving ToJson, FromJson` (unused in `lung`).

### Choice per component

| Component(s) | Choice | Why | Cost |
|---|---|---|---|
| **Comp 1** (139 mods, 3,945 json lines) & **Comp 2** (9 mods, 361 json lines) | **(a) Temporary bridge** (`spec/LungSpec/JsonBridge.lean`) | Too large for a single 150-line slice. Abstracting 139 modules to `String` (c) would force re-parsing at internal AST boundaries and break structural `mkObj`/`getObjVal?` theorems; a typeclass would require parameterizing dozens of structures and proofs. A temporary bridge (~30 lines: `ofLean`, `toLean`, `numOfLean`, `numToLean`) lives in `lung`, is imported **only** at `Compat <-> Lean` boundary edges, and is **deleted** by the final slice. | ~30-line temporary module (`JsonBridge.lean`) + ~1-line `JsonBridge.ofLean`/`toLean` calls at active boundary edges (max 80 external edges when `lung-work` finishes, burned down to 0 and deleted at the end). `JsonBridge.lean`'s own `import Lean.Data.Json` is allowed only while it exists. |
| **Comp 3** (6 mods, 172 json lines) & **Comp 5** (3 mods, 198 json lines) | **(a) Temporary bridge** (2 slices each) | Each component is ~172–198 json lines: splitting into 2 slices of ~80–119 lines keeps every slice under 150 lines, using `JsonBridge` on a single module-to-module edge (`FleetViewRun -> QueueConn` in Comp 3; `ProviderConfig`/`WorkStepsCheck -> ProviderProfile` in Comp 5) and removing it in the second slice. | 1 temporary bridge edge for 1 slice per component. |
| **Comp 4, 6, 7, 8, 9, 10, 11, 12**, **Singletons**, **Dead imports** | **(b) Whole-component / direct flip** | Each is 10–118 json lines (≤150 lines). Zero bridge needed. | None; single-slice, clean deletion of `Lean.Data.Json`. |
| **Abstract boundary (c)** | **Not used** | Every `Json`-exchanging boundary in `LungSpec` passes AST values (`Json`) to compose/inspect sub-objects or prove theorems over `mkObj`/`getObjVal?`; `String` or typeclass abstraction costs more lines and theorem churn than a temporary `ofLean`/`toLean` bridge that is deleted at the end. | — |

### Direction within Comp 1: top-down inside `lung-work`

Inside Comp 1, **top-down** (callers first, leaves last) is strictly cheaper than bottom-up:
- Flipping a caller `A` first breaks **0** other modules; `A` wraps its own calls to not-yet-flipped callees `B` with `JsonBridge`, and those wrappers are deleted as each `B` flips.
- When a shared leaf `B` in `lung-work` flips (e.g., `Outcome`, `Codec`, `JudgeRun`), only its remaining callers **outside** `lung-work` receive `JsonBridge` wrappers in that slice—never an uncontrolled cascade.

---

## 3. Ordered buildable slice list

Every slice below is **≤ ~150 production lines** (except `S0b` upstream vendor code and `W13`/`W14` single-module `JudgeWire`/`JudgeRun` at ~184/170 json lines), has **no feature flags**, and **deletes** `Lean.Data.Json` from its target modules (and deletes `JsonBridge` wrappers as edges close, culminating in deleting `JsonBridge.lean` itself).

### Verification of buildability at every step

We simulated the entire `S0a`–`W15b` sequence against the 231-edge directed `Json`-exchange DAG extracted from the compiled `.olean` environment: at every step `S`, every edge `(A, B)` whose endpoints are in different states (`Compat` vs `Lean`) is explicitly bridged by `JsonBridge`, there are **0** cycles, and after `W15b` there are **0** `Lean.Data.Json` imports and **0** `JsonBridge` imports remaining in `Lung.WorkExe`'s 195-module closure. (We did **not** run `lake build` on edited Lean code, as this is a document-only study.)

### Phase 0: Prerequisites (2 slices)

| Slice | Modules flipped / changed | Deletes | Dependencies | Check |
|---|---|---|---|---|
| **S0a** | Dead-import cleanup (10): `LungSpec.HealthReport`, `LungSpec.OrchestrateWorkspacePlan`, `LungSpec.Instructions`, `LungSpec.Ledger`, `LungSpec.Money`, `Lung.Env`, `Lung.Route`, `Lung.Sim`, `Lung.PoolChooseCheck`, `Lung.Python` (~14 lines). | `import Lean.Data.Json` from 10 modules. | None (A1–A4 already landed). | `mise exec -- scripts/tier1.sh` |
| **S0b** | Create `spec/LungSpec/JsonBridge.lean` (~30 lines); bump `vendor/vbm-orchestrator` (`VbmOrchestratorWire`) and `vendor/vbm-dispatcher` (`VbmDispatcherWire`) to `LeanJson.Compat` in `.land/pins.lock`; bridge their 6 callers (`OrchestrateMainRead`, `OrchestrateCheck`, `DispatchRunRead`, `DispatchCheck`, `DispatchRun`, `DispatchRunCheck`). | `Lean.Data.Json` from both vendored wire modules. | Upstream `vbm` releases for `vbm-orchestrator` & `vbm-dispatcher`. | `land-pin verify` + `scripts/tier1.sh` |

### Phase 1: Small components & singletons in `lung-work` (10 slices)

| Slice | Modules flipped | Deletes | Dependencies | Check |
|---|---|---|---|---|
| **S1** | `LungSpec.ClaimPlan`, `LungSpec.StewardAgreement` (~89 jlines, singletons). | `Lean.Data.Json` from 2 modules. | None. | `scripts/tier1.sh` |
| **S2a** | `LungSpec.Backlog`, `Lung.BacklogCheck`, `LungSpec.Calls`, `Lung.CallsCheck` (~71 jlines; Comp 6 + Comp 7). | `Lean.Data.Json` from 2 spec modules. | None. | `scripts/tier1.sh` |
| **S2b** | `LungSpec.Decisions`, `LungSpec.DecisionsRun` (~93 jlines; Comp 11). | `Lean.Data.Json` from 2 modules. | None. | `scripts/tier1.sh` |
| **S3** | `LungSpec.Instances`, `LungSpec.InstancesRead`, `Lung.Instances`, `Lung.InstancesCheck`, `Lung.InstancesReadCheck` (~37 jlines; Comp 4). | `Lean.Data.Json` from 2 modules. | None. | `scripts/tier1.sh` |
| **S4a** | `LungSpec.ProviderProfile` (~119 jlines; Comp 5 part 1); bridge `ProviderConfig` & `WorkStepsCheck`. | `Lean.Data.Json` from `ProviderProfile`. | `S0b` (`JsonBridge`). | `scripts/tier1.sh` |
| **S4b** | `LungSpec.ProviderConfig`, `Lung.WorkStepsCheck` (~79 jlines; Comp 5 part 2). | `Lean.Data.Json` from `ProviderConfig` + Comp 5 bridges. | `S4a`. | `scripts/tier1.sh` |
| **S5a** | `LungSpec.Charter`, `Lung.CharterCheck`, `LungSpec.FleetViewRun` (~90 jlines; Comp 3 part 1); bridge `FleetViewRun -> QueueConn`. | `Lean.Data.Json` from 2 modules. | `S0b`. | `scripts/tier1.sh` |
| **S5b** | `LungSpec.QueueConn`, `Lung.PoolQueue`, `LungSpec.FleetPublish` (~82 jlines; Comp 3 part 2). | `Lean.Data.Json` from 3 modules + Comp 3 bridge. | `S5a`. | `scripts/tier1.sh` |
| **S6a** | `LungSpec.RegisterView`, `LungSpec.RegisterRun` (~150 jlines; Comp 2 part 1); bridge `StewardRun -> RegisterView`. | `Lean.Data.Json` from `RegisterView`. | `S0b`. | `scripts/tier1.sh` |
| **S6b** | `LungSpec.BlockDigest`, `LungSpec.BlocksProgram`, `LungSpec.Requeue` (~60 jlines; Comp 2 part 2); bridge `StewardRun -> BlockDigest`. | `Lean.Data.Json` from 3 modules. | `S0b`. | `scripts/tier1.sh` |
| **S6c** | `LungSpec.StewardShadow`, `LungSpec.StewardRun`, `Lung.StewardShadow`, `Lung.StewardShadowCheck` (~151 jlines; Comp 2 part 3). | `Lean.Data.Json` from 2 modules + all Comp 2 bridges. | `S6a`, `S6b`. | `scripts/tier1.sh` |

### Phase 2: `lung-work` inside Component 1 (top-down, 19 slices + gate slice)

| Slice | Modules flipped (~jlines) | Deletes | Bridge delta (work-internal / external) | Check |
|---|---|---|---|---|
| **W1** | `Lung.WorkMain`, `Lung.TelemetrySpool`, `LungSpec.WorkEnd`, `LungSpec.WorkLaunch`, `LungSpec.LaunchRoute`, `LungSpec.RepoUrl`, `LungSpec.WorkPlan` (~90) | `Lean.Data.Json` from 5 modules. | +19 work-internal, +3 external (`IdentityCheck`, `ServeMain`, `WorkPlanCheck`). | `scripts/tier1.sh` |
| **W2** | `LungSpec.WorkSteps`, `LungSpec.WorkRun`, `LungSpec.WorkOutcome` (~123) | `Lean.Data.Json` from 3 modules + `WorkMain`/`End`/`Spool` bridges. | 17 internal, +2 external (`WorkOutcomeCheck`, `TelemetryShip`). | `scripts/tier1.sh` |
| **W3** | `LungSpec.RunFailedCause`, `LungSpec.WorkSpec` (~151) | `Lean.Data.Json` + `TreeMap.Raw` from 2 modules. | 16 internal, +3 external (`WorkLaunchCheck`, `WorkPlanCheck`, `WorkSpecCheck`). | `scripts/tier1.sh` |
| **W4** | `LungSpec.WorkItem`, `LungSpec.Addressing`, `LungSpec.Identity` (~148) | `Lean.Data.Json` + `TreeMap.Raw` from 3 modules. | 11 internal, +7 external (`IdentityCheck`, `AddressedRows`, `SendTool`, etc.). | `scripts/tier1.sh` |
| **W5** | `LungSpec.WorkProfile`, `LungSpec.ProviderReaders` (~150) | `Lean.Data.Json` + `JsonNumber` from 2 modules. | 9 internal, +2 external (`WorkPlanCheck`, `WorkProfileCheck`). | `scripts/tier1.sh` |
| **W6a** | `LungSpec.PoolEvent`, `LungSpec.TelemetryLifecycle` (~85) | `Lean.Data.Json` + `TreeMap.Raw` from 2 modules. | 7 internal, +2 external (`TelemetryShip`). | `scripts/tier1.sh` |
| **W6b** | `LungSpec.TelemetryEvent`, `LungSpec.JournalEvents` (~83) | `Lean.Data.Json` from `TelemetryEvent`. | 7 internal, +1 external (`TelemetryShip`). | `scripts/tier1.sh` |
| **W7** | `LungSpec.Outcome`, `LungSpec.PoolSession`, `LungSpec.Session`, `LungSpec.SessionRound`, `LungSpec.JournalDrive`, `LungSpec.Rebuild`, `LungSpec.CliPlan` (~129) | `Lean.Data.Json` from `Outcome`. | 9 internal, +7 external (`ChatTrace`, `CoreMainRead`, `MemoryRetain`, `SpendRun`, `Ports`, `ChatRequestCheck`, `OutcomeCheck`). | `scripts/tier1.sh` |
| **W8** | `LungSpec.Codec`, `LungSpec.Stored` (~147) | `Lean.Data.Json` from 2 modules. | 5 internal, +10 external (9 `Codec` callers + `ChatTrace -> Stored`). | `scripts/tier1.sh` |
| **W9** | `LungSpec.JsonRead`, `LungSpec.CallNumbers`, `LungSpec.WireRequest`, `LungSpec.MemoryBanks` (~114) | `Lean.Data.Json` from 4 modules. | 4 internal, +11 external (`JsonRead`×6, `WireRequest`×3, `CallNumbers`, `MemoryBanks`). | `scripts/tier1.sh` |
| **W10** | `LungSpec.QueueCli`, `LungSpec.ServeRead`, `LungSpec.ServePlan`, `LungSpec.ServeRun`, `LungSpec.DispatchRunRead`, `LungSpec.DispatchRunWorld` (~124) | `Lean.Data.Json` from 5 modules + `VbmDispatcherWire -> DispatchRunRead` bridge. | 5 internal, +9 external (`ServeMain`, `DispatchRun`, `ServePlanCheck`, `ServeReattach`, `DispatchTick`, `PoolQueueCheck`). | `scripts/tier1.sh` |
| **W11a** | `LungSpec.RunSpecRead`, `LungSpec.PoolRowsRead` (~93) | `Lean.Data.Json` from 2 modules. | 4 internal, +4 external (`DispatchRunCli`, `DispatchRunCliRead`, `ServePlanCheck`, `PoolRowsCheck`). | `scripts/tier1.sh` |
| **W11b** | `LungSpec.FleetView`, `LungSpec.FleetProject`, `LungSpec.HealthRun` (~103) | `Lean.Data.Json` from 2 modules. | 1 internal, 65 external. | `scripts/tier1.sh` |
| **W12a** | `LungSpec.Permille`, `LungSpec.ReviewWire` (~108) | `Lean.Data.Json` + `JsonNumber` from 2 modules. | 3 internal, 65 external. | `scripts/tier1.sh` |
| **W12b** | `LungSpec.ReviewTool`, `LungSpec.Questions`, `LungSpec.Reply` (~84) | `Json` references from 3 modules. | 3 internal, +3 external (`Ports`, `ModelCall`, `ModelPlanCheck`). | `scripts/tier1.sh` |
| **W13** | `LungSpec.JudgeWire` (~184; 1 module, 0 external callers) | `Lean.Data.Json` from `JudgeWire`. | 3 internal, 68 external. | `scripts/tier1.sh` |
| **W14** | `LungSpec.JudgeRun` (~170; 1 module) | `Lean.Data.Json` from `JudgeRun`. | 2 internal, +10 external (`Judge`, `JudgeRead`, `JudgeReport`, `JudgeRound`, `JudgeShadow`, `JudgeSteps`, `RouteRead`, `SpendCall`, `OrchJudge`, `JudgeReport` callers). | `scripts/tier1.sh` |
| **W15a** | `LungSpec.RouteRun` (~91) | `Lean.Data.Json` from `RouteRun`. | 1 internal, +1 external (`RouteRead`). | `scripts/tier1.sh` |
| **W15b** | `LungSpec.OrchestrateMainRead` (~72) | `Lean.Data.Json` from `OrchestrateMainRead` + `VbmOrchestratorWire` bridge. | **0 internal**, +1 external (`OrchestrateMain`). | `scripts/tier1.sh` |
| **W16** | **Pilot gate slice:** add `Lung.WorkExe` (plus already-clean `Lung.ProtectedExe`, `Lung.Skeleton`) to `LeanFreeGate` in `scripts/tier1.sh`; run `scripts/scoreboard.sh --write`. | `libLean.a` & `libleancpp.a` from `lung-work`. | 0 `Lean.*`, 0 `JsonBridge` in `Lung.WorkExe`. | `scripts/tier1.sh` + `scripts/test_work.sh` differential JSON check. |

### Phase 3: Remaining executables & bridge deletion

1. **`lung-judge-report` (~2 slices + gate):** `JudgeShadow`, `JudgeReport`, `JudgeRead`, `JudgeRound`, `JudgeSteps`; add `Lung.JudgeReportExe` to `LeanFreeGate`.
2. **`lung-telemetry` (~2–3 slices + gate):** `TelemetryShip`, `SinkClickHouse`, `ScoreboardFormat`, `TelemetryMigrate` + `Lung.TelemetryMigrate` (Comp 9); add `Lung.TelemetryExe` to `LeanFreeGate`.
3. **`lung-queue`, `lung-steward`, `lung-dispatch`, `lung-serve` (~3–4 slices + gates):** `DispatchTickPlan`, `Lung.DispatchTick`, `Lung.DispatchRun`, `Lung.DispatchRunCli`, `DispatchRunCliRead`, `ServeTick`, `ServeReattach`, `Lung.ServeMain`; add `QueueExe`, `StewardExe`, `DispatchExe`, `ServeExe` to `LeanFreeGate`.
4. **`lung-orchestrate` (~5–6 slices + gate):** `OrchestrateLanderRead` + `Check` + `export` (Comp 8), `AgentProgress` + `ProcProgress` (Comp 10), `SpendRead`, `SpendCall`, `SpendRun`, `OrchJudge`, `RouteRead`, `Jnl`, `JournalOpen`, `OrchestrateJudge`, `OrchestrateMain`; add `Lung.OrchestrateExe` to `LeanFreeGate`.
5. **`lung-sim` & `lung-agent` (~8–10 slices + gates):** `MeshConfig` + `MeshPlan` (Comp 12), `Deployment`, `MemoryObs`, `MemoryWire`, `MemoryRun`, `MemoryTools`, `MemoryWiring`, `MemoryRetain`, `ChatTrace`, `ChatRequest`, `CoreMainRead`, `CopilotLogin`, `PyStrike`, `ReasoningLog`, `RunLimits`, `SendTool`, `TickEvent`, `ToolPorts`, `AddressedRows`, `CallProgress`, `Lung.Copilot`, `Lung.Limits`, `Lung.Llm`, `Lung.ModelCall`, `Lung.Native`, `Lung.Ports`, `Lung.Roles`; add `Lung.Sim` and `Lung.CoreMain` to `LeanFreeGate`.
6. **`lung-check` & final cleanup (~3–4 slices):** migrate remaining `*Check` modules (`DeviceFlowCheck`, `DispatchRunCliCheck`, `WireReplyCheck`, `WorkPromptCheck`, `CliPlanCheck`, `InterpPlanCheck`, `ModelPlanCheck`, `OrchestrateCheck`, `DispatchCheck`, etc.), **delete `spec/LungSpec/JsonBridge.lean`**, add `Lung.Check` to `LeanFreeGate`.

---

## 4. Typed closure gate (`LeanFreeGate`)

- **Implementation:** Add `scripts/LeanFreeGate.lean` (or a `--lean-free ROOT...` mode in `scripts/ClosureGate.lean`) following `scripts/SealedReach.lean`'s `importsOf` + `closure` walk over `env.header.moduleNames` and `env.header.moduleData[i]!.imports` after `importModules #[{ module := root }] {}` (never `grep` over source files).
- **Rule:** Fail with exit 1 and print the offending module path if any module `m` in `root`'s transitive import closure satisfies `m == `Lean || m.getRoot == `Lean` (or `m == `LungSpec.JsonBridge` once `JsonBridge` is deleted / for any `LeanFreeGate`-listed executable).
- **Negative self-test (`--selftest`):** Run the same check against a known `Lean`-importing module (e.g. `scripts.ClosureGate` or an unmigrated executable root) and assert exit ≠ 0, proving the gate can fail.
- **Where it runs:** In `scripts/tier1.sh` (stage 2, alongside `land-lean axiom --selftest`), starting with `Lung.ProtectedExe` and `Lung.Skeleton` immediately, adding `Lung.WorkExe` in **W16**, and adding each subsequent executable in its final slice.

---

## 5. Revised expected sizes

| Executable | Current size (bytes) | Expected size after migration | Linker removal |
|---|---:|---|---|
| `lung-protected` | 2,843,576 | 2,843,576 (unchanged) | Already 0 `libLean.a` |
| `skeleton` | 4,452,496 | 4,452,496 (unchanged) | Already 0 `libLean.a` |
| `lung-work` (pilot) | 79,700,800 | **~4.5–6.0 MiB** | Drops `libLean.a` (66.52 MiB) + `libleancpp.a` (0.60 MiB); `libStd.a` (~1.20 MiB) remains for `Std.Time` (`WorkMain`, `TelemetrySpool`, `PoolQueue`, etc.). |
| Other executables (`lung-judge-report` .. `lung-check`) | 78,873,048 – 90,945,256 | **~4.5–8.0 MiB** | Same `libLean.a` + `libleancpp.a` removal; `libStd.a` remains where `Std.Time` / `Std.Internal.UV.Timer` is used. |

(Note: [`slices.md`](slices.md) estimated `~3 MB` for `lung-work`; `~4.5–6.0 MiB` is more realistic given `skeleton` at 4.45 MB and `libStd.a` at 1.20 MiB.)

---

## Candour: what was not verified

1. **No Lean compilation was run on edited code:** Because this is a document-only study, we did not create `JsonBridge.lean` or compile any slice (`lake build` / `scripts/tier1.sh`).
2. **Proof-tactic effort in `LeanJson.Compat`:** Cross-module theorem-statement `Json` edges (74 across the repo) and `decide +kernel` / `rfl` witnesses over `SMap` vs `Std.TreeMap.Raw` were not test-compiled; `W13` (`JudgeWire`, 184 jlines) and `W14` (`JudgeRun`, 170 jlines) may need proof-tactic adjustments or splitting if `SMap.ofList` reduction is slow in kernel proofs.
3. **JSON byte-identity:** `LeanJson.Compat` `compress` / `parse` differential behaviour on `lung-work`'s corpus (`scripts/test_work.sh`) was not executed; `W16` includes the differential byte test.
4. **Line-count estimates:** Slice sizes are reported in `Json`-touching lines from regex counts; actual diffs will vary slightly with `import` lines, `JsonBridge` wrappers, and theorem proof updates.
