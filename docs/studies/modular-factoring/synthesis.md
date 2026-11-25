# Modular factoring, study 2 of 3 (synthesis): placement, target architecture, and resulting areas

Synthesised from `placement-1.md` (`K01`–`K03`), `placement-2.md` (`K04`–`K06`), `placement-3.md` (`K07`–`K10`), and `placement-4.md` (`K11`–`K41`, `HUB`, vendored), against `inventory.json` (476 cluster modules + 2 umbrellas = 478 graph nodes: 402 own modules across 32 clusters, 74 reached vendored modules across 9 clusters).

**Source state and unread external inputs.**
- `gh` is unauthenticated in this sandbox (`gh auth` exit 1) and `raw.githubusercontent.com` is unreachable, so `witt3rd/vbm/contents/guidelines/{library-design,code-placement,factor-for-disjointness}.md` and `witt3rd/vbm/contents/registry` could not be fetched directly.
- `docs/plan/70-components.md` does not exist in this checkout.
- All local evidence was read: `AGENTS.md`, `docs/decisions/{0049,0058,0059,0062,0063,0067}*.md`, `docs/studies/modular-factoring/{README.md,inventory.json}`, and `placement-{1,2,3,4}.md`.
- **Snapshot note:** `inventory.json` records 402 own modules at `2026-11-22T03:04:29-08:00`. At the current HEAD, 53 of those files are already absent from disk (post-0049 chief/steward cleanup and early extractions); the table below accounts for all 402 baseline own modules and notes what is already deleted on disk.

**Owner's structural frame (2026-11-22).**
1. The `vbm-*` libraries live as directories `lib/<name>/` in one public hub repository (`witt3rd/vbm`), each validated as its own area (overlap = declared in-repo dependency).
2. Products (`lung` and others) stay separate private repositories; `vbm-land` stays its own repository.
3. A "new library" means a new `lib/<name>/` directory in `witt3rd/vbm`; a generic feature grown by `lung` is added to the appropriate `lib/<name>/` directory in the hub.
4. Keep the family cohesive and few: merging into an existing library beats creating a new one (decision 0063).
5. Do not test what has been proven: tests exist only at process or filesystem boundaries, never for pure-Lean decisions a theorem states. Nothing is added without deleting something.

---

## 1. Cross-part conflict resolutions

No cluster was re-decided; the following cross-part boundaries were aligned:

1. **`Charter` (`K01.g`, part 1):** Part 1 offered `lib/vbm-strategy` or `lib/vbm-scoreboard`. Per decision 0059, `Charter` is the owner's mutable data for `vbm-strategy` and `vbm-scoreboard` is its mechanical projection. Placed in **`lib/vbm-strategy`** alongside `Strategy` and `Flow`.
2. **`Spend` (`K02.c`, part 1):** Part 1 offered `lib/vbm-orchestrator` or `lib/vbm-decision`. Since `VbmOrchestrator` already models `fuse` and `Judge` verdicts, placed in **`lib/vbm-orchestrator`** to keep task-cycle money/fuse rules in one library.
3. **Lander & path-guard specs (`Affects` `K02.d`, `PathGuard` `K05-d`, `OrchestrateLanderRead`/`LanderSteps` `K10-b`, `ShellGlob`/`JailProtect` `K11`, `Lander` `K17`):** All specify `vbm-land` contracts (import closure, write guard, lander state machine, protected-paths glob, lander port). Consolidated onto **`vbm-land`** (separate repo).
4. **`SinkLaws` (`K03.f`, part 1):** Rather than creating a 1-module `lib/vbm-sink-laws`, `EvidenceConforms` extends **`lib/vbm-journal`** and `TelemetryConforms` stays `incubating` in `lung` (or `lib/vbm-journal`) until a second product uses counted-loss sink laws (decision 0063: prefer few libraries).
5. **Redaction (`ReasoningText.clean` `K07-h`, `Redact` `K24`, `Policy` redaction `HUB`):** Parts 3 and 4 align on **`lib/vbm-context`** as the single owner of generic list redaction.
6. **Scheduling (`Parallel` `K22`, `RiskOrder` `K26`, `Schedule` `K27`):** Placed together in **`lib/vbm-schedule`** (new, `incubating` until a second consumer or merged into `lib/vbm-strategy`), sharing `SortCore` (`lib/vbm-sort`, `incubating: candidate vbm-sort-core`).

---

## 2. Master placement table (all 41 clusters of study 1)

Verdicts: **`exists-and-duplicated`** | **`upstream`** | **`new library lib/<name>`** | **`private`** (with `delete` noted for retired/redundant/already-removed modules, and `vendored` for the 9 external clusters).

| Cluster | Modules (count, lines) | Verdict | Evidence & placement summary |
|---|---|---|---|
| **K01** | 59 (37s/22i; 18,042L) | **split: `upstream` + `new library lib/vbm-strategy` + `exists-and-duplicated` + `private`** | `Backlog`, `Pace` → **upstream** `lib/vbm-dispatcher`. `Scoreboard`, `Health` (duplicating `Scoreboard` types) → **exists-and-duplicated / upstream** `lib/vbm-scoreboard`. `Strategy`, `Flow`, `Charter` → **new library `lib/vbm-strategy`** (decision 0059). `Metrics.Ratio` → **exists-and-duplicated** (use core `Rat`). `PoolRowsCheck` (1) → **delete** (pure Lean). Remaining 47 (`Dispatch*`, `Pool*`, `Queue*`, `Serve*`, `Fleet*`, `StewardPlan`, `BlockDigest`, `HealthReport`/`Run`, 9 boundary `*Check`) → **private**. |
| **K02** | 52 (5s/47i; 6,759L) | **split: `upstream` + `private` + `delete` (32 pure checks)** | `Spend` → **upstream** `lib/vbm-orchestrator`. `Affects` → **upstream** `vbm-land`. `Interp`, `ModelCall`, `Store`, `Footprint`, `InterpRun`, `InterpStep`, `TaskVerify`, `Check`, `Registry`, plus 9 process/FS `*Check` suites → **private**. Remaining 32 pure-Lean `*Check` modules (no `IO.Process`/`IO.FS`) → **private (delete — redundant tests)** (13 of K02's checks + `Affects` + `TaskVerify` already deleted on disk). |
| **K03** | 38 (21s/17i; 10,914L) | **split: `upstream` + `private` + `delete` (1 pure check)** | `SinkLaws` (`EvidenceConforms`) → **upstream** `lib/vbm-journal` (`TelemetryConforms` `incubating`). `WorkPlanCheck` (1) → **private (delete — redundant test)**. Remaining 36 (`Work*` setup/launch/profile, `Telemetry*`, `FlightRecord`, `SinkClickHouse`, `Lung.WorkExe/TelemetryExe`, 10 boundary `*Check` suites) → **private**. |
| **K04** | 36 (25s/11i; 7,891L) | **split: `new library lib/vbm-instructions` + `upstream` + `private` + `delete`** | `Instructions`, `InstructionsPlan` → **new library `lib/vbm-instructions`** (`incubating` until second consumer). `ReviewWire` → **upstream** `lib/vbm-work`. `MemoryPort` (`retain` idempotence) → **upstream** `lib/vbm-memory`. `Addressing`, `Gateway` → **upstream** `lib/vbm-work` (or `incubating`). `MeshMigration` → **delete** (contracting to `Identity`). `RoleCheck`, `RoleQueue` → **delete** (legacy/0049). Remaining 26 (`CoreMain*`, `Roles*`, `Models`, `Vars`, `Ports`, `ToolPorts`, `ReviewTool`, `MemoryRun/Retain/Tools/Wiring`, `Lung.Memory*`, `Identity`, `AddressedRows`, `LaunchRoute`, `Send*`, `Mesh*`, `Lung.Instructions*`) → **private**. |
| **K05** | 33 (32s/1i; 7,072L) | **split: `upstream` (`vbm-land`) + `delete` (retired 0049) + `private`** | `PathGuard` → **upstream** `vbm-land`. `InPlace` → **exists-and-duplicated** (use core `List`; delete). `Delivery` → **upstream** `lib/vbm-work` (or `incubating`). `Turn` → **private / incubating** (candidate `lib/vbm-context` on second consumer). `Chief*`, `Steward`, `Calls`, `CallGuard`, `Delegation`, `Feasibility`, `Fleetwork`, `Topology`, `Roles`, `Reading`, `Refusal`, `Settle`, `Away`, `Preamble`, `PreambleCheck`, `Projection`, `Say`, `Continuation`, `Speculation`, `Validator`, `Watchdog` (27; 15 already deleted on disk) → **delete** (retired by decision 0049 / dead sketches). `Tools` → **private** (or retire). |
| **K06** | 32 (12s/20i; 4,795L) | **split: `exists-and-duplicated` + `upstream` + `new library lib/vbm-oauth` + `private` + `delete`** | `WireReply.events` → **exists-and-duplicated** (`VbmLlm.Sse`). `CacheMark` helpers → **upstream** `lib/vbm-llm`. `DeviceFlow`, `CopilotNetFlow` → **new library `lib/vbm-oauth`** (`incubating` until second consumer). `SubstrateCheck`, `WireReplyCheck`, `FinishCheck`, `InterpPlanCheck` (4) → **delete** (redundant/legacy oracle tests). Remaining 26 (`Clock`, `Durable`, `WireRequest/Reply/Error`, `ChatRequest`, `Native`, `Llm`, `ClassifyTest`, `Copilot*`, `Breaker*`, `RunLimits`, `Limits`, `Spend`, `Judge`, `Inbox*`, `Runtime`, `Sim`, `Skeleton`) → **private**. |
| **K07** | 29 (27s/2i; 7,765L) | **split: `exists-and-duplicated` + `upstream` + `private`** | `Admission.intake` → **exists-and-duplicated** (`VbmContext.Excerpt`; delete `LungSpec.Admission`, upstream `page` to `lib/vbm-context` if needed). `Fence` → **upstream** `lib/vbm-journal` (already deleted on disk). `Provenance` → **upstream** `lib/vbm-work` (or `incubating`). `MemoryWire` Part A → **upstream** `lib/vbm-memory`. `ReasoningText` redaction → use `lib/vbm-context`. Remaining 24 (`Persist`, `Rebuild`, `Host*`, `InboxIntake`, `InterpPlan`, `RecoverPlan`, `Laws`, `Liveness`, `Session`, `OutcomeEnd`, `Reply`, `EditSteer`, `Verifier*`, `FinishCheck`, `CallNumbers`, `Reasoning*`, `JournalEvents`, `ChatTrace`, `MemoryPlan/Block`, `Lung.Admission/Verifier`) → **private**. |
| **K08** | 27 (22s/5i; 9,119L) | **split: `upstream` + `private` (`incubating`)** | `Permille`, `JudgeWire` → **upstream** `lib/vbm-decision`. `Money` → **upstream** `lib/vbm-llm`. `JudgeShadow`, `JudgeReport` → **private (`incubating`: candidate `lib/vbm-decision`)**. Remaining 22 (`OrchJudge`, `JudgeSteps/Round/Read`, `OrchestrateJudge*`, `JudgeReportMain/Exe`, `Route*`, `ClaimPlan`, `PoolSession`, `Spend*`, `Cli*`, `Questions`) → **private**. |
| **K09** | 25 (22s/3i; 5,592L) | **split: `private` (`incubating`) + `delete`** | `Ring` → **private (`incubating`)**. `Wake` (already deleted on disk), `Basic`, `Asks`, `MemberPlan`, `OffGate` (5) → **delete** (stub / retired 0049). `JailGolden` `legacyArgs` 9,720-config grid → **delete** (keep 3 literal `bwrap` argv pins). Remaining 19 (`Agent*`, `Handoff`, `Context`, `Journal`, `Live`, `Provider`, `Recovery`, `Supervisor`, `Ingress`, `Jail`, `PyStrike`, `Lung.Python`, `Instances*`, `Heartbeat`, `Off`) → **private**. |
| **K10** | 25 (8s/17i; 2,951L) | **split: `upstream` + `private` + `delete` (temp adapter)** | `OrchestrateDrive` → **upstream** `lib/vbm-orchestrator`. `OrchestrateLanderRead`, `LanderSteps` → **upstream** `vbm-land`. `OrchestrateTaskAgent`, `OrchestrateTaskAgentCheck` (2) → **delete** once `scripts/task` is retired. Remaining 20 (`Orchestrate*`, `AgentEnd`, `CallTotals`, and 7 process/FS `*Check` suites) → **private**. |
| **K11** | 7 (3s/4i; 908L) | **split: `upstream` (`vbm-land`) + `private`** | `ShellGlob`, `JailProtect` → **upstream** `vbm-land`. `ProtectedPlan`, `ProtectedMain`, `ProtectedExe`, `ShellGlobCheck`, `JailProtectCheck` (5) → **private** (or move to `vbm-land` if `vbm-land` ships `lung-protected`). |
| **K12** | 2 (2s/0i; 294L) | **exists-and-duplicated** | `JournalOpen`, `JnlRead` duplicate `VbmJournal.{Driver,Sig,Json,Basic}`. **Delete** both (plus `JournalOpenCheck` in `K02`). |
| **K13** | 1 (0s/1i; 5L) | **private (delete)** | `Lung.Basic` (5L umbrella smoke test). **Delete** once `LungSpec` umbrella is retired (decision 0067). |
| **K14** | 1 (0s/1i; 35L) | **private** | `Lung.Sign`: host key path (`$LUNG_HOME/journal.key`) and mode-0600 key loader. |
| **K15** | 1 (1s/0i; 563L) | **split: `private` (`incubating`) + `private`** | `Deployment`: generic `[DecidableEq Port]` secret-ref validator is `incubating` (candidate `lib/vbm-work` on second product); 14-port enum is **private**. |
| **K16** | 1 (1s/0i; 155L) | **exists-and-duplicated** | `JournalSig` is already implemented/proved in `VbmJournal.Sig`. **Delete** (already absent on disk; delete `SignCheck` in `K02`). |
| **K17** | 1 (1s/0i; 257L) | **exists-and-duplicated / upstream (`vbm-land`)** | `Lander` specifies `vbm-land`'s own state machine. Move to `vbm-land` and **delete** (already absent on disk). |
| **K18** | 1 (1s/0i; 259L) | **upstream (`lib/vbm-dispatcher`)** | `Lanes`: generic reserved-capacity host admission with zero lung vocabulary. |
| **K19** | 1 (1s/0i; 124L) | **private** | `Ledger`: maps lung's own theorems to `LandLedger` (drop `import LungSpec` umbrella). |
| **K20** | 1 (1s/0i; 43L) | **exists-and-duplicated** | `LogFile`: line splitting / torn-tail detection already proved in `VbmJournal.Basic`/`Scan`. **Delete**. |
| **K21** | 1 (1s/0i; 125L) | **upstream (`lib/vbm-work`) or `delete`** | `Mandate`: generic grant ledger (standing design; already absent on disk — retire or upstream to `lib/vbm-work`). |
| **K22** | 1 (1s/0i; 568L) | **new library `lib/vbm-schedule`** *(with K26, K27)* | `Parallel`: pure makespan lower bounds over generic `Task` and `m` machines (already absent on disk). |
| **K23** | 1 (1s/0i; 59L) | **private** | `ReasoningTier`: lung's 100-run / 30d / 180d retention policy (already absent on disk). |
| **K24** | 1 (1s/0i; 53L) | **upstream (`lib/vbm-context`)** | `Redact`: 53L generic list redaction contract (`redact_length`, `redact_idempotent`). |
| **K25** | 1 (1s/0i; 481L) | **upstream (`lib/vbm-llm`)** | `ReportedUsage`: provider-reported token/AIU parser (already absent on disk). |
| **K26** | 1 (1s/0i; 340L) | **new library `lib/vbm-schedule`** *(with K22, K27)* | `RiskOrder`: pure hurdle ordering (`c_i / q_i`) over `SortCore` (already absent on disk). |
| **K27** | 1 (1s/0i; 235L) | **new library `lib/vbm-schedule`** *(with K22, K26)* | `Schedule`: pure Smith's rule (`w / p`) over `SortCore` (already absent on disk). |
| **K28** | 1 (1s/0i; 824L) | **upstream (`lib/vbm-scoreboard`)** | `ScoreboardFormat`: `"v": 1` JSONL wire format (keep `fromLegacy` migration helper private or delete). |
| **K29** | 1 (1s/0i; 425L) | **upstream (`lib/vbm-dispatcher`)** | `Spawn`: pure on-demand spawner/reconciler over `SortCore` (already absent on disk). |
| **K30** | 1 (1s/0i; 200L) | **upstream (`lib/vbm-memory`)** | `Tenant`: pure cross-tenant trust policy & `attachOk` on scopes. |
| **K31** | 1 (1s/0i; 365L) | **upstream (`lib/vbm-dispatcher`)** | `TickEvent`: wraps `VbmDispatcher.Pool.ready` + JSON round-trip. |
| **HUB** | 18 (15s/3i; 5,934L) | **split: `upstream` + `new library lib/vbm-sort` + `exists-and-duplicated` + `private`** | `SortCore` → **new library `lib/vbm-sort`** (`incubating: candidate vbm-sort-core`). `JsonRead` → **upstream** `lib/vbm-json`. `Judge` → **exists-and-duplicated** (`lib/vbm-decision`). `JudgeRun` → **upstream** `lib/vbm-decision` (wire) + **private** (glue). `Outcome` (generic) + `WorkItem` → **upstream** `lib/vbm-work` (adapter stays private). `Policy` → **split** (`lib/vbm-llm` breaker/cost, `lib/vbm-context` redaction, private env/role). Remaining 11 (`Actor`, `System`, `Codec`, `Stored`, `RoleGuard`, `Records` [absent on disk], `SessionRound`, `WorkRun`, `Lung.Jnl`, `Lung.Http`, `Lung.Env`) → **private**. |
| **land-ledger** | 1 (33L) | **vendored** | `.land/tool/lean/LandLedger.lean` (from `vbm-land`). |
| **vbm-context** | 4 (207L) | **vendored** (`lib/vbm-context`) | Existing hub library. |
| **vbm-dispatcher** | 7 (1,379L) | **vendored** (`lib/vbm-dispatcher`) | Existing hub library. |
| **vbm-journal** | 20 (2,489L) | **vendored** (`lib/vbm-journal`) | Existing hub library. |
| **vbm-json** | 8 (1,175L) | **vendored** (`lib/vbm-json`) | Existing hub library. |
| **vbm-llm** | 13 (1,457L) | **vendored** (`lib/vbm-llm`) | Existing hub library. |
| **vbm-memory** | 9 (412L) | **vendored** (`lib/vbm-memory`) | Existing hub library. |
| **vbm-orchestrator** | 6 (558L) | **vendored** (`lib/vbm-orchestrator`) | Existing hub library. |
| **vbm-work** | 6 (418L) | **vendored** (`lib/vbm-work`) | Existing hub library. |

---

## 3. Target architecture

### 3.1 The `witt3rd/vbm` hub libraries (`lib/<name>/`) and `vbm-land`

Each library directory is an independent area of `witt3rd/vbm`, kept cohesive and few:

1. **`lib/vbm-simd`** *(existing)*: SIMD primitives.
2. **`lib/vbm-sort`** *(new, `incubating`)*: `SortCore` proved adapter over Lean core `List.mergeSort` (used by `vbm-schedule`, `vbm-scoreboard`, `vbm-dispatcher`).
3. **`lib/vbm-json`** *(existing)*: RFC 8259 parser/printer + generic lenient/required object readers (`JsonRead` from `HUB`).
4. **`lib/vbm-context`** *(existing)*: typed agent state, elision, excerpting (absorbing `LungSpec.Admission.intake`), and generic list redaction (`Redact` `K24`, `ReasoningText` `K07-h`, `Policy` `HUB`).
5. **`lib/vbm-journal`** *(existing)*: hash-chained, signed JSONL journal, torn-tail recovery (absorbing/deleting `K12`, `K16`, `K20`), single-writer `Fence` (`K07-b`), and `EvidenceConforms` (`SinkLaws` `K03.f`).
6. **`lib/vbm-memory`** *(existing)*: scoped append-only memory, recall, supersession, idempotent `retain` (`MemoryPort` `K04-c`), wire-neutral recall/ZDR laws (`MemoryWire` Part A `K07-i`), and cross-tenant scope trust (`Tenant` `K30`).
7. **`lib/vbm-llm`** *(existing)*: LLM wire contracts, SSE (`VbmLlm.Sse`, replacing `WireReply.events`), `ReportedUsage` (`K25`), exact `usage.cost` picodollars (`Money` `K08-b`), `CacheMark` helpers (`K06-b`), and call-breaker/cost-weight policy (`Policy` `HUB`).
8. **`lib/vbm-decision`** *(existing)*: typed decision-model truth tables (`Judge` `HUB`, `JudgeRun` `HUB`), `Permille` and `JudgeWire` (`K08-a`), and eventual home for `JudgeShadow`/`JudgeReport` (`K08-c`).
9. **`lib/vbm-work`** *(existing)*: shared work vocabulary (`Outcome`, `WorkItem` from `HUB`, `Mandate` `K21` if kept), `ReviewWire` (`K04-b`), and inbox `Addressing`/`Provenance`/`Delivery` (`K04-d`, `K07-e`, `K05-c`).
10. **`lib/vbm-dispatcher`** *(existing)*: host headroom, claim/lease/supervision, `Backlog` & `Pace` (`K01.f`), `Lanes` (`K18`), `Spawn` (`K29`), and `TickEvent` (`K31`).
11. **`lib/vbm-orchestrator`** *(existing)*: single-task cycle, pure preemptive-poll driver `OrchestrateDrive` (`K10-a`), and `Spend` (`K02.c`).
12. **`lib/vbm-scoreboard`** *(existing)*: metric floors, ratchet, history, `Health` (`K01.h`), and `"v": 1` wire formats (`ScoreboardFormat` `K28`).
13. **`lib/vbm-strategy`** *(new, decision 0059)*: goal trees, measures, `Charter` (`K01.g`), `Strategy`, and `Flow` (`K01.i`).
14. **`lib/vbm-schedule`** *(new, `incubating`)*: pure combinatorial scheduling & risk-ordering theory (`Parallel` `K22`, `RiskOrder` `K26`, `Schedule` `K27`).
15. **`lib/vbm-instructions`** *(new, `incubating`)*: workspace `AGENTS.md` path-chain stacking & `SKILL.md` frontmatter vetting (`K04-a`).
16. **`lib/vbm-oauth`** *(new, `incubating`)*: RFC 8628 OAuth device-code grant/poll state machine (`DeviceFlow`, `CopilotNetFlow` `K06-c`).
17. **`vbm-land`** *(separate repository)*: lander state machine (`Lander` `K17`), `Affects` (`K02.d`), `PathGuard` (`K05-d`), `ShellGlob`/`JailProtect` (`K11`), and `OrchestrateLanderRead`/`LanderSteps` (`K10-b`), alongside `LandLedger`.

### 3.2 Acyclic dependency order between hub libraries

```
Tier 0: Lean Init / Std
  ├── lib/vbm-simd
  ├── lib/vbm-sort (incubating)
  ├── lib/vbm-context
  ├── lib/vbm-journal
  ├── lib/vbm-memory
  └── lib/vbm-instructions (incubating)

Tier 1:
  ├── lib/vbm-json           ◀── lib/vbm-simd
  ├── lib/vbm-work
  ├── lib/vbm-scoreboard     ◀── lib/vbm-sort
  └── lib/vbm-schedule (inc) ◀── lib/vbm-sort

Tier 2:
  ├── lib/vbm-llm            ◀── lib/vbm-json
  ├── lib/vbm-oauth (inc)    ◀── lib/vbm-json
  ├── lib/vbm-dispatcher     ◀── lib/vbm-work, lib/vbm-sort
  └── lib/vbm-strategy       ◀── lib/vbm-scoreboard

Tier 3:
  ├── lib/vbm-decision       ◀── lib/vbm-llm, lib/vbm-json
  └── lib/vbm-orchestrator   ◀── lib/vbm-work, lib/vbm-decision
```
Every dependency points strictly downward (Tier 3 → Tier 2 → Tier 1 → Tier 0); zero cycles.

### 3.3 What remains in `lung` and its size in modules

Starting from **402 own modules** in `inventory.json` (plus 74 vendored):
- **Deleted (retired / duplicated / pure-Lean `*Check` / temp):** **~86 modules**
  - 34 pure-Lean `*Check` modules (`K01.c`: 1, `K02.g`: 32, `K03.c`: 1) + 4 legacy oracle checks (`K06-b/d`: 3, `K04-e`: 1 `RoleCheck`) + 2 `K12`/`K16` checks (`JournalOpenCheck`, `SignCheck`) + `Lung.Basic` (`K13`) + `JailGolden` grid (`K09-d`)
  - 27 retired chief/steward/dead-sketch modules in `K05` (`K05-a/b/c`, `InPlace`) + 5 in `K09-b` (`Wake`, `Basic`, `Asks`, `MemberPlan`, `OffGate`) + `RoleQueue` (`K04-e`) + `MeshMigration` (`K04-d`)
  - 7 duplicated specs (`K01.h` `Health`, `K07-a` `Admission`, `K12` `JournalOpen`/`JnlRead`, `K16` `JournalSig`, `K20` `LogFile`, `HUB` `Judge`) + 2 temporary adapters (`K10-g` `OrchestrateTaskAgent*`)
- **Moved to `witt3rd/vbm` (`lib/*`) or `vbm-land`:** **~35–42 modules** (the upstreamed and new-library specs listed in §2 and §3.1).
- **Remains private in `lung`:** **~275–280 own modules** (down from 402; ~30% reduction in module count, and elimination of all generic/duplicated spec mass):
  - **12 product binaries** (`lung-agent`, `lung-serve`, `lung-dispatch`, `lung-queue`, `lung-work`, `lung-orchestrate`, `lung-telemetry`, `lung-judge-report`, `lung-footprint`, `lung-sim`, `skeleton`, `lung-protected`, plus `lung-check` gate runner)
  - **Host profiles, env/CLI decoders, and I/O port bindings** (`Lung.Http`, `Lung.Jnl`, `Lung.Env`, `Lung.Sign`, `Lung.Clock`, `Lung.Durable`, `Lung.Llm`, `Lung.Copilot*`, `Lung.Python`, `Lung.Instances`, `Lung.Memory`, `Lung.SinkClickHouse`, `Lung.Dispatch*`, `Lung.Pool*`, `Lung.Orchestrate*`, `Lung.Work*`)
  - **Product-specific state machines & proof ledger** (`Actor`, `System`, `Codec`, `Stored`, `RoleGuard`, `SessionRound`, `Agent*`, `Persist`, `Host*`, `Verifier*`, `WorkRun`, `Work*`, `Telemetry*`, `FlightRecord`, `Route*`, `Spend*`, `Ledger`, `ReasoningTier`)
  - **~45 retained process/filesystem boundary `*Check` suites** (9 in `K01`, 9 in `K02`, 10 in `K03`, 2 in `K04`, 1 in `K06`, 1 in `K08`, 7 in `K10`, 2 in `K11`, etc.).

---

## 4. What would be deleted from `lung`

1. **Redundant pure-Lean `*Check` modules (38+ modules):** 32 in `K02.g` (`AsksCheck`–`WireErrorCheck`), `PoolRowsCheck` (`K01.c`), `WorkPlanCheck` (`K03.c`), `RoleCheck` (`K04-e`), `PreambleCheck` (`K05-b`), `SubstrateCheck`/`WireReplyCheck`/`FinishCheck`/`InterpPlanCheck` (`K06`), `JournalOpenCheck`/`SignCheck` (`K12`/`K16`), plus `JailGolden`'s 9,720-config pure-Lean grid (`K09-d`). Move any needed edge-case pins to `example`/`decide` witnesses in `spec/`.
2. **Retired chief/steward & dead sketches (33 modules):** 27 in `K05` (6 already gone on disk + 17 `K05-b` + `CallGuard` + `Continuation`/`Speculation`/`Validator`/`Watchdog`), 5 in `K09-b` (`Wake` already gone + `Basic`/`Asks`/`MemberPlan`/`OffGate`), `RoleQueue` (`K04-e`), `MeshMigration` (`K04-d`).
3. **Duplicates of core/`Std` or `vbm-*` libraries (9 modules / definitions):** `Metrics.Ratio` (`K01.k`, use `Rat`), `InPlace` (`K05-d`, use `List`), `WireReply.events` (`K06-b`, use `VbmLlm.Sse`), `Health` duplicated types (`K01.h`), `Admission.intake` (`K07-a`, use `VbmContext.Excerpt`), `JournalOpen` & `JnlRead` (`K12`), `JournalSig` (`K16`), `LogFile` (`K20`), `Judge` (`HUB`).
4. **Build smoke & temporary adapters (3 modules):** `Lung.Basic` (`K13`, on `LungSpec` umbrella removal), `Lung.OrchestrateTaskAgent` & `Lung.OrchestrateTaskAgentCheck` (`K10-g`, on `scripts/task` retirement).
5. **Deleted from `lung` upon upstreaming to `witt3rd/vbm` / `vbm-land` (~35–42 modules):** all modules moved to `lib/vbm-*` and `vbm-land` in §3.1.

---

## 5. Resulting areas and remaining overlap

- **Hub areas (`witt3rd/vbm`):** Each of the 16 `lib/<name>/` directories in §3.1 is its own area; cross-area overlap is strictly its declared dependency edges in §3.2.
- **`lung` internal areas (8 areas, replacing the tangled `K01`–`K10` + `HUB` graph):**
  1. **`agent-core`** (`Actor`, `System`, `Codec`, `Stored`, `Agent*`, `Turn`, `Persist`, `Host*`, `Verifier*`, `Cli*`, `Interp`, `ModelCall`, `Store`, `Jail`, `Python`, `Instances*`, `Off`, `Footprint`, `Runtime`, `Sim`): owns `lung-agent`, `lung-footprint`, `lung-sim`.
  2. **`agent-memory-instructions`** (`MemoryRun/Retain/Tools/Wiring`, `MemoryPlan/Block`, `Lung.Memory*`, `Lung.Instructions*`): owns `lung-agent` memory/instruction ports.
  3. **`provider-limits`** (`Wire*`, `ChatRequest`, `Native`, `Llm`, `Copilot*`, `Breaker*`, `RunLimits`, `Limits`, `Clock`, `Durable`, `Http`, `Jnl`, `Sign`, `Env`): owns provider transport, OAuth binding, and safety limits.
  4. **`judge-route-spend`** (`OrchJudge`, `Judge*`, `Route*`, `ClaimPlan`, `PoolSession`, `Spend*`, `OrchestrateJudge*`, `JudgeReportMain/Exe`): owns `lung-judge-report` and `lung-agent route`.
  5. **`dispatch-serve`** (`Dispatch*`, `Pool*`, `Queue*`, `Serve*`, `Reattach`, `Requeue`, `ScopeSweep`, `Fleet*`, `StewardPlan`, `BlockDigest`, `HealthReport/Run`, `Identity`, `AddressedRows`, `LaunchRoute`, `Send*`, `Deployment`): owns `lung-dispatch`, `lung-queue`, `lung-serve`.
  6. **`work-launch`** (`Work*`, `RepoUrl`, `MemoryBanks`, `RunFailedCause`, `JournalDrive`): owns `lung-work`.
  7. **`telemetry`** (`Telemetry*`, `FlightRecord`, `SinkClickHouse`, `CallNumbers`, `CallTotals`, `Reasoning*`, `JournalEvents`, `ChatTrace`): owns `lung-telemetry`.
  8. **`orchestrate`** (`Orchestrate*`, `AgentEnd`, `LanderSteps`): owns `lung-orchestrate` (leaf area with no reverse imports once `CallTotals` lives in `telemetry` and `OrchJudge` in `judge-route-spend`).
  *(Plus `lung-protected` if kept private rather than moved to `vbm-land`, and `Ledger` as a leaf referencing cited specs.)*
- **Remaining overlap (and how to contain it):**
  1. **Common core hubs (`Actor`, `System`, `Codec`, `Stored`, `Policy`, `Env`, `Http`, `Jnl`):** 8 private modules remain shared across `agent-core` and downstream areas; splitting `Policy` (already done in §2) and dropping the `LungSpec` umbrella (decision 0067) cuts declared closures from 317–455 down to effective closures.
  2. **`Lung.Registry` (94 imports in `K02`):** Splitting `Lung.Registry` per area (`agent-core`, `dispatch-serve`, `work-launch`, `orchestrate`, `telemetry`) eliminates the single largest test-selection bottleneck.
  3. **Test selector (`scripts/select-tests.py`):** Fixing the 7 unresolved vendored module prefixes (`LandLedger`, `VbmDispatcherWire`, `VbmOrchestratorWire`, `VbmMemoryProofs`, `VbmJournalProofs.Witness`, `VbmWorkProofs.*`) and decoupling `test_*.sh` from `lung-agent` where another binary is tested stops every Lean edit from selecting all 38 tests.

---

## 6. What could not be decided (for the owner)

1. **Verify against `witt3rd/vbm/registry` and `guidelines/*.md`:** `gh` was unauthenticated in this sandbox. Confirm which of the proposed directories (`vbm-scoreboard`, `vbm-strategy`, `vbm-decision`, `vbm-schedule`, `vbm-sort`, `vbm-instructions`, `vbm-oauth`) already exist in `witt3rd/vbm` or should be merged (e.g. `vbm-schedule` into `vbm-strategy` vs separate).
2. **Schedule the `K05` / `K09-b` retirement refactor (decision 0049):** Confirm deleting the remaining 18+5 chief/steward/dead-sketch modules by refactoring the downstream proofs in `Cli`, `Records`, `RoleGuard`, and `Outcome`.
3. **Confirm pure-Lean `*Check` deletion (`K02.g`, 32+ modules):** Confirm that `example`/`decide` witnesses in `spec/` replace the `Legacy` parity checks (`CallsCheck`, `AsksCheck`, `RefusalCheck`, etc.) with zero `impl/` test modules for pure Lean.
4. **`vbm-land` Lean hosting:** Confirm that `vbm-land` (separate repo) will host `ShellGlob`, `JailProtect`, `Lander`, `Affects`, `PathGuard`, and `OrchestrateLanderRead`/`LanderSteps` directly (as it already hosts `LandLedger`).
5. **Incubating vs immediate hub extraction:** Confirm whether `lib/vbm-instructions`, `lib/vbm-oauth`, `lib/vbm-schedule`, `lib/vbm-sort`, `Turn`, `Deployment` validator, and `Ring` stay `incubating` in `lung` or move to `witt3rd/vbm/lib/*` immediately.
