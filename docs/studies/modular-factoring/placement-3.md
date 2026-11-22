# Modular factoring, study 2 of 3 (part 3: clusters K07, K08, K09, and K10): placement and target architecture

Scope: **only** clusters `K07`, `K08`, `K09`, and `K10` of `docs/studies/modular-factoring/inventory.json` (4 clusters, 106 modules, 25,427 lines). Placement of `K01`–`K06` and `K11`–`K41` is in parts 1, 2, and 4; the full-repo synthesis is left to the last part.

**Source state and unread external inputs.**
- `docs/plan/70-components.md` does not exist in this checkout.
- `gh` is unauthenticated in this sandbox (`gh auth` exit 4), so `witt3rd/vbm/contents/guidelines/{library-design,code-placement,factor-for-disjointness}.md` and `witt3rd/vbm/contents/registry` could not be fetched directly.
- All local evidence was read: `AGENTS.md`, `docs/decisions/0062-core-first-general-then-specific.md`, `0063-cohesive-family-and-the-placement-battery.md`, `0067-disjoint-by-design.md`, `docs/studies/modular-factoring/{README.md,inventory.json}`, `vendor/*/README.md` and module listings, `docs/studies/modular-factoring/placement-{1,2,4}.md` (for consistency and format alignment), and the headers/imports of every module in `K07`–`K10`.

**Owner's structural frame (2026-11-22).**
- The `vbm-*` libraries live as directories `lib/<name>/` in one public hub repository (`witt3rd/vbm`), each validated as its own area (overlap = declared in-repo dependency).
- Products (`lung` and the owner's others) stay separate private repositories; `vbm-land` stays its own repository.
- A "new library" means a new directory `lib/<name>/` in `witt3rd/vbm`; a generic feature grown by `lung` is added to the appropriate `lib/<name>/` directory in the hub.
- Cohesive family: prefer few libraries; merging into an existing library beats creating a new one. No test for what Lean has already proved (a test exists only at a process or filesystem boundary). Nothing is added without deleting something.

---

## 1. Placement table (clusters K07, K08, K09, and K10)

Every cluster is broken into its cohesive module slices so each distinct concept gets an exact verdict against the three `AGENTS.md` questions: **(a) core/Std**, **(b) general `vbm-*` (`exists-and-duplicated` | `upstream` | `new library lib/<name>` | `incubating`)**, or **(c) `private` to `lung`** (plus **`delete`** for retired/redundant code).

### 1.1 Cluster K07 (`LungSpec.Persist` anchor — 29 modules, 7,765 lines, 8 unwired)

| Slice | Modules | Verdict | Evidence & rationale |
|---|---|---|---|
| **K07-a** Admission & paging | `LungSpec.Admission`, `Lung.Admission` (2) | `exists-and-duplicated` / `upstream` (`lib/vbm-context`) + `private` (`Lung.Admission`) | `LungSpec.Admission.intake` (head+tail excerpt under a cap, `admit_idempotent`) duplicates `VbmContext.Excerpt` (`vendor/vbm-context`). Upstream generic `page` (`[off, off+lim)`) to `lib/vbm-context` if needed and delete `LungSpec.Admission`. `Lung.Admission` stays **private** as the thin presentation wrapper adding `lung`'s recall-handle wording. |
| **K07-b** Journal fencing | `LungSpec.Fence` (1) | `upstream` (`lib/vbm-journal`) | `Place.acquire`/`release` and `one_writer` model exclusive single-writer journal locking (`flock`); `vbm-journal` already owns the fenced journal and its lock shims, so this extends `lib/vbm-journal` without a new library. |
| **K07-c** Persistence & rebuild | `LungSpec.Persist`, `LungSpec.Rebuild` (2) | `private` | Stated over `LungSpec.Turn.SEvent`, `LungSpec.Codec.Entry`, and `LungSpec.Limits` — `lung-agent`'s own journal replay and `LogPort` binding. |
| **K07-d** Host loop, inbox intake, & recovery plan | `LungSpec.Host`, `LungSpec.HostDrive`, `LungSpec.InboxIntake`, `LungSpec.InterpPlan`, `LungSpec.RecoverPlan` (5) | `private` | Pure decision specs for `lung-agent`'s interpreter loop (`SEvent`, `Agent`, `Limits`, `--recover` CLI plan). |
| **K07-e** Stamped inbox provenance | `LungSpec.Provenance` (1) | `upstream` (`lib/vbm-work`) or `incubating` | `Stamped` header/payload envelope (`Kind`, `Provenance`, `decode_encode`, `provenance_ignores_payload`) has no `lung`-specific vocabulary; extends `lib/vbm-work` alongside inbox `Addressing` (`K04-d`), or stays `incubating` until a second product adopts stamped file inboxes. |
| **K07-f** Agent machine laws & reply/steer | `LungSpec.Laws`, `LungSpec.Liveness`, `LungSpec.Session`, `LungSpec.OutcomeEnd`, `LungSpec.Reply`, `LungSpec.EditSteer` (6) | `private` | Proofs and step specs over `LungSpec.Agent`, budget/grace termination, hibernation fold (`wake_is_fold`), `finish` tool ending, and the `LUNG_EDIT_STEER` experiment. |
| **K07-g** Finish gate (verifier) | `LungSpec.Verifier`, `LungSpec.FinishCheck`, `LungSpec.VerifierRead`, `Lung.Verifier` (4) | `private` | `lung-agent`'s finish-gate refusal loop and its git/jail/member verifier port. |
| **K07-h** Per-call numbers, reasoning log, & trace projections | `LungSpec.CallNumbers`, `LungSpec.ReasoningText`, `LungSpec.ReasoningLog`, `LungSpec.JournalEvents`, `LungSpec.ChatTrace` (5) | `private` (use `lib/vbm-context` for redaction) | All five decode/project `lung`'s own journal `Entry` records, `TelemetryEvent`, and chat streams. `ReasoningText.clean` (`redactWords`) overlaps `LungSpec.Redact` (`K24`, placed in `lib/vbm-context` in part 4) and should call `lib/vbm-context`'s redaction primitive with `Policy.secretWord` as private data. |
| **K07-i** Remote memory wire & plan | `LungSpec.MemoryWire`, `LungSpec.MemoryPlan`, `LungSpec.MemoryBlock` (3) | `upstream` (`lib/vbm-memory`, Part A) + `private` (Part B, `MemoryPlan`, `MemoryBlock`) | `MemoryWire` Part A (wire-neutral `Record`, `Reason`, `Outcome`, `checkScope`, `retainBySource`, ZDR `settle`) is explicitly factored for `lib/vbm-memory` (M2). Part B (`lung-memory/1` JSON codec), `MemoryPlan`, and `MemoryBlock` bind `lung`'s `Agent` and `Admission`. |

### 1.2 Cluster K08 (`LungSpec.JudgeShadow` anchor — 27 modules, 9,119 lines, 1 check-only, 2 unwired)

| Slice | Modules | Verdict | Evidence & rationale |
|---|---|---|---|
| **K08-a** Decision-model wire & permille rule | `LungSpec.Permille`, `LungSpec.JudgeWire` (2) | `upstream` (`lib/vbm-decision`) | `Permille` (exact integer `JsonNumber` to `0..1000` permille) and `JudgeWire` (`noul`/`choice`/`score` request/reply wire contract) contain zero `lung` vocabulary; `lib/vbm-decision` owns typed decision-model contracts, so upstreaming both avoids a second library and lets `lung` delete them. |
| **K08-b** Provider cost in picodollars | `LungSpec.Money` (1) | `upstream` (`lib/vbm-llm`) | Exact integer conversion of `usage.cost` JSON numbers (`LeanJson.Value`) into `Nat` picodollars (ceiling sub-picodollar to 1, `none` on absent/negative). `vbm-llm` already owns provider `usage.cost` extraction, so `Money` belongs in `lib/vbm-llm` rather than a micro-library. |
| **K08-c** Shadow judge & promotion report | `LungSpec.JudgeShadow`, `LungSpec.JudgeReport` (2) | `incubating` (`candidate vbm-decision`) | Shadow decision-model recording and `wouldDecide` promotion tallying are general in principle (decision 0026/0062), but currently coupled to `VbmOrchestrator` and `judgments.jsonl`; keep `incubating` until a second consumer adopts shadow-judge trails, then extract core tallying to `lib/vbm-decision`. |
| **K08-d** Orchestrator judge port & binary | `LungSpec.OrchJudge`, `LungSpec.JudgeSteps`, `LungSpec.JudgeRound`, `LungSpec.JudgeRead`, `Lung.OrchestrateJudge`, `Lung.OrchestrateJudgeCheck`, `Lung.JudgeReportMain`, `Lung.JudgeReportExe` (8) | `private` | `lung`'s orchestrator progress question (`converging`), `LUNG_JUDGE_*` env config, HTTP port, its mock-HTTP boundary suite (`OrchestrateJudgeCheck`, **keep**), and the `lung-judge-report` binary. |
| **K08-e** Claim-time router & pool switches | `LungSpec.Route`, `LungSpec.RouteQuestions`, `LungSpec.RouteRun`, `LungSpec.RouteRead`, `Lung.Route`, `LungSpec.ClaimPlan`, `LungSpec.PoolSession` (7) | `private` | `lung`'s host profile registry (`fast`/`everyday`/`frontier`), `LUNG_HOST_PROFILE`, `lung-agent route`, and `pool/claim` profile switches (`route`, `sessions`). |
| **K08-f** Spend checkpoint | `LungSpec.SpendCall`, `LungSpec.SpendQuestions`, `LungSpec.SpendRead`, `LungSpec.SpendRun` (4) | `private` | Binds `LUNG_SPEND=1`, `LUNG_ALLOWANCE_USD`, `LUNG_FUSE_USD`, `LUNG_PRICE_*`, and `LungSpec.Stored` message formatting for `lung`'s checkpoint flow. |
| **K08-g** `lung-agent` CLI & questions | `LungSpec.Cli`, `LungSpec.CliPlan`, `LungSpec.Questions` (3) | `private` | `lung-agent` verb grammar, 14-arm command plan, and finish-check questions. |

### 1.3 Cluster K09 (`LungSpec.Agent` anchor — 25 modules, 5,592 lines, 1 check-only, 7 unwired)

| Slice | Modules | Verdict | Evidence & rationale |
|---|---|---|---|
| **K09-a** Bounded ring buffer | `LungSpec.Ring` (1) | `incubating` | Fixed-capacity `Array α` FIFO ring importing `Init` only; general across any bare-metal Lean/C23 queue, but a single data structure does not justify a new hub directory under decision 0063 ("do not extract a library for three functions") until a second repo needs it. |
| **K09-b** Retired / placeholder specs | `LungSpec.Wake`, `LungSpec.Basic`, `LungSpec.Asks`, `LungSpec.MemberPlan`, `LungSpec.OffGate` (5) | `delete` | `LungSpec.Wake` is already deleted on disk (absent from `spec/`); `Basic` is a `Placeholder : Prop := True` stub; `Asks` (`LUNG_LEDGER` for the retired chief), `MemberPlan` (extracted from retired `ChiefPlan`), and `OffGate` (`chiefGate`/`fleetGate`) are dead weight after decision 0049 retired chief/steward. |
| **K09-c** Core agent loop & design specs | `LungSpec.Agent`, `LungSpec.AgentCore`, `LungSpec.Handoff`, `LungSpec.Context`, `LungSpec.Journal`, `LungSpec.Live`, `LungSpec.Provider`, `LungSpec.Recovery`, `LungSpec.Supervisor`, `LungSpec.Ingress` (10) | `private` | `lung-agent`'s budget-bounded loop, self-handoff, `VbmContext.elide` adapter (`Context`), and standing design specs. |
| **K09-d** Python bubblewrap jail & guest | `LungSpec.Jail`, `LungSpec.PyStrike`, `Lung.Python`, `Lung.JailGolden` (4) | `private` + `delete` (`JailGolden` grid) | `Jail` (`bwrap` policy/argv proofs), `PyStrike` (guest JSON protocol + `gitCommonDir`), and `Lung.Python` (bwrap executor) are specific to `lung`'s Python tool. In `Lung.JailGolden`, keep at most the 3 literal `bwrap` argv vectors as a boundary pin; delete the 9,720-config `legacyArgs` comparison (pure Lean equivalence belongs in `LungSpec.Jail` theorems, owner's point 3). |
| **K09-e** Instance index, heartbeat, & off switch | `LungSpec.Instances`, `LungSpec.InstancesRead`, `Lung.Instances`, `LungSpec.Heartbeat`, `LungSpec.Off` (5) | `private` | `$LUNG_HOME/instances/`, `$LUNG_HOME/queue.off`, `LUNG_QUEUE=off`, and `lung-agent ls`/`stop`/`stop-all`/`watch`. |

### 1.4 Cluster K10 (`Lung.OrchestrateWorkspaceCheck` anchor — 25 modules, 2,951 lines, 8 check-only, 0 unwired)

| Slice | Modules | Verdict | Evidence & rationale |
|---|---|---|---|
| **K10-a** Orchestrator interpreter loop | `LungSpec.OrchestrateDrive` (1) | `upstream` (`lib/vbm-orchestrator`) | Pure single-action + preemptive-world-poll driver (`next`, `afterCall`, `needsWorld`) over `VbmOrchestrator.step` with zero `lung` vocabulary; any `vbm-orchestrator` consumer needs this loop, so it belongs in `lib/vbm-orchestrator`. |
| **K10-b** Lander port spec | `LungSpec.OrchestrateLanderRead`, `LungSpec.LanderSteps` (2) | `upstream` (`vbm-land`) or `incubating` | Typed JSON summary decoder and `VbmOrchestrator` event mapping for `land-direct --validate` / `--push`; generic to any repo pairing `vbm-orchestrator` with `vbm-land`. |
| **K10-c** Orchestrator binary & conformance | `LungSpec.OrchestrateMainRead`, `Lung.Orchestrate`, `Lung.OrchestrateMain`, `Lung.OrchestrateExe`, `Lung.OrchestrateCheck`, `Lung.OrchestrateMainCheck` (6) | `private` | `lung-orchestrate` binary, its run-spec JSON, the `vbm-orchestrator` vector conformance suite (`OrchestrateCheck`, **keep**), and the entry-point boundary check (`OrchestrateMainCheck`, **keep**). |
| **K10-d** Git-worktree workspace port | `LungSpec.OrchestrateWorkspacePlan`, `Lung.OrchestrateWorkspace`, `Lung.OrchestrateWorkspaceCheck` (3) | `private` (or `incubating`) | `agent/<id>` worktree layout, `prebuild`, `change.patch` teardown, and real-`git` boundary suite (**keep**). |
| **K10-e** Lander process port | `Lung.OrchestrateLander`, `Lung.OrchestrateLanderCheck` (2) | `private` | Process wrapper around `land-direct` and its fake-lander boundary suite (**keep**). |
| **K10-f** Agent, commit, & journal-end ports | `LungSpec.AgentEnd`, `LungSpec.OrchestrateAgentRead`, `LungSpec.CallTotals`, `Lung.OrchestrateAgent`, `Lung.OrchestrateCommit`, `Lung.OrchestrateEnd`, `Lung.OrchestrateAgentCheck`, `Lung.OrchestrateCommitCheck`, `Lung.OrchestrateEndCheck` (9) | `private` | Binds `lung-agent`, `Lung.Jnl`, `CallNumbers` (`CallTotals` for `lung-agent usage`), and `git commit`; all three `*Check` suites exercise real `git` or `Lung.Jnl` files (**keep**). |
| **K10-g** Temporary `scripts/task` adapter | `Lung.OrchestrateTaskAgent`, `Lung.OrchestrateTaskAgentCheck` (2) | `delete` (once replaced) | Explicitly marked `TEMPORARY(until: ... Lung.OrchestrateAgent launches the agent itself)`; delete both once `scripts/task` is retired. |

---

## 2. Target architecture (for K07–K10; to be merged in synthesis)

### 2.1 Hub libraries (`witt3rd/vbm/lib/<name>/`) receiving code from K07–K10

No new hub library directory is required by `K07`–`K10`; every general slice merges cleanly into an existing library:

1. **`lib/vbm-context`** *(existing)*: owns excerpting/elision (absorbing/deleting `LungSpec.Admission`, optionally adding generic `page`) and generic redaction (used by `LungSpec.ReasoningText`).
2. **`lib/vbm-journal`** *(existing)*: owns hash-chained journal + single-writer `Place` lock model (`LungSpec.Fence` from `K07-b`).
3. **`lib/vbm-memory`** *(existing)*: owns scoped memory + wire-neutral recall/scope/ZDR/retain laws (`LungSpec.MemoryWire` Part A from `K07-i`).
4. **`lib/vbm-work`** *(existing)*: owns shared work vocabulary + candidate stamped inbox envelope (`LungSpec.Provenance` from `K07-e`).
5. **`lib/vbm-llm`** *(existing)*: owns LLM wire contracts + exact provider-reported `usage.cost` picodollar parsing (`LungSpec.Money` from `K08-b`).
6. **`lib/vbm-decision`** *(existing)*: owns typed decision-model truth tables + `Permille` + `JudgeWire` (`K08-a`), and is the eventual target for `JudgeShadow`/`JudgeReport` (`K08-c`, currently `incubating`).
7. **`lib/vbm-orchestrator`** *(existing)*: owns single-task cycle + pure preemptive-poll driver `OrchestrateDrive` (`K10-a`).
8. **`vbm-land`** *(separate repo)*: candidate owner of `OrchestrateLanderRead` + `LanderSteps` (`K10-b`) as its `vbm-orchestrator` port adapter.

### 2.2 Acyclic dependency order (from K07–K10)

```
Lean Init / Std
  ├── lib/vbm-simd ──► lib/vbm-json ──► lib/vbm-llm (with Money)
  │                         └──────────► lib/vbm-decision (with Permille, JudgeWire)
  ├── lib/vbm-context (with Admission/page, Redact)
  ├── lib/vbm-journal (with Fence)
  ├── lib/vbm-memory  (with MemoryWire Part A)
  └── lib/vbm-work    (with Provenance) ──► lib/vbm-orchestrator (with OrchestrateDrive)
```
*(Acyclic; dependencies point strictly downward per decision 0063 §6.)*

### 2.3 What remains in `lung` (from K07–K10)

From the 106 modules in `K07`–`K10`:
- **Already deleted on disk (1 module):** `LungSpec.Wake` (`K09-b`).
- **Deleted as retired / duplicated / temporary / redundant check (9+ modules):** `LungSpec.Admission`, `LungSpec.Basic`, `LungSpec.Asks`, `LungSpec.MemberPlan`, `LungSpec.OffGate`, `Lung.JailGolden` (`legacyArgs` grid), `Lung.OrchestrateTaskAgent`, `Lung.OrchestrateTaskAgentCheck` (upon retirement of `scripts/task`), plus upstreamed spec modules once deleted locally.
- **Upstreamed to hub / `vbm-land` (7–10 modules):** `Fence`, `Provenance`, `MemoryWire` (Part A), `Permille`, `JudgeWire`, `Money`, `OrchestrateDrive`, `OrchestrateLanderRead`, `LanderSteps` (+ `page` from `Admission`).
- **Remains private in `lung` (~84 modules, across 4 areas):**
  1. **`agent-core` (`K07` + `K09`, ~38 modules):** `Agent`, `AgentCore`, `Handoff`, `Context`, `Turn`/machine laws (`Laws`, `Liveness`, `Session`, `OutcomeEnd`, `Reply`, `EditSteer`), `Persist`, `Rebuild`, `Host`, `HostDrive`, `InboxIntake`, `InterpPlan`, `RecoverPlan`, `Verifier*`, `Cli*`, `Questions`, `Ring` (`incubating`), `Instances*`, `Heartbeat`, `Off`, `Jail`, `PyStrike`, `Lung.Python`, `Lung.Admission`, `Lung.Verifier`, `Lung.Instances`, plus standing designs (`Journal`, `Live`, `Provider`, `Recovery`, `Supervisor`, `Ingress`).
  2. **`agent-telemetry-memory` (`K07`, ~8 modules):** `CallNumbers`, `CallTotals`, `ReasoningText`, `ReasoningLog`, `JournalEvents`, `ChatTrace`, `MemoryWire` (Part B), `MemoryPlan`, `MemoryBlock`.
  3. **`judge-route-spend` (`K08`, ~19 modules):** `OrchJudge`, `JudgeSteps`, `JudgeRound`, `JudgeRead`, `JudgeShadow`/`JudgeReport` (`incubating`), `OrchestrateJudge`, `OrchestrateJudgeCheck`, `JudgeReportMain`/`Exe`, `Route*`, `ClaimPlan`, `PoolSession`, `Spend*`.
  4. **`orchestrate` (`K10`, ~19 modules):** `OrchestrateMainRead`, `OrchestrateWorkspacePlan`, `AgentEnd`, `OrchestrateAgentRead`, `Orchestrate`, `OrchestrateMain`, `OrchestrateExe`, `OrchestrateWorkspace`, `OrchestrateLander`, `OrchestrateAgent`, `OrchestrateCommit`, `OrchestrateEnd`, and the 7 retained boundary/conformance `*Check` suites.

### 2.4 Deletions from `lung` (nothing added without deleting something)

- **Already gone from disk (1):** `LungSpec.Wake`.
- **Dead / placeholder / retired chief-steward specs (4):** `LungSpec.Basic`, `LungSpec.Asks`, `LungSpec.MemberPlan`, `LungSpec.OffGate`.
- **Duplicated by hub (1+):** `LungSpec.Admission.intake` (duplicated by `VbmContext.Excerpt`), `ReasoningText.clean` word-list loop (duplicated by `lib/vbm-context` redaction).
- **Redundant pure-Lean test (1):** `Lung.JailGolden`'s 9,720-config `legacyArgs` comparison (keep at most the 3 literal `bwrap` argv pins; move equivalence properties to `LungSpec.Jail` theorems).
- **Temporary adapter (2, once `scripts/task` is retired):** `Lung.OrchestrateTaskAgent`, `Lung.OrchestrateTaskAgentCheck`.
- **Deleted upon upstreaming to `witt3rd/vbm` / `vbm-land` (7–10):** `LungSpec.Fence`, `LungSpec.Provenance`, `LungSpec.MemoryWire` (Part A), `LungSpec.Permille`, `LungSpec.JudgeWire`, `LungSpec.Money`, `LungSpec.OrchestrateDrive`, `LungSpec.OrchestrateLanderRead`, `LungSpec.LanderSteps`.

### 2.5 Areas that result (for K07–K10)

- **Hub areas (`witt3rd/vbm/lib/<name>/`):** `vbm-context`, `vbm-journal`, `vbm-memory`, `vbm-work`, `vbm-llm`, `vbm-decision`, `vbm-orchestrator` — each an independent area whose only cross-area overlap is declared in-repo dependency.
- **`lung` private areas:**
  - `agent-core` (`lung-agent` state machine, jail, instances, verifier, CLI)
  - `agent-telemetry-memory` (journal projections, reasoning log, memory wiring)
  - `judge-route-spend` (`lung-judge-report`, `lung-agent route`, spend checkpoints, orchestrator judge port)
  - `orchestrate` (`lung-orchestrate` binary, workspace/lander/agent/commit/end ports, and their 7 boundary `*Check` suites)
- **Remaining overlap:** `K08`'s `CallTotals` (`K10`) / `CallNumbers` (`K07`) and `K08`'s `OrchJudge` (`K08`) are the only cross-area bridges into `orchestrate`; keeping `CallNumbers`/`CallTotals` in `agent-telemetry-memory` and `OrchJudge` in `judge-route-spend` makes `orchestrate` a clean leaf area with no reverse imports.

---

## 3. Open questions for the owner

1. **Hub registry verification (`witt3rd/vbm`):** Because `gh` is unauthenticated in this sandbox, verify against `witt3rd/vbm/registry` and `guidelines/{library-design,code-placement,factor-for-disjointness}.md`:
   - Confirm that `lib/vbm-decision` is the intended home for `Permille` and `JudgeWire` (and later `JudgeShadow`/`JudgeReport`), and that `lib/vbm-llm` should absorb `Money` (exact picodollar parsing of `usage.cost`).
   - Confirm whether `OrchestrateLanderRead` + `LanderSteps` belong in `vbm-land` (as its `vbm-orchestrator` adapter) or in `lib/vbm-orchestrator`.
   - Confirm whether `LungSpec.Provenance` (`Stamped` envelope) belongs in `lib/vbm-work` or stays `incubating` in `lung`.
2. **Retirement of `K09-b` unwired/chief-era specs:** Confirm deletion of `LungSpec.Asks`, `LungSpec.MemberPlan`, `LungSpec.OffGate`, and `LungSpec.Basic`, and disposition of the 6 standing-design modules in `K09-c` (`Journal`, `Live`, `Provider`, `Recovery`, `Supervisor`, `Ingress`).
