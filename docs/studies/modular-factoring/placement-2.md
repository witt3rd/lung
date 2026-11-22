# Modular factoring, study 2 of 3 (part 2: clusters K04, K05, and K06): placement and target architecture

Scope: **only** clusters `K04`, `K05`, and `K06` of `docs/studies/modular-factoring/inventory.json` (3 clusters, 101 modules, 19,758 lines). Placement of the remaining clusters is in the other parts; the synthesis is left to the last part.

**Source state and unread external inputs.**
- `docs/plan/70-components.md` does not exist in this checkout.
- `gh` is unauthenticated in this sandbox (`gh auth` exit 4), so `witt3rd/vbm/contents/guidelines/{library-design,code-placement,factor-for-disjointness}.md` and `witt3rd/vbm/contents/registry` could not be fetched directly.
- All local evidence was read: `AGENTS.md`, `docs/decisions/0049-retire-the-chief-and-the-steward.md`, `0062-core-first-general-then-specific.md`, `0063-cohesive-family-and-the-placement-battery.md`, `0067-disjoint-by-design.md`, `docs/studies/modular-factoring/{README.md,inventory.json}`, `vendor/*/README.md` and module listings, `docs/studies/modular-factoring/placement-4.md` (for format alignment), and the headers/imports of every module in `K04`–`K06`.

**Owner's structural frame (2026-11-22).**
- The `vbm-*` libraries live as directories `lib/<name>/` in one public hub repository (`witt3rd/vbm`), each validated as its own area (overlap = declared in-repo dependency).
- Products (`lung` and the owner's others) stay separate private repositories; `vbm-land` stays its own repository.
- A "new library" means a new `lib/<name>/` directory in the hub (not a new repository); extending an existing library means adding to its `lib/<name>/` directory in the hub.
- Nothing is added without deleting something; tests exist only at process boundaries, never for proved decisions.

**Methodological note on `K05`.**
- Six modules listed in `inventory.json` for `K05` (`LungSpec.ChiefEntry`, `LungSpec.ChiefPlan`, `LungSpec.ChiefSettle`, `LungSpec.ChiefShow`, `LungSpec.Projection`, `LungSpec.Say`) are 0-line entries in `inventory.json` and no longer exist on disk at the current HEAD (already deleted in the post-0049 cleanup). They are accounted for in the placement table as already deleted / retired.

---

## 1. Placement table (clusters K04, K05, and K06)

Verdict vocabulary:
- `exists-and-duplicated`: already exists in a `vbm-*` library (or Lean core / `Std`); delete the lung duplicate.
- `upstream`: general, fits an existing `lib/<name>/` directory in the hub without breaking its one-sentence purpose; move to that library and delete from lung.
- `new library lib/<name>`: general, fits no existing library's one-sentence purpose, has a second consumer (or mark `incubating` until one exists).
- `private`: specific to lung's host profile, CLI wiring, binaries, or product glue (including `retire/delete` where decision 0049 already retired the feature).

### 1.1 Cluster K04 (`Lung.Instructions` anchor — 36 modules, 7,891 lines, 5 unwired)

| Cluster / Slice | Modules | Verdict | Evidence & 3-question justification (core / family / private) |
|---|---|---|---|
| **K04-a: Instructions & skills discovery** | `LungSpec.Instructions` (419L), `LungSpec.InstructionsPlan` (136L), `Lung.Instructions` (62L), `Lung.InstructionsCheck` (143L), `Lung.InstructionsSuite` (56L) | **new library `lib/vbm-instructions`** *(or `incubating` until second consumer)* | **(a)** Core has `Lean.Data.Json`, not `AGENTS.md` path-chain stacking or `SKILL.md` frontmatter/vetting. **(b)** Path-chain `AGENTS.md` stacking, `SKILL.md` frontmatter parsing, closest-wins shadowing, and safe-component vetting (`safeComponent`) are general to any agent harness (second consumer: any workspace-aware agent product or IDE/CLI agent runner); keeping them in `lib/vbm-context` would add filesystem/frontmatter discovery to context compaction (violates `vbm-context`'s one-sentence purpose). **(c)** `Lung.Instructions` (POSIX dir/file read) and `InstructionsCheck`/`InstructionsSuite` (golden byte-for-byte pinning against legacy handler) stay as lung's boundary/suite until the library owns its own boundary tests; **delete** `LungSpec.Instructions`, `LungSpec.InstructionsPlan` from lung on extraction. |
| **K04-b: Reviewer contract & tool** | `LungSpec.ReviewWire` (354L), `LungSpec.ReviewTool` (779L) | **upstream (`lib/vbm-work`)** + **private** (tool wiring) | **(a)** Not in core. **(b)** `ReviewWire` already imports `VbmWork` and `VbmWorkProofs.Review` (decision 0037); its JSON schema (`schema`) and strict `decode` (fail-closed `unreviewed`, exact keys `declaration`/`severity`/`why`) are the wire codec of `VbmWork.Review` and belong in `lib/vbm-work` (or `vbm-work`'s wire slice, alongside `VbmOrchestratorWire`). **(c)** `ReviewTool` binds `ReviewWire` to lung's `Stored`/`Codec`/`Outcome` and `report_findings` tool loop: keep the thin lung tool binding private, **delete** `LungSpec.ReviewWire` and the wire-codec part of `ReviewTool` once upstreamed. |
| **K04-c: Memory port & HTTP/profile wiring** | `LungSpec.MemoryPort` (263L, unwired), `LungSpec.MemoryRun` (277L), `LungSpec.MemoryRetain` (349L), `LungSpec.MemoryTools` (319L), `LungSpec.MemoryWiring` (334L), `Lung.Memory` (80L), `Lung.MemoryCheck` (258L) | **split: `upstream` (`lib/vbm-memory`) + `private`** | **(a)** Not in core. **(b)** `MemoryPort` explicitly notes (`upstream-m2.md`) that idempotent-by-source `retain` (`key = (scope, source)`) and `retainAll_order_free` are general laws missing from `VbmMemory.Bank.retain`: upstream that slice to `lib/vbm-memory` and **delete** `LungSpec.MemoryPort`. **(c)** `MemoryRun`, `MemoryRetain`, `MemoryTools`, `MemoryWiring`, `Lung.Memory`, and `Lung.MemoryCheck` are lung's `LUNG_MEMORY` / `LUNG_MEMORY_PROFILE` env switches, `lung-memory/1` HTTP client wiring, `lung:<run id>:*` journal records, and fake-provider boundary test: private product wiring. |
| **K04-d: Identity, addressing & mesh** | `LungSpec.Identity` (204L), `LungSpec.Addressing` (355L), `LungSpec.AddressedRows` (285L), `LungSpec.LaunchRoute` (253L), `LungSpec.Gateway` (171L, unwired), `LungSpec.SendId` (129L, unwired), `LungSpec.SendTool` (514L, unwired), `LungSpec.Mesh` (278L), `LungSpec.MeshConfig` (151L), `LungSpec.MeshMigration` (159L, unwired), `LungSpec.MeshPlan` (196L) | **split: `upstream` (`lib/vbm-work` / `lib/vbm-memory`) + `private` + `delete` (retired `Mesh`)** | **(a)** Not in core. **(b)** `Addressing` (`to`, `profile`, `reply_to`, `about`, `thread` + `claimable`/`reply`) and `Gateway` (`ingest`/`outbound` idempotent by `(channel, externalId)`) are general inbox-addressing and channel-gateway specs useful to any multi-agent/inbox product (`lib/vbm-work` if inbox addressing is part of work items, or a small `incubating` slice until a second product uses gateways). **(c)** `Identity` (reads `mesh.json` `identities` array), `AddressedRows` (pool snapshot filter), `LaunchRoute` (`Lung.WorkMain` launch), `SendId`/`SendTool` (`lung-q send` tool), and `Mesh*` are lung's host/pool/mesh configuration and CLI wiring: private. Note: `Mesh`, `MeshConfig`, `MeshMigration` are being contracted/replaced by `Identity` (decision 0029); **delete** `MeshMigration` and old `Mesh` once migration finishes. |
| **K04-e: Core CLI, roles, models & tool ports** | `Lung.CoreMain` (339L), `LungSpec.CoreMainRead` (163L), `Lung.Roles` (150L), `LungSpec.RolesRead` (98L), `LungSpec.RoleSetup` (200L), `LungSpec.RoleQueue` (62L), `Lung.RoleCheck` (92L), `Lung.Models` (28L), `Lung.Vars` (26L), `Lung.Ports` (89L), `LungSpec.ToolPorts` (120L) | **private** *(plus delete legacy checks)* | **(a)** Not in core. **(b)** Environment-variable readers (`LUNG_ROLE`, `LUNG_MODEL_*`, `LUNG_INSTANCE`, `LUNG_POOL`), `lung-agent` CLI entrypoint (`CoreMain`), tool port dispatch (`python`, `recall`, `report_findings`), and role kit assembly are lung's own binary and host-profile glue. **(c)** Private to lung. **Candidate for deletion:** `Lung.RoleCheck` (pins legacy `Roles.setupFor` handler copy) and `LungSpec.RoleQueue` (chief/steward queue journal, retired by 0049) once legacy oracle tests are retired. |

### 1.2 Cluster K05 (`LungSpec.Chief` anchor — 33 modules, 7,072 lines, 14 unwired)

| Cluster / Slice | Modules | Verdict | Evidence & 3-question justification (core / family / private) |
|---|---|---|---|
| **K05-a: Already-deleted 0-line entries** | `LungSpec.ChiefEntry` (0L), `LungSpec.ChiefPlan` (0L), `LungSpec.ChiefSettle` (0L), `LungSpec.ChiefShow` (0L), `LungSpec.Projection` (0L), `LungSpec.Say` (0L) | **already deleted** *(exists-no-more)* | Removed from disk after study 1's snapshot (post-0049 cleanup of retired chief/steward specs). |
| **K05-b: Retired chief & steward specs** | `LungSpec.Chief` (593L), `LungSpec.ChiefCalls` (223L), `LungSpec.ChiefLanded` (92L, unwired), `LungSpec.ChiefSay` (149L, unwired), `LungSpec.Steward` (602L), `LungSpec.Calls` (324L), `LungSpec.Delegation` (229L), `LungSpec.Feasibility` (322L), `LungSpec.Fleetwork` (187L), `LungSpec.Topology` (118L), `LungSpec.Roles` (45L), `LungSpec.Reading` (185L), `LungSpec.Refusal` (320L), `LungSpec.Settle` (182L), `LungSpec.Away` (42L, unwired), `LungSpec.Preamble` (124L), `Lung.PreambleCheck` (77L) | **private — delete (retired by decision 0049)** | **(a)** Not in core. **(b)** Decision 0049 explicitly retired the chief and steward delegation model ("that was the wrong model anyway"), replaced by `vbm-dispatcher` + `vbm-orchestrator` + `vbm-work`. Moving retired role-hierarchy specs into `vbm-*` would export dead design. **(c)** Private dead weight kept only until downstream theorems in `Cli`, `Records`, `RoleGuard`, `Outcome` are refactored (0049 "What stays, and why"). **Delete** all 17 modules (and `Lung.PreambleCheck`) as phase 2 of 0049. |
| **K05-c: Unwired 2026-11-03 standing designs** | `LungSpec.Continuation` (91L, unwired), `LungSpec.Delivery` (119L, unwired), `LungSpec.Speculation` (69L, unwired), `LungSpec.Validator` (49L, unwired), `LungSpec.Watchdog` (86L, unwired) | **split: `upstream` (`lib/vbm-work` / `lib/vbm-orchestrator`) + `delete`** | **(a)** Not in core. **(b)** `Delivery` (idempotent delivery by correlation id, consumed once) is general to inbox/queue transport (`lib/vbm-work` or `vbm-dispatcher`), and `Validator` (disjoint validator attenuation) is already superseded/covered by `VbmWork.Review` + `VbmOrchestrator`. **(c)** `Continuation`, `Speculation`, and `Watchdog` are unwired 2026-11-03 `docs/plan.md` sketches importing `LungSpec.Actor`/`Tools`/`Topology`: either retire/delete as dead sketches or re-express `Delivery` over `lib/vbm-work`. |
| **K05-d: Generic compiler/list & path-guard utilities** | `LungSpec.InPlace` (43L), `LungSpec.PathGuard` (189L) | **split: `use-core` / `incubating` (`InPlace`) + `new library lib/vbm-sandbox` or `upstream` (`PathGuard`)** | **(a)** `InPlace` (`modifyBy`, `snoc`, `keepIf`) duplicates `List.map`, `++`, `List.filter` purely for Lean 4 reset/reuse codegen (proved equal to core `List` functions). Core `List` already specifies the semantics; keep only if reset/reuse codegen is measured to matter, otherwise **delete** and use core `List`. **(b)** `PathGuard` (pure structural path normalization over `List Char`, checking writes against project read-only and protected sets without naming any repo) is completely generic: every sandboxed agent runner needs it (second consumer: `vbm-land` / any sandboxed worker). Fits `vbm-land` (alongside `ShellGlob`/`JailProtect`) or a small sandbox/path-guard module; currently imported by `LungSpec.Outcome` and `LungSpec.Feasibility`. **(c)** Nothing private in `PathGuard`. |
| **K05-e: Generic tool-turn & verb-guard machines** | `LungSpec.CallGuard` (179L), `LungSpec.Tools` (279L), `LungSpec.Turn` (644L) | **split: `upstream` (`lib/vbm-llm` or `lib/vbm-context`) + `private` / `delete`** | **(a)** Not in core. **(b)** `Turn` (holding a model reply with tool calls, checking each call once, running runnable calls in parallel, delivering results in call order so context stays append-only) is general to every tool-calling agent core; `VbmLlm` already owns provider `Turn` pairing, while agent-side parallel tool-turn execution belongs in `lib/vbm-context` (or `lib/vbm-agent` if an agent-loop library is formed, **incubating** until a second agent product uses it). **(c)** `CallGuard` is the verb-table guard for retired `ChiefCalls`/`Calls` (delete with `K05-b`); `Tools` is the early `Nat`-handle prototype over `LungSpec.Actor` (private / superseded by `Turn` + `Ports`). |

### 1.3 Cluster K06 (`Lung.Breaker` anchor — 32 modules, 4,795 lines, 0 unwired)

| Cluster / Slice | Modules | Verdict | Evidence & 3-question justification (core / family / private) |
|---|---|---|---|
| **K06-a: Core / vendored-shim thin wrappers** | `Lung.Clock` (11L), `Lung.Durable` (19L), `Lung.SubstrateCheck` (36L) | **private (thin boundary)** / **delete** (`SubstrateCheck`) | **(a)** `Clock.nowMs` already uses `Std.Time.Timestamp.now`; `Durable` already delegates to `VbmJournal` (`sha256`, `realWrite`, `realFsync`, `realFsyncDir`). **(b)** Neither adds logic; `Lung.Clock` (11L) and `Lung.Durable` (19L) are minimal host I/O bindings. **(c)** `SubstrateCheck` tests `vbm-journal`'s C shims, which `vbm-journal` already tests against its own models (`docs/trust-ledger.md` T33): **delete** `SubstrateCheck` from lung or keep only as a smoke check. |
| **K06-b: LLM wire adapters, SSE, cache-mark & error classification** | `LungSpec.WireRequest` (131L), `LungSpec.WireReply` (293L), `LungSpec.CacheMark` (689L), `LungSpec.WireError` (167L), `LungSpec.ChatRequest` (34L), `Lung.Native` (95L), `Lung.WireReplyCheck` (288L), `Lung.ClassifyTest` (46L), `Lung.Llm` (99L) | **split: `upstream` (`lib/vbm-llm`) + `exists-and-duplicated` + `private`** | **(a)** Not in core. **(b)** `WireReply.events` (SSE line/event splitter) explicitly notes it exists only "until the library's event splitter (`vbm-sse`) is pinned"—and `VbmLlm.Sse` already exists in `vendor/vbm-llm`! `CacheMark` (689L) re-proves `VbmLlm.OpenAI.Request` marker lemmas (`lastMarkable_cons`, etc.) because `VbmLlmProofs` isn't imported; `VbmLlm.ErrorClass.ofStatus` is already in `vbm-llm`. Upstream SSE usage to `VbmLlm.Sse` and move generic request-marking/tool-envelope helpers to `lib/vbm-llm`. **(c)** `LungSpec.WireRequest`, `WireReply`, `WireError`, `ChatRequest`, `Lung.Native`, `Lung.Llm` remain thin private glue binding `LungSpec.Stored`/`Policy` to `VbmLlm`. **Delete** `WireReply.events` (use `VbmLlm.Sse`) and `Lung.WireReplyCheck` (legacy `Lean.Json` oracle test). `ClassifyTest` stays as a substrate-boundary test. |
| **K06-c: GitHub Copilot OAuth & device flow** | `LungSpec.DeviceFlow` (77L), `LungSpec.CopilotLogin` (274L), `LungSpec.CopilotNetRead` (111L), `LungSpec.CopilotNetFlow` (43L), `Lung.Copilot` (138L), `Lung.CopilotNet` (46L) | **new library `lib/vbm-oauth` *(or `incubating` in lung)*** + **private** | **(a)** Not in core. **(b)** RFC 8628 OAuth device-code flow (`DeviceFlow`, `CopilotNetFlow`) over `vbm-json` (`LeanJson.parseFast`) is a general protocol (decision 0063 §6 explicitly lists `OAuth` under CODECS AND PROTOCOLS). However, `CopilotLogin` also encodes Copilot-specific `proxy-ep=` host rewriting and `pi` token import. Factor the generic RFC 8628 device-code flow (`DeviceFlow` + `CopilotNetFlow`) into `lib/vbm-oauth` (or keep `incubating` until a second product uses OAuth device flow). **(c)** Copilot token exchange URLs, `proxy-ep=` host rule, and local credential store (`CopilotLogin`, `Lung.Copilot`, `Lung.CopilotNet`) stay private. |
| **K06-d: Safety limits, call breaker & run limits** | `LungSpec.Breaker` (148L), `Lung.Breaker` (31L), `Lung.FinishCheck` (87L), `LungSpec.RunLimits` (444L), `Lung.Limits` (97L), `Lung.InterpPlanCheck` (122L) | **private** *(plus delete oracle tests)* | **(a)** Not in core. **(b)** `Breaker` (machine-wide call-count log file `LUNG_CALLS_PER_HOUR`) and `RunLimits` (8 `LUNG_*` env vars, provider `/models` window discovery) are lung's host safety-limit bindings (decision `docs/limits.md`). **(c)** Private to lung. **Delete** `Lung.FinishCheck` and `Lung.InterpPlanCheck` (legacy oracle/golden tests pinning replaced handler code; decision 0007 migration artifacts). |
| **K06-e: Spend & judge handlers** | `Lung.Spend` (169L), `Lung.Judge` (116L) | **private** *(thin handlers)* | **(a)** Not in core. **(b)** `Lung.Judge` is the thin I/O handler for `vbm-decision` / `LungSpec.JudgeWire` (`lung-agent judge`); `Lung.Spend` is the thin in-memory picodollar/checkpoint handler for `LungSpec.SpendRun`. **(c)** Private host/HTTP/journal bindings for lung's binaries. |
| **K06-f: Directory inbox** | `LungSpec.InboxFiles` (47L), `Lung.Inbox` (45L), `Lung.InboxPort` (94L) | **private** *(candidate for `lib/vbm-work` if dir-inbox is shared)* | **(a)** Not in core. **(b)** File-based `.msg` / `done/` directory inbox (`InboxFiles`, `Inbox`, `InboxPort`) is simple POSIX dir I/O; unless a second product adopts the exact `.msg`/`done/` directory protocol, it stays private. **(c)** Private to lung's member steering. |
| **K06-g: Actor runtime & simulations** | `Lung.Runtime` (375L), `Lung.Sim` (350L), `Lung.Skeleton` (73L) | **private** | **(a)** Not in core. **(b)** `Runtime` refines `LungSpec.Actor.runOne` (lung's own actor model); `Sim` and `Skeleton` are `lung-sim` and `skeleton` simulation/memory-measurement executables. **(c)** Private to lung. |

---

## 2. Target architecture (for K04, K05, and K06; to be merged in synthesis)

### 2.1 Hub libraries (`witt3rd/vbm/lib/<name>/`) receiving code from K04–K06

1. **`lib/vbm-work`** *(existing)*: owns shared work vocabulary, plus `ReviewWire` (`K04-b`) and inbox `Addressing` (`K04-d`, if inbox addressing is unified with work items).
2. **`lib/vbm-memory`** *(existing)*: owns scoped append-only memory, recall, supersession, plus idempotent-by-source `retain` and `retainAll_order_free` from `MemoryPort` (`K04-c`, `upstream-m2.md`).
3. **`lib/vbm-llm`** *(existing)*: owns LLM wire contracts, stream folds, SSE (`VbmLlm.Sse`, eliminating `WireReply.events`), status classification, and generic request cache-marker / tool-envelope helpers (`K06-b`).
4. **`lib/vbm-instructions`** *(new, or `incubating` until second consumer)*: owns workspace `AGENTS.md` path-chain stacking, `SKILL.md` frontmatter parsing, closest-wins shadowing, and safe-component vetting (`K04-a`).
5. **`lib/vbm-oauth`** *(new, `incubating` until second consumer)*: owns RFC 8628 OAuth device-code grant/poll state machine over `vbm-json` (`DeviceFlow` + `CopilotNetFlow` from `K06-c`).
6. **`vbm-land`** *(separate repo)*: candidate home for `PathGuard` (`K05-d`, alongside `ShellGlob` and `JailProtect` from `K11`) if `vbm-land` owns the generic repository write-guard contract.

### 2.2 Acyclic dependency order (from K04–K06)

```
Lean Init / Std
  ├── lib/vbm-json ──► lib/vbm-llm
  │       └──────────► lib/vbm-oauth (incubating)
  ├── lib/vbm-work
  ├── lib/vbm-memory
  └── lib/vbm-instructions (incubating)
```
*(No cycles; all dependencies point strictly downward per decision 0063 §6.)*

### 2.3 What remains in lung (from K04–K06)

From the 101 modules in `K04`–`K06`:
- **Already deleted on disk (6 modules):** `K05-a` (`ChiefEntry`, `ChiefPlan`, `ChiefSettle`, `ChiefShow`, `Projection`, `Say`).
- **Deleted as retired / duplicated / legacy-oracle (24+ modules):** 17 retired `K05-b` chief/steward specs + `PreambleCheck`; `CallGuard`; `InPlace` (use core `List`); `MeshMigration` (once `Identity` migration completes); legacy oracle checks `Lung.RoleCheck`, `Lung.FinishCheck`, `Lung.InterpPlanCheck`, `Lung.WireReplyCheck`, `Lung.SubstrateCheck`.
- **Upstreamed to hub / `vbm-land` (6–10 modules):** `ReviewWire`, `MemoryPort` (laws), `Instructions` + `InstructionsPlan`, `PathGuard`, `DeviceFlow` + `CopilotNetFlow`, `Addressing` / `Gateway` / `Turn` (if promoted).
- **Remains private in lung (~55–60 modules, and shrinking):**
  1. **Agent Core CLI & Role/Model/Port Wiring:** `CoreMain`, `CoreMainRead`, `Roles`, `RolesRead`, `RoleSetup`, `Models`, `Vars`, `Ports`, `ToolPorts`, `ReviewTool`, `Turn` (until extracted), `Tools`.
  2. **Memory & Inbox Product Wiring:** `MemoryRun`, `MemoryRetain`, `MemoryTools`, `MemoryWiring`, `Lung.Memory`, `Lung.MemoryCheck`, `Identity`, `AddressedRows`, `LaunchRoute`, `SendId`, `SendTool`, `InboxFiles`, `Lung.Inbox`, `Lung.InboxPort`.
  3. **Provider, Safety & Host Bindings:** `Clock`, `Durable`, `Breaker` (spec+impl), `RunLimits`, `Limits`, `Judge`, `Spend`, `Copilot`, `CopilotNet`, `CopilotLogin`, `CopilotNetRead`, `WireRequest`, `WireReply` (minus `events`), `WireError`, `ChatRequest`, `Native`, `Llm`, `ClassifyTest`.
  4. **Simulations & Runtime:** `Runtime`, `Sim`, `Skeleton`.

### 2.4 Deletions from lung (nothing added without deleting something)

- **Already gone from disk (6 modules):** `LungSpec.ChiefEntry`, `LungSpec.ChiefPlan`, `LungSpec.ChiefSettle`, `LungSpec.ChiefShow`, `LungSpec.Projection`, `LungSpec.Say`.
- **Retired chief/steward dead weight per decision 0049 (18 modules):** `LungSpec.Chief`, `ChiefCalls`, `ChiefLanded`, `ChiefSay`, `Steward`, `Calls`, `Delegation`, `Feasibility`, `Fleetwork`, `Topology`, `Roles`, `Reading`, `Refusal`, `Settle`, `Away`, `Preamble`, `Lung.PreambleCheck`, `LungSpec.CallGuard` (plus `LungSpec.RoleQueue` in `K04-e`).
- **Duplicates / core-covered / redundant tests (8+ modules):** `LungSpec.MemoryPort` (after upstreaming `retain` idempotence to `lib/vbm-memory`), `WireReply.events` (use `VbmLlm.Sse`), `LungSpec.InPlace` (use core `List`), `Lung.SubstrateCheck` (`vbm-journal` already tests its C shims), and legacy handler-oracle checks `Lung.RoleCheck`, `Lung.FinishCheck`, `Lung.InterpPlanCheck`, `Lung.WireReplyCheck`.
- **Deleted upon upstreaming to hub (5–8 modules):** `LungSpec.ReviewWire`, `LungSpec.Instructions`, `LungSpec.InstructionsPlan`, `LungSpec.PathGuard`, `LungSpec.DeviceFlow`, `LungSpec.CopilotNetFlow` (and `Addressing`/`Gateway` if upstreamed).

### 2.5 Areas that result (for K04–K06)

- **Hub areas:** `lib/vbm-work`, `lib/vbm-memory`, `lib/vbm-llm`, plus new/incubating `lib/vbm-instructions` and `lib/vbm-oauth`.
- **Lung remaining areas (within K04–K06):**
  1. **CLI & Agent Core Wiring** (`CoreMain`, `CoreMainRead`, `Roles`, `RolesRead`, `RoleSetup`, `Models`, `Vars`, `Ports`, `ToolPorts`, `ReviewTool`, `Turn`)
  2. **Memory Integration** (`MemoryRun`, `MemoryRetain`, `MemoryTools`, `MemoryWiring`, `Lung.Memory`, `Lung.MemoryCheck`)
  3. **Inbox, Identity & Routing** (`Identity`, `AddressedRows`, `LaunchRoute`, `SendId`, `SendTool`, `InboxFiles`, `Lung.Inbox`, `Lung.InboxPort`)
  4. **Provider, OAuth & Safety Limits** (`Breaker`, `RunLimits`, `Limits`, `Judge`, `Spend`, `Copilot*`, `Wire*`, `ChatRequest`, `Native`, `Llm`, `Clock`, `Durable`)
  5. **Simulations** (`Runtime`, `Sim`, `Skeleton`)

---

## 3. Open questions for the owner

1. **Retiring `K05-b` (18 chief/steward modules):** Decision 0049 kept them temporarily only because `Cli`, `Records`, `RoleGuard`, and `Outcome` still reference them. Confirm scheduling the proof refactor to delete all 18 modules rather than carrying dead specs into the new area layout.
2. **`vbm-instructions` (`K04-a`):** Promote to `lib/vbm-instructions` in `witt3rd/vbm` now, or keep `incubating` in lung until a second product uses `AGENTS.md` + `SKILL.md` discovery?
3. **`vbm-oauth` (`K06-c`):** Extract RFC 8628 `DeviceFlow` into `lib/vbm-oauth` now, or keep `incubating` in lung until a second product needs OAuth device-code login?
4. **`Addressing` & `Gateway` (`K04-d`) and `Turn` (`K05-e`):** Keep private in lung while unwired/evolving, or upstream `Addressing` to `lib/vbm-work` and `Turn` to `lib/vbm-context`?
5. **`CacheMark` proof duplication (`K06-b`):** `CacheMark` re-proves `VbmLlm.OpenAI.Request` lemmas because `VbmLlmProofs` is not imported by lung. Should `VbmLlmProofs` be exported/imported for `spec/`, or should `CacheMark`'s marker-selection logic move into `lib/vbm-llm`?
