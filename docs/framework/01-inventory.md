# Application Framework Inventory (Part 1 of 4)

Status: inventory (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.

**Frame.** Lung and the `vbm-*` library family together form an **opinionated bare-metal application framework** for elastic, distributed, **fractal multi-agent coordination**—where every level (worker, project steward, portfolio steward, organisation steward, investigator) shares one core and one coordination shape (inbox items, typed outcomes, asks and answers, bounded by risk and consequence thresholds with learned autonomy). Products built on it include the framework itself (self-building), a second product, and a third.

**Status vocabulary (used strictly throughout):**
- **SPECIFIED**: Lean specification and proofs exist in `spec/LungSpec/` or `vendor/vbm-*/` (proved, zero `sorry`).
- **BUILT**: implemented in `impl/Lung/` or `scripts/`/`pool/`, tested in isolation or unwired, not wired into the live path.
- **WIRED**: connected into the product binaries (`lakefile.lean`) or pool/lander scripts.
- **RUNNING**: observed live in the local fleet (note: fleet runtime observations come from repository decision/study records, not live host probes from this sandbox).
- **PLANNED**: exists only as a decision (`docs/decisions/`) or study (`docs/studies/`).
- **MISSING**: neither specified nor implemented, or blocked on unverified external inputs.

**Candour & unverified external inputs.** In this sandbox: (1) `docs/plan/70-components.md` does not exist in the checkout; (2) the public family hub (`vbm`, `lib/*/card.toml`) is not reachable because `gh` is unauthenticated and outbound HTTPS is blocked—library status reflects the 9 vendored libraries in `vendor/` plus `.land/pins.lock`, and hub-only libraries (`vbm-scoreboard`, `vbm-strategy`, `vbm-decision`, `vbm-forecast`, `vbm-impact`, `vbm-card`, etc.) are cited from decisions/studies without direct verification; (3) no live database, fleet host, or `lake build` was run here, so `RUNNING` claims cite decision/study measurements (`docs/studies/self-governance/duties.md`, `docs/studies/cloud-parity/inventory.md`, `docs/studies/steward-state/inventory.md`, `docs/verified-map.md`).

---

## (a) The Coordination Fabric

The fractal coordination model (decisions `0016`, `0028`, `0029`, `0040`, `0042`, `0053`, `0080`) routes all work, wakes, and escalations through one queue and inbox protocol.

| Capability | Pointers (Decisions, Spec, Impl, Scripts/SQL) | Status | Notes |
|---|---|---|---|
| **Queue & claim protocol** | `0035`, `0042`; `VbmDispatcher.Pool`; `LungSpec.{QueueCli,QueueConn,DispatchTickPlan,ClaimPlan}`; `Lung.{PoolQueue,DispatchTick,ServeMain}`; `pool/sql/lung.sql`, `pool/lung-q`, `pool/loop` | **RUNNING** | `pgmq` over Postgres (`lung.send`, `claim`, `renew`, `finish`, `snapshot`, `outcomes`, `reap`, `cancel`, `release`, `hold`). |
| **Leases & heartbeat** | `0010`, `0042`; `VbmDispatcher.Run`; `LungSpec.{Heartbeat,Liveness,ServeRun,ServeWatch}`; `Lung.{DispatchRun,ServeMain}`; `pool/sql/lung.sql` | **RUNNING** | `pgmq` visibility timeout (`120 s` lease, `30 s` beat); `ServeMain.watchdog` (`120 s` tick watchdog); `lung.reap` closes exhausted deliveries. |
| **Worker execution & task cycle** | `0030`, `0039`, `0040`, `0043`; `VbmOrchestrator`; `LungSpec.{WorkPlan,WorkRun,WorkSteps,WorkOutcome}`; `Lung.{WorkMain,WorkExe,OrchestrateMain,OrchestrateExe}`; `scripts/task` | **RUNNING** | `lung-serve` spawns `lung-work` in `systemd --user` scope; `lung-orchestrate` still delegates agent execution to `scripts/task` (`docs/temporary.md`). |
| **Work backlog, readiness & pace** | `0047`, `0053`, `0059`; `LungSpec.{Backlog,Pace,StewardPlan,PlanState}`; `impl/Lung/BacklogCheck.lean` | **SPECIFIED** / **BUILT** (unwired) | Disjoint selection (`Backlog.select`), 2-strike circuit (`Pace.circuit`), and `PlanState` (`goal -> initiative -> item`) are proved in `spec/`, not wired into `pool` or `lung-serve`. |
| **Project, portfolio & org stewards** | `0049` (retired old chief/steward), `0053`, `0059`; `LungSpec.{StewardPlan,StewardWakes}`; `docs/studies/self-governance/` | **PLANNED** (`StewardPlan`/`StewardWakes` **SPECIFIED**, unwired) | Old `Chief`/`Steward` specs retired (`0049`, scheduled for deletion); no automated project/portfolio/org steward runs today (`steward-state/inventory.md`). |
| **Asks, answers & decision cards** | `0053`, `0080`, `0081`; `LungSpec.Asks` (legacy), `LungSpec.StewardPlan.Ask`; `docs/studies/impact/libraries.md` (`vbm-card`) | **PLANNED** (`Asks` **BUILT** legacy, slated for deletion) | `vbm-card` (7-part `DecisionCard`, 4-stage lifecycle, `asks` table) is designed in `0081` / `state-db/schema.md`, not yet implemented. |
| **Wakes & inbox addressing** | `0016`, `0029`, `0057`; `LungSpec.{Addressing,AddressedRows,InboxIntake,InboxFiles,StewardWakes,Delivery}`; `Lung.{Inbox,InboxPort,WorkMain}`; `pool/inbox` | **WIRED** (partially **RUNNING** behind flags) | `Lung.InboxPort` (`dir`, `mem`, `pgmq`) is wired; `addressed` in `AddressedRows` is gated behind host-profile switch (`flags-retirement/plan.md` R-O6); delayed `pgmq` `timerWake` / `outcomeWake` are **PLANNED**. |
| **Fractal hierarchy** | `0028`, `0053`, `0060`, `0080`; `LungSpec.{Tenant,Charter}`; `docs/studies/state-db/schema.md` | **PLANNED** (`Charter`/`Tenant` **SPECIFIED**, unwired) | `tenants -> organisations -> portfolios -> projects -> initiatives -> items` hierarchy is designed in `state-db/schema.md`; no portfolio/org charter spec exists yet. |

---

## (b) State

All operational state is mandated to live in shared Postgres (`0080`), with ClickHouse as append-only analytical output and git holding only code, specs, proofs, gates, and design prose.

| State Domain | Today's Home & Pointers | Target (`0080`) & Pointers | Status |
|---|---|---|---|
| **Queue, leases, holds, outcomes** | Postgres + `pgmq` (`pool/sql/{lung,grants,pgmq}.sql`, `Lung.PoolQueue`) | Same (`pool/sql/lung.sql` + `queue_entries`, `outcomes` in `state-db/schema.md`) | **RUNNING** |
| **Plan layer (`goals`, `initiatives`, `items`, `asks`, `steward_cursors`)** | Repo files (`docs/backlog/*.json`, prose registers, local `CURSORFILE`) | Postgres tables via `StatePort` (`LungSpec.PlanState`, `docs/studies/state-db/schema.md` §1) | **SPECIFIED** (`PlanState` in `spec/`) / **PLANNED** (SQL & `StatePort` **MISSING**) |
| **Charters, host profiles, identities, allowances** | Repo JSON (`docs/charters/*.json`, 17 files) & host files (`~/.lung/{host,mesh}.json`) | Postgres (`charters`, `host_profiles`, `identities`, `allowance_ledger`, `0080`) | **BUILT** (file readers) / **PLANNED** (DB tables **MISSING**) |
| **Schema migrations** | Manual `psql` / `docs/telemetry/migrations/0001-events.sql`; `LungSpec.TelemetryMigrate`, `Lung.TelemetryMigrate` | `LungSpec.Migrations` + `schema_migrations` (`cloud-parity/slices.md` S1) | **BUILT** (ClickHouse migrate) / **MISSING** (Postgres `StatePort` migrations) |
| **Code, specs, gates, baselines** | Git `origin/main`, `.land/*`, `scripts/scoreboard/*.txt`, `docs/proof-ledger.md`, `pool/repo-cache`, `scripts/wt` | Stays in git per `0080` boundary (scoreboard floors targeted for DB in `state-db`) | **RUNNING** |

---

## (c) Ports and Conformance Suites

Invariant 3 (`0007` §11, `AGENTS.md`) requires every external boundary to be a port with a contract, implementation(s), and a conformance suite (`docs/studies/port-inventory/README.md`).

| Port | Contract (`spec/` or `vendor/`) | Implementation(s) (`impl/`, `pool/`, `substrate/`) | Conformance Suite & Tier 1 Status | Status |
|---|---|---|---|---|
| **Journal store** | `LungSpec.System.LogPort` (`Persist.lean`), `VbmJournal` (`impl_step_eq`) | `Lung.Jnl` over `vbm-journal` (`native/vbm_journal.c`): `fileLog`, `fileLogFenced`, `memLog` | `Lung.Jnl` conformance/selfTest + `test_journal_sig.sh`, `test_core_recover.sh` (Tier 1) | **RUNNING** |
| **Model provider** | `VbmLlm`, `LungSpec.{ChatRequest,WireRequest,WireReply,WireError,Provider,RunLimits}` | `Lung.Llm` + `substrate/http.c` (OpenRouter, Copilot, `scripts/mock_llm.py`) | `Lung.Llm`, `Lung.Native`, `ClassifyTest`, `WireErrorCheck` (Tier 1) | **RUNNING** |
| **Tool executor** | `LungSpec.{ToolPorts,Jail,PyStrike}`; `Lung.Ports.ToolPort` | `Lung.Python` + `impl/Lung/guest.py` (`bwrap` jail); `recall`, `finish`, `report_findings` | `Lung.Ports.selfTest` (recall), `Lung.Python.selfTest` (skips without `bwrap`), `test_review.sh` (Tier 1) | **RUNNING** |
| **Inbox** | `LungSpec.{InboxIntake,InboxFiles}`; `Lung.InboxPort.Backend` | `Lung.InboxPort` (`dir`, `mem`), `pool/inbox` (`pgmq` `inbox_<instance>`) | `Lung.InboxPort.conformance` incl. 2 mutant backends (Tier 1) | **WIRED** |
| **Queue & outcome store** | `VbmDispatcher.Pool.Store` + `LungSpec.QueueCli` (no single `QueuePort` struct) | `pool/sql/lung.sql`, `pool/lung-q`, `Lung.PoolQueue` (`lung-queue`) | `pool/conformance.sh` (needs docker, **not Tier 1**); Tier 1 runs `PoolQueueCheck` (fake `psql`) | **RUNNING** |
| **Executor of worker compute** | `VbmDispatcher.Run`, `LungSpec.{DispatchRunRead,ServePlan}` | `Lung.DispatchRun`, `Lung.ServeMain` (`setsid sh -c`, `systemd-run --user --scope`) | `DispatchRunCheck`, `DispatchTickCheck`, `ServePlanCheck`, `test_serve.sh` (Tier 1) | **RUNNING** |
| **Memory** | `VbmMemory`, `LungSpec.MemoryPort` (unwired), `LungSpec.MemoryWire` | `Lung.Memory` (HTTP client to memory service) | `Lung.MemoryCheck` (4 mutants, Tier 1), `test_core_recover.sh` (mock); live memory **OFF** | **BUILT** (behind `LUNG_MEMORY=1`) |
| **Signer / anchor** | `VbmJournal.Sig`, `LungSpec.JournalSig` (duplicate, slated for deletion) | `Lung.Sign` (HMAC-SHA256, `$LUNG_HOME/journal.key`) | `SignCheck`, `test_journal_sig.sh` (Tier 1) | **RUNNING** |
| **Credentials & secrets** | `0007` §11 prose only (`LungSpec.Deployment.secretRef` unwired) | `doppler run`, `PGPASSFILE`, `Lung.Copilot` OAuth files, env vars | None | **BUILT** (ad-hoc env/files; broker **MISSING**) |
| **Transport (HTTP/TLS)** | `docs/trust-boundary.md` (assumed contract) | `substrate/http.c` + OpenSSL 3.6 (`Lung.Http`) | `SubstrateCheck` (Tier 1) | **RUNNING** |
| **Gateway, StatePort, EventSink, ViewFeed** | `LungSpec.{Gateway,PoolEvent,FleetView}` (unwired); `StatePort` (`state-db`) | `Lung.TelemetrySpool`, `Lung.SinkClickHouse` (`lung-telemetry` built, off in fleet); others **MISSING** | `TelemetryShipCheck`, `docs/telemetry/conformance.sh` | **SPECIFIED** / **BUILT** / **MISSING** |

---

## (d) Landing and Gates

Landing is trunk-based, lock-free optimistic concurrency directly to `main` (`0012`, `0020`, `0044`, `0048`).

| Component | Pointers | Status | Notes |
|---|---|---|---|
| **Lander (`land-direct`)** | `0012`, `0020`, `0048`; `.land/land-direct`, `.land/land.conf`, `scripts/land-direct`, `scripts/lean-affects.sh`, `LungSpec.OrchestrateLanderRead` | **RUNNING** | Rebase onto `origin/main`, run `LAND_TEST_CMD` (`scripts/tier1-clean`), fast-forward push; exit 11 (conflict), 12 (protected), 17 (race). |
| **Tier 1 & finish gates** | `0013`, `0014`, `0020`, `0025`; `scripts/tier1.sh`, `scripts/gate-cache.sh`, `scripts/gate-finish.py`, `scripts/ClosureGate.lean`, `Lung.Check` (`lung-check`) | **RUNNING** | Runs zero-warning `lake build`, forbidden-construct scan, `lung-check`, `test_*.sh`, pin/trust-ledger gates. |
| **Protected paths** | `0019`; `scripts/protected-paths.txt`, `.land/land.conf`, `LungSpec.{ShellGlob,JailProtect}`, `Lung.ProtectedExe` (`lung-protected`) | **RUNNING** | `.land/*`, `scripts/tier1*`, `scripts/land-*`, `scripts/protected-*`, keys; worker jails mount these read-only. |
| **Scoreboard** | `0047`, `0058`, `0064`; `scripts/scoreboard.sh`, `scripts/scoreboard/*.txt` (9 binaries); `LungSpec.{Scoreboard,ScoreboardFormat}` (unwired) | **RUNNING** (`scoreboard.sh`) / **SPECIFIED** (`Scoreboard*`) | Tracks absolute unspecified mass + deciding mass (0) + `exe-bytes` floors; `--check` runs on RC, not every landing. |
| **Areas & release candidate** | `0067`; `.land/land.conf` (`LAND_RC_CMD`, `LAND_INERT`), `land-release --declare/--rc/--push`, `scripts/cgate.py` | **RUNNING** | `LAND_RC_CMD` runs `tier1-clean`, `scoreboard.sh --check`, `cgate.py` uncached (`LAND_RC=1`). |
| **Autonomous reviewer** | `0031`; `LungSpec.{ReviewWire,ReviewTool}`, `scripts/test_review.sh` | **WIRED** | Runs `lung-agent review` in read-only jail with `report_findings` (`ReviewWire` fails closed on `unreviewed`). |

---

## (e) Agents

One agent core (`0006`, `0028`); roles, orientations, and capabilities are data profiles, never separate code paths.

| Component | Pointers | Status | Notes |
|---|---|---|---|
| **One agent core** | `0001`–`0007`, `0028`; `LungSpec.{Agent,AgentCore,Turn,Context,Handoff,Persist,Outcome}`; `Lung.{CoreMain,Interp,Jnl,Store}` (`lung-agent`) | **RUNNING** | Budget/spend-bounded loop, parallel tool calls, pointer admission (`VbmContext`), hash-chained journal (`vbm-journal`), crash `--recover`. |
| **Profiles & roles (as data)** | `0006`, `0028`, `0030`, `0049`; `LungSpec.{Roles,RolesRead,RoleSetup,WorkProfile}`; `Lung.Roles` | **RUNNING** | `solo`, `review`, `chat`, `steward` (in progress); legacy `chief`/`steward` (`0049`) code still being deleted (`flags-retirement/slices.md`). |
| **Identities & instances** | `0028`, `0029`; `LungSpec.{Identity,Instances,LaunchRoute}`; `Lung.{Instances,Vars}` | **WIRED** (behind `identities` flag, **OFF** in fleet) | Instance index (`$LUNG_HOME/instances`, `.beat`); `identities` in `mesh.json` (`steward-state/inventory.md`). |
| **Skills & instructions** | `0034`; `LungSpec.{Instructions,InstructionsPlan}`; `Lung.Instructions`; `.agents/skills/` | **RUNNING** | `AGENTS.md` path-chain stacking + `SKILL.md` frontmatter discovery and vetting (`InstructionsCheck` golden-pinned). |
| **Memory** | `0028`, `0073`, `0076`; `vendor/vbm-memory`, `LungSpec.{MemoryPort,MemoryWire,MemoryPlan,MemoryRetain,MemoryTools,MemoryRun,MemoryWiring}`, `Lung.Memory` | **BUILT** (behind `LUNG_MEMORY=1`, **OFF** in fleet) | Recall + 3-note retain + `memory_search`/`memory_retain` tools built; `0076` (judged recall, reflective retain, staging) is **PLANNED**. |

---

## (f) Providers and Money

Money is accounted in exact picodollars (`0032`, `0071`, `0072`, `docs/limits.md`).

| Component | Pointers | Status | Notes |
|---|---|---|---|
| **Per-host provider & router** | `0030`, `0034`; `LungSpec.{Route,RouteRead,RouteRun,RouteQuestions,CacheMark}`; `Lung.{Route,Llm,Copilot}` | **RUNNING** | Claim-time `Judge` routes `fast`/`everyday`/`frontier` + reasoning + `cache: breakpoint`; host `host.json` supplies `classes`. |
| **Per-project provider profiles & failover** | `0072` + Addendum (`fallbacks.md`); `LungSpec.{ProviderProfile,ProviderFailover,ProviderResolve,ProviderLaunch}` | **SPECIFIED** (unwired) | Ordered `Route` lists per class and deterministic `Failover.choose` exist in `spec/`, not wired into `WorkLaunch`/`pool`. |
| **Per-run money accounting & fuse** | `0032`; `LungSpec.{Money,Spend,SpendCall,SpendRun,RunLimits}`; `Lung.{Spend,Limits}` | **WIRED** (behind `LUNG_SPEND=1` / `LUNG_BUDGET` legacy split) | `Spend.callCost` (`usage.cost` -> picodollars or route prices, else `unpriced` stop); `LUNG_FUSE_USD` hard stop; `Judge` extends `LUNG_ALLOWANCE_USD`. |
| **Unified allowance ledger** | `0071` (`money`, `requests`, `tokens`, `credits`); `docs/studies/state-db/schema.md` | **PLANNED** | Shared Postgres `allowance_ledger` with CAS `reserve`/`settle`/`release` not yet specified or migrated. |
| **Call breaker** | `docs/limits.md`; `LungSpec.Breaker`, `Lung.Breaker` | **RUNNING** (with known race) | `LUNG_CALLS_PER_HOUR` (300/hr) in `$LUNG_HOME/calls.log`; non-atomic across concurrent workers (`0071` §6). |
| **Latency-adaptive call progress** | `LungSpec.CallProgress` | **BUILT** (behind `LUNG_CALL_PROGRESS`, **OFF**) | Probes model-judged progress on stalled streams (`flags-retirement/plan.md` R-O3). |

---

## (g) Safety

| Mechanism | Pointers | Status | Notes |
|---|---|---|---|
| **Consequence-gated autonomy (`vbm-impact`)** | `0081`; `docs/studies/impact/{model,learning,libraries}.md`; `docs/studies/impact/source/lean/ImpactGate/` | **PLANNED** (source Lean exists in study, not in `vbm` or `spec/`) | 7 constitutive floors (`floor-protected-path`, `floor-credential`, `floor-unrecoverable`, `floor-outside-project`, `floor-cap`, `floor-rule-meaning`, `floor-commitment`), `cut ≤ cap ≤ 3`, shadow mode, kill switch. |
| **Decision cards (`vbm-card`)** | `0081`; `docs/studies/impact/libraries.md` | **PLANNED** | 7-part `DecisionCard`, 4-stage lifecycle, non-approval-by-silence, rubber-stamp guard. |
| **Judge port (decision models)** | `0026`; `LungSpec.{Judge,JudgeWire,JudgeRun,JudgeShadow,JudgeReport,OrchJudge}`; `Lung.{Judge,OrchestrateJudge,JudgeReportExe}` | **RUNNING** (`Judge` / `OrchJudge`) / **BUILT** (`JudgeShadow` **OFF**) | Fail-closed truth tables over `noul`/`choice`/`score` answers; `JudgeShadow` awaits owner promotion (`flags-retirement/plan.md` R-O1). |
| **Sandboxed execution (`Jail`)** | `docs/trust-boundary.md`; `LungSpec.{Jail,JailProtect,PyStrike}`; `Lung.Python`, `impl/Lung/guest.py` | **RUNNING** | `bwrap --unshare-all`, hidden `$HOME`, RO `.land/`/`protected-paths`, `systemd --user` cgroup slice. |
| **No feature flags & no arbitrary caps** | `0081-no-feature-flags.md`, `docs/limits.md`; `docs/studies/flags-retirement/` | **PLANNED** (policy accepted; retirement in flight) | 32 env switches, 21 profile keys, 58 unwired spec modules audited for deletion/wiring (`flags-retirement/plan.md`). |

---

## (h) Observability

| Component | Pointers | Status | Notes |
|---|---|---|---|
| **Agent journals & reasoning logs** | `0007`, `0021`; `VbmJournal`; `LungSpec.{Codec,CallNumbers,ReasoningLog,ReasoningText}`; `Lung.Jnl` | **RUNNING** | Hash-chained, HMAC-SHA256 signed JSONL per run on host disk (`$LUNG_HOME`), with `reasoning` records. |
| **Telemetry events & ClickHouse sink** | `0054`, `0070`; `LungSpec.{TelemetryEvent,JournalEvents,TelemetryShip,TelemetryMigrate,TelemetryLifecycle}`; `Lung.{TelemetrySpool,TelemetryShip,SinkClickHouse,TelemetryExe}`; `docs/telemetry/migrations/` | **BUILT** (spool + shipper built, **OFF** in fleet) | 17 closed `TelemetryEvent.Kind` constructors; local spool + `lung-telemetry ship` to ClickHouse; `memoryCall` (18th kind) **PLANNED** (`memory-integration/slices.md`). |
| **Flight reconstruction & health reports** | `0054`, `0070`; `LungSpec.{FlightRecord,HealthReport,HealthRun,Metrics,PoolEvent}`; `Lung.QueueExe` (`lung-queue health`) | **WIRED** (`HealthReport`, `PoolEvent`) / **SPECIFIED** (`FlightRecord`, `Metrics`) | `lung.outcome` carries `PoolEvent` (`spentPico`, `rounds`, `calls`, tokens); `FlightRecord` reconstruction from CH + R2 **PLANNED** (`cloud-parity/slices.md` S2). |

---

## (i) The User Interface Layer

| Component | Pointers | Status | Notes |
|---|---|---|---|
| **UI Gateway (`wasm32` + native)** | `0055`, `0065`, `0068`; `LungSpec.{Gateway,FleetView,FleetProject,ChatTrace,FlightRecord}`; `docs/studies/shared-ui/gateway.md` | **PLANNED** (`FleetView`/`ChatTrace`/`Gateway` **SPECIFIED**, unwired) | 9 versioned JSON views (`fleet.v1`..`chat.v1`), 9 typed commands -> inbox, `Confirmation` machine, `ChatTrace` SSE; blocked on `vbm-rt` wasm bignums & migrating 10 `Lean.Data.Json` modules to `vbm-json` (`binary-diet/inventory.md`). |
| **Web console & components** | `0065`, `0066`, `0068`; Svelte 5 + `ui-sdk` + Cloudflare Workers (`workerd`) | **PLANNED** (not in this repository) | Read-only first; no UI logic or direct DB access (`gateway.md` §0). |
| **Channels (Telegram, CLI)** | `0053`, `0056`; `LungSpec.FleetPublish`, `Lung.QueueExe` (`fleet-view`/`fleet-publish`), `docs/studies/shared-ui/gateway.md` (`Away`) | **WIRED** (CLI pull verbs) / **PLANNED** (Telegram adapter) | Telegram inline buttons for `DecisionCard`s and `Away` presence designed in `gateway.md`, not built. |

---

## (j) The Self-Loops

| Loop | Pointers | What Actually Runs Today | Target Status |
|---|---|---|---|
| **Self-building** | `0012`, `0041`, `0056`; `pool/*`, `lung-*`, `.land/land-direct` | **RUNNING** for worker execution: humans/oversight agent enqueue items; `lung-serve` + `lung-work` + `land-direct` build, gate, and land lung itself. | Autonomous queue feeding (`StewardPlan`) is **PLANNED**. |
| **Self-healing** | `0078`; `docs/studies/self-healing/design.md`; `LungSpec.{Requeue,BlockDigest}`; `Lung.PoolQueue` | **PARTIAL (`WIRED` manual)**: `lung-queue blocks --requeue` manually/cron-retries infra blocks once. Typed `IncidentSignature`, 8-state `Incident`, `Triage`, `Verify` are **PLANNED** (**MISSING** in `spec/`). | Autonomous inbox-triggered investigation & fix items (**PLANNED**). |
| **Self-optimizing & self-improving** | `0059`, `0076`, `0078`, `0081`; `LungSpec.{Strategy,Flow,RiskOrder,Schedule}`; `docs/studies/memory-integration/redesign.md` | **NOTHING RUNS.** Memory (`LUNG_MEMORY`), `CallProgress`, `JudgeShadow`, `StewardPlan`, and `vbm-impact` are all off or unbuilt. | Reflective memory + `HealthReport` anomaly triggers + adaptive `cut` learning (**PLANNED**). |

---

## (k) The Library Family (`vbm`)

Nine libraries are vendored in `vendor/` and locked in `.land/pins.lock`; additional libraries exist or are planned in the public hub (`docs/studies/modular-factoring/`, `docs/studies/impact/libraries.md`).

| Library | Pin / Location | Framework Concern Served | Status in `lung` |
|---|---|---|---|
| `vbm-simd` | `vendor/vbm-simd` (`v0.2.0`) | Bit-vector SIMD kernels | **WIRED** (0 modules reached directly by `lung`, transitive dep of `vbm-json` build) |
| `vbm-json` | `vendor/vbm-json` (`v0.2.1`) | Verified JSON parser (`LeanJson`) for native & `wasm32` | **WIRED** (8/50 modules reached; 10+ pure `LungSpec` modules still use `Lean.Data.Json`, inflating binaries to ~80 MB) |
| `vbm-llm` | `vendor/vbm-llm` (`v0.2.0`) | LLM wire contract, stream fold, usage, finish class | **RUNNING** (13/42 modules reached) |
| `vbm-journal` | `vendor/vbm-journal` (`v0.1.0`) | Hash-chained, HMAC-signed durable journal + C shim | **RUNNING** (20/36 modules reached) |
| `vbm-context` | `vendor/vbm-context` (`v0.1.0`) | Excerpts, elision, context reduction (`keepTurns = 4`) | **RUNNING** (4/15 modules reached) |
| `vbm-work` | `vendor/vbm-work` (`v0.3.0`) | Typed outcomes (`Outcome`, `Review`) vocabulary | **RUNNING** (6/9 modules reached) |
| `vbm-orchestrator` | `vendor/vbm-orchestrator` (`v0.10.0`) | Pure task-cycle state machine + conformance vectors | **RUNNING** (6/14 modules reached) |
| `vbm-dispatcher` | `vendor/vbm-dispatcher` (`v0.3.0`) | Pool guard/chooser, store laws, host tick/claim machines | **RUNNING** (7/12 modules reached) |
| `vbm-memory` | `vendor/vbm-memory` (`v0.1.0`) | Memory scopes, banks, recall eligibility, attachment | **BUILT** (9/9 reached by `LungSpec.Memory*`, **OFF** in fleet) |
| `vbm-land` (`land-ledger`) | `.land/` (`.land/tool/lean`) | Lock-free `land-direct`, pins, RC, ledger obligations | **RUNNING** |
| `vbm-scoreboard`, `vbm-strategy`, `vbm-decision`, `vbm-forecast`, `vbm-impact`, `vbm-card` | Hub / `docs/charters/` / `docs/studies/` (not in `vendor/`) | Scoreboard ratchets, stewardship theory, decision models, cadence forecasts, consequence-gated autonomy, 7-part decision cards | **PLANNED** (not yet vendored in `lung`; `vbm-impact` and `vbm-card` not yet written in Lean) |

---

## (l) Tenancy, Cloud, and Onboarding

| Capability | Pointers | Status | Notes |
|---|---|---|---|
| **Multi-tenancy & isolation** | `0055`, `0056`, `0080`; `LungSpec.{Tenant,Deployment}` (unwired); `docs/studies/state-db/schema.md` (RLS) | **SPECIFIED** (`Tenant`, `Deployment` unwired) / **PLANNED** (Postgres RLS) | No tenant isolation or RLS runs in Postgres today (`pool/sql/lung.sql` uses per-host roles `h_<id>`). |
| **Cloud factory execution** | `0055`, `0070`; `docs/studies/cloud-parity/{inventory,slices}.md` (S0–S7) | **PLANNED** / **MISSING** | Needs: Supabase (`pgmq` + `StatePort`), Cloudflare Secrets Store credential broker, R2 evidence + `lake cache`, ClickHouse sink, container image (`linux/amd64`), GitHub App `LandAuthPort`. |
| **One-command onboarding** | `docs/studies/cloud-parity/onboarding.md` (`LungSpec.ServiceDecl`, `lung-onboard`) | **MISSING** | Neither `LungSpec.ServiceDecl` nor `lung-onboard` exists in `spec/` or `impl/`. |

---

## Summary Table: Concern by Status

| Concern | SPECIFIED | BUILT (unwired/off) | WIRED | RUNNING | PLANNED / MISSING |
|---|---|---|---|---|---|
| **(a) Coordination fabric** | `Backlog`, `Pace`, `StewardPlan`, `StewardWakes`, `PlanState` | `BacklogCheck` | `InboxPort`, `AddressedRows` (flagged) | `pgmq` pool queue, leases, heartbeats, `lung-serve`, `lung-dispatch`, `lung-orchestrate` | Project/portfolio/org stewards, `vbm-card` asks, delayed inbox wakes |
| **(b) State** | `PlanState`, `Charter`, `Tenant` | File-backed charter/host/mesh readers | `pool/sql/lung.sql` | Queue/outcomes in Postgres; code/gates in git | `StatePort`, Postgres `schema_migrations`, DB `initiatives`/`items`/`asks`/`allowance_ledger` |
| **(c) Ports & conformance** | `Gateway`, `MemoryPort`, `Deployment`, `FleetView` | `Memory` (off), `TelemetrySpool`/`Ship` (off) | `InboxPort` | Journal, LLM, Python/bwrap jail, Queue, Dispatch, Signer, HTTP/TLS | `StatePort`, `SecretBroker`, `JailPort` (container), `LandAuthPort`, `EvidenceStore`, `pool/conformance.sh` in Tier 1 |
| **(d) Landing & gates** | `Scoreboard`, `ScoreboardFormat`, `Lander` | — | `ReviewTool` (`lung-agent review`) | `land-direct`, `tier1.sh`, `lung-check`, `lung-protected`, `scoreboard.sh`, `land-release` | DB-backed scoreboard floors |
| **(e) Agents** | `MemoryRetain`, `MemoryTools`, `MemoryWiring` | `Lung.Memory` (off) | `Identity` (flagged off) | `lung-agent` core, profiles-as-data, `AGENTS.md`/`SKILL.md` discovery | Judged/reflective memory (`0076`), `being` thread state |
| **(f) Providers & money** | `ProviderProfile`, `ProviderFailover` | `CallProgress` (off) | `Spend`, `LUNG_SPEND` (flagged) | Claim-time `Route` + `Judge`, `Breaker` (racy), `LUNG_FUSE_USD` | Unified `Allowance` & Postgres `allowance_ledger` (`0071`), per-project failover wiring |
| **(g) Safety** | `JudgeShadow` | `JudgeShadow` (off) | `Judge`, `OrchJudge` | `bwrap` jail, `Judge` truth tables, `protected-paths` | `vbm-impact`, `vbm-card`, flag retirement (`0081`), `impact_shadow_all` |
| **(h) Observability** | `FlightRecord`, `Metrics` | `TelemetrySpool`, `SinkClickHouse`, `lung-telemetry` (off) | `HealthReport`, `PoolEvent` | Hash-chained journals, `lung.outcomes` | ClickHouse live shipping, R2 evidence store, `memoryCall` (18th kind) |
| **(i) UI layer** | `Gateway`, `FleetView`, `ChatTrace` | — | `lung-queue fleet-view` / `fleet-publish` | CLI pull verbs (`snapshot`, `outcomes`) | `wasm32` gateway (`vbm-rt` + `vbm-json` migration), Svelte 5 console, Telegram `Away` |
| **(j) Self-loops** | `Strategy`, `Flow`, `RiskOrder`, `Schedule` | — | `lung-queue blocks --requeue` (manual) | Worker build-gate-land loop (human-fed) | Autonomous stewards, `0078` self-healing (`Incident`/`Triage`/`Verify`), `0076` memory loop |
| **(k) Library family** | All 9 vendored libs + `land-ledger` | `vbm-memory` (off) | `vbm-simd`, `vbm-json` (partial) | `vbm-llm`, `vbm-journal`, `vbm-context`, `vbm-work`, `vbm-orchestrator`, `vbm-dispatcher`, `vbm-land` | `vbm-impact`, `vbm-card`, `vbm-strategy`, `vbm-schedule`, `vbm-instructions`, vendoring `vbm-scoreboard` |
| **(l) Tenancy & cloud** | `Tenant`, `Deployment` | — | — | Local 5-host fleet only | Postgres RLS, cloud container workers, R2 Lake cache, `ServiceDecl`, `lung-onboard` |

---

## Ten Largest Gaps Between What Is Claimed and What Runs

1. **No autonomous steward runs (`0053`, `0080`).** `StewardPlan`, `Backlog`, `Pace`, `Charter`, `Strategy`, and `Flow` are proved in `spec/`, but no steward profile, delayed inbox wake, or queue-feeding loop runs; humans and an interactive oversight agent still keep the register and feed the queue by hand.
2. **Operational state still lives in files, not Postgres (`0080`).** Charters (`docs/charters/*.json`), backlogs (`docs/backlog/*.json`), host profiles (`~/.lung/host.json`), identity registries (`mesh.json`), scoreboard baselines (`scripts/scoreboard/*.txt`), and block cursors (`CURSORFILE`) are files; `StatePort`, `PlanState` SQL tables, and `schema_migrations` do not exist yet.
3. **32 env switches, 21 profile keys, and 58 unwired spec modules remain despite `0081-no-feature-flags`.** Core capabilities (`LUNG_SPEND`, `LUNG_SESSION`, `LUNG_OUTCOMES`, `LUNG_MEMORY`, `LUNG_CALL_PROGRESS`, `addressed`, `identities`, `telemetry`) are still behind flags or dead off-paths, while 36 retired/superseded spec modules (~9,020 lines) remain in `spec/`.
4. **Memory is built and OFF—and `0076` forbids enabling it as built.** `vbm-memory` and `Lung.Memory` are tested against mocks, but `0073` recall is unjudged and retain writes verbatim logs; reflective memory (`0076`: `MemoryNote`, `MemoryRecallJudge`, `MemoryReflect`, `MemoryStage`, `MemoryPromote`, `MemoryMeasure`) and `MemoryObs` telemetry are not yet built.
5. **Consequence-gated autonomy (`vbm-impact`) and `vbm-card` are unbuilt (`0081`).** Only study code (`docs/studies/impact/source/`) exists; actions are not yet routed by learned `cut ≤ cap ≤ 3` with 7 constitutive floors and 7-part `DecisionCard`s.
6. **Self-healing (`0078`), self-optimizing, and self-improving loops do not run.** Only manual `lung-queue blocks --requeue` exists; `IncidentSignature`, 8-state `Incident`, `Triage`, `InvestigationBrief`, and `Verify` are not yet in `spec/`.
7. **Per-project provider profiles, failover, and unified allowances (`0071`, `0072`) are unwired.** Every host still shares one ambient Doppler scope (`WorkLaunch.tail`), host-wide `host.json` models, and a racy local `calls.log` call breaker; `allowance_ledger` CAS and `Failover.choose` are not wired.
8. **Telemetry shipping and `FlightRecord` reconstruction are OFF/unbuilt (`0054`, `0070`).** `lung-telemetry` exists, but fleet hosts do not ship to ClickHouse, journals stay on local disks, and `FlightRecord` reconstruction over ClickHouse + R2 is not built.
9. **The shared UI gateway (`wasm32`) and console do not exist (`0065`, `0068`, `gateway.md`).** Ten `LungSpec` pure modules still import `Lean.Data.Json` (linking ~66.5 MiB `libLean.a` into ~80 MB binaries instead of ~2.8 MB, blocking `wasm32`); the Cloudflare Worker gateway, Svelte 5 console, and Telegram adapter are not built.
10. **Cloud parity and one-command onboarding (`0070`, `cloud-parity/`) are missing.** No credential broker, R2 Lake cache adapter, GitHub App `LandAuthPort`, container worker pool, RLS tenancy, `ServiceDecl`, or `lung-onboard` exists; `pool/conformance.sh` still does not run in Tier 1, and `lung-orchestrate` still shells out to `scripts/task`.
