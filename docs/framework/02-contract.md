# Application Framework Contract (Part 2 of 4)

Status: design specification and contract (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.

Depends on Part 1 (`docs/framework/01-inventory.md`), whose strict status vocabulary (**SPECIFIED**, **BUILT**, **WIRED**, **RUNNING**, **PLANNED**, **MISSING**) is used throughout. Every claim about code cites the file where it was observed; external or unbuilt items are marked **PLANNED** or **MISSING** with candour.

**The contract in one sentence.** An application built on this framework supplies its domain specifications, typed service declaration, agent profiles, skills, and port bindings as data; in return it inherits a verified single-core agent runtime, elastic fractal multi-agent coordination, consequence-gated autonomy, shared database state, and trunk-based direct landing—under strict rules it cannot switch off.

---

## 1. What an App Gets Out of the Box (In the Order It Meets It)

An app encounters the framework in five stages, from onboarding to steady-state operation:

| Stage | What the App Meets | What the Framework Provides | Status |
|---|---|---|---|
| **1. Declare & onboard** | Service declaration (`ServiceDecl`), `lung-onboard`, DB schema | Typed declaration validation (tenant, org, portfolio, project, charter, provider profile, secret refs, execution pool); idempotent Postgres hierarchy/charter/RLS setup; initial steward wake (`docs/studies/cloud-parity/onboarding.md`, `0080`) | **MISSING** (`ServiceDecl` / `lung-onboard` not in `spec/` or `impl/`; `Deployment` / `Tenant` **SPECIFIED**, unwired; `pool/sql/lung.sql` **RUNNING**) |
| **2. Repo & landing** | `.land/` (`vbm-land`), `lung-protected`, `scripts/tier1*` | Lock-free optimistic direct landing to `main` (`land-direct`), content-addressed gate reuse (`LAND_REUSE`), inert paths (`LAND_INERT`), release-candidate verification (`land-release --rc`), protected-path read-only jail (`lung-protected`), pin verification (`land-pin verify`) | **RUNNING** (`vbm-land` in `.land/`, `Lung.ProtectedExe` in `lakefile.lean`, `scripts/tier1.sh`) |
| **3. Coordination & stewards** | Queue (`pgmq`), `lung-serve`, `lung-dispatch`, `lung-work`, `lung-orchestrate` | Fractal coordination loop: work items, leases/heartbeats (`120 s` / `30 s`), disjoint backlog selection (`Backlog.select`), 2-strike pace circuit (`Pace.circuit`), plan layer (`goal -> initiative -> item`), delayed inbox wakes, and read-only review (`lung-agent review`) | **RUNNING** (worker/queue/orchestrate loop); **SPECIFIED** (`PlanState`, `Backlog`, `Pace`, `StewardPlan` unwired); **PLANNED** (live stewards) |
| **4. Agent core, safety & money** | `lung-agent`, `vbm-journal`, `vbm-context`, `vbm-llm`, `vbm-impact`, `vbm-card` | One verified agent loop with parallel tool calls, pointer/excerpt context (`VbmContext`), hash-chained signed journal (`VbmJournal`), sandboxed execution (`Jail`), `Judge` truth tables (`0026`), exact picodollar/allowance accounting (`0032`, `0071`), per-project failover (`0072`), and 7-floor consequence-gated autonomy (`0081`) | **RUNNING** (`lung-agent`, `bwrap` jail, `Judge`, `Spend`); **SPECIFIED** (`ProviderProfile`, `ProviderFailover`); **PLANNED** (`vbm-impact`, `vbm-card`, `0071` ledger, `0076` memory) |
| **5. UI, channels & observability** | Gateway (`*.v1` views/commands), Svelte 5/`ui-sdk` console, Telegram, ClickHouse/R2 | 9 canonical JSON views (`fleet.v1`..`chat.v1`), 9 idempotent commands into the one inbox, `Confirmation` machine, `ChatTrace` SSE streaming, `Away` presence filtering (`docs/studies/shared-ui/gateway.md`), and ClickHouse/R2 flight reconstruction (`0054`, `0070`) | **SPECIFIED** (`Gateway`, `FleetView`, `ChatTrace`, `FlightRecord` unwired); **BUILT** (`lung-telemetry` off); **PLANNED** (`wasm32` gateway, console, Telegram) |

---

## 2. The Extension Points (And Nothing Else)

An app extends the framework **only** through five closed mechanisms. Anything outside these five—such as custom agent loops, role-specific driver branches, or out-of-band state files—violates the contract.

| Extension Point | Who Writes It | Language / Format | How It Is Checked | Status |
|---|---|---|---|---|
| **1. Ports** (queue, state, evidence, telemetry, model provider, tool executor, secrets, compute/jail, lander auth, gateway channels, memory) | Platform/infra engineers or app integrators | Lean interface + I/O adapter (`impl/`) or external process/Worker implementing the port contract | **Conformance suite** (must pass with mutant/broken backends rejected, e.g. `Lung.InboxPort.conformance`, `Lung.Jnl.conformance`, `StatePortCheck`, `Gateway` conformance) + trust-ledger entry (`docs/trust-ledger.md`) | **RUNNING** (Journal, Inbox, LLM, Jail, Queue); **PLANNED** (`StatePort`, `EvidenceStore`, `SecretBroker`, `Gateway`) |
| **2. Profiles** (host facts, project charters, agent roles, provider routes, `ServiceDecl`) | App owner / operator | Typed JSON / SQL rows (`host_profiles`, `charters`, `identities`, `ServiceDecl`)—data only, zero code | **Fail-closed Lean decoders** (`ProviderProfile`, `Charter`, `HostCredentials`, `ServiceDecl`) refusing missing required numbers, unsafe `Ref` chars, inline secrets, or empty routes | **BUILT** (file readers); **SPECIFIED** (`ProviderProfile`); **PLANNED** (Postgres `StatePort` tables, `ServiceDecl`) |
| **3. Domain specs & views** (domain state machines, domain invariants, custom `ui-sdk` / console projections) | App domain engineers / app's own worker agents | Pure Lean 4 (`Init` + `vbm-json`, no `Lean.Data.Json`, zero `sorry`/`axiom`) + generated TS types/client (`ConsoleSpec` pattern) | **`lake build` (zero warnings)** + `AxiomGate` + `ClosureGate` + non-vacuity `decide`/`simp` witnesses for conditional theorems + `wasm32`/native vector parity | **RUNNING** (Lean gates in `scripts/tier1.sh`); **PLANNED** (TS/wasm codegen per `gateway.md` §6) |
| **4. Skills & instructions** (workflows, domain disposition, orientation) | App engineers / stewards | Markdown (`AGENTS.md` path-chain stacking, `.agents/skills/*/SKILL.md` with YAML frontmatter) | **`Lung.Instructions` / `InstructionsCheck`** (frontmatter vetting, deterministic path-chain resolution) | **RUNNING** (`impl/Lung/Instructions.lean`, `spec/LungSpec/Instructions.lean`) |
| **5. Gates** (domain build/test/lint checks run before landing) | App engineers (approved by owner when in protected set) | Shell/Lean/language-native commands wired via `.land/land.conf` (`LAND_TEST_CMD`, `LAND_RC_CMD`, `LAND_AFFECTS_CMD`) | **Lander enforcement** (`land-direct` reads `.land/land.conf` from `origin/main`; `LAND_PROTECTED` prevents workers from relaxing the gate that judges them) | **RUNNING** (`.land/land.conf`, `scripts/tier1-clean`) |

---

## 3. Opinions (Inherited Rules) vs. App Configuration

### 3.1 Rules an App Inherits and May Not Switch Off

These framework invariants apply to every app. An app cannot disable them via flags, profile keys, or gate overrides:

1. **One agent core; roles are data (`0006`, `0028`):** Every agent runs the same verified loop. No role-specific driver branches.
2. **Code decides; a model judges; no heuristics over prose (`0026`, `AGENTS.md`):** Deterministic transitions live in `spec/`; ambiguity goes to `Judge` returning typed enums/permille values. No regex, keyword lists, or prose log parsing in any language.
3. **Every trigger is an inbox message; all operational state lives in shared Postgres (`0029`, `0080`):** No local state files, spools, or cron-driven agent loops. Fail closed when Postgres is unreachable. ClickHouse is write-only analytical output.
4. **No feature flags (`0081-no-feature-flags.md`):** No boolean switches selecting between two implementations of the same behaviour. Land unwired `spec/` first, then one wiring commit that deletes what it replaces; rollback is `git revert`.
5. **No arbitrary caps of our own (`docs/limits.md`):** Never truncate model reads/outputs (use pointers + `recall`) and never invent turn/token/day caps. Only named machine/money protections (`fusePico`, `wallSeconds`, `calls_per_hour`, `claim_reserve_gb`) exist, supplied as project/host data.
6. **Consequence-gated autonomy & non-approval by silence (`0081-consequence-gated-autonomy.md`):** The 7 constitutive floors (`floor-protected-path`, `floor-credential`, `floor-unrecoverable`, `floor-outside-project`, `floor-cap`, `floor-rule-meaning`, `floor-commitment`) and `unassessed` actions always route to `human`. Silence never approves (`wait` or `decline_and_park`).
7. **Builder/runtime separation & tenant isolation (`0056`):** A builder never holds runtime/customer credentials; a runtime agent never edits code; tenant boundaries are enforced by RLS (`StatePort`) and `Tenant` theorems.
8. **Core first, then family, then product (`0062`):** Use Lean `Init`/`Std` first (`Rat`, `List.mergeSort`, `Std.Time`), then `vbm-*` family libraries, keeping only domain-specific specs in the app.
9. **Protected gate & trunk-based landing (`0012`, `0019`):** Workers cannot modify `.land/*`, signing keys, or `LAND_TEST_CMD` (`exit 12`).
10. **Project orientation by construction (`LungSpec.ProjectAdmission`):** Every project is oriented by construction: `Problem Statement -> Goals -> Initiatives/Strategies -> Causal Chains` (`restsOn` / `unlocks`). An app cannot become a project without a non-empty problem statement, at least one goal (with non-empty slug, title, and metric), initiatives linked to valid goals in that project, and acyclic causal links (`admitProject` fails closed).

### 3.2 `AGENTS.md` Rules: Framework vs. Lung-Specific

Today's `AGENTS.md` mixes framework-wide rules with rules specific to `lung` developing itself (`docs/studies/vendoring-lung/README.md` §4 notes an app must not inherit lung's own rules by accident):

| Rule in Today's `AGENTS.md` | Scope | Notes for Apps |
|---|---|---|
| Code decides / model judges / no heuristics | **Framework** | Mandatory for all apps (control plane & app logic). |
| Generic & open source (no machine/person/product names in code) | **Framework** | Mandatory for framework/family; an app's own domain specs may name its domain concepts, never machine names or secrets. |
| Core first, family, then product (`0062`) | **Framework** | Applies to Lean-using apps; non-Lean apps consume compiled binaries/wasm and generated TS. |
| No feature flags (`0081`), no caps (`docs/limits.md`), all state in DB (`0080`) | **Framework** | Mandatory across all apps. |
| Worktree + `land-direct` + `LAND_INERT` + `land-release --rc` | **Framework** (via `vbm-land`) | Inherited by any `software_forge` project using `vbm-land`. |
| `scripts/scoreboard.sh`, `ClosureGate`, `docs/verified-map.md`, `0.28` handler ratio | **Lung's own** (optional for apps) | Lung's self-verification metrics; non-Lean apps use their own `LAND_TEST_CMD` and `LAND_RC_CMD`. |
| `mise.toml` Lean 4.35.0 tarball, `substrate/http.c` OpenSSL, `vendor/` 9 libs | **Lung's own** | Required to build `lung` itself, not required for a TypeScript/SQL app vendoring `.lung/` binaries (`vendoring-lung/README.md` §5.5). |

### 3.3 What an App May Configure (Data Only)

An app configures only typed data in `ServiceDecl`, `charters`, `host_profiles`, and `.land/land.conf`:
- **Tenancy & hierarchy:** `tenant`, `organisation`, `portfolio`, `project` (`slug`, `kind`, `repository.url`, `default_branch`, `areas`).
- **Governance & limits:** `owner_principal`, `budget` (`amount_pico`, `window_s`), `stall_window_s`, `autonomy_cap` (`0..3`), `silence_default` (`wait` | `decline_and_park`), `fuse_pico`, `wall_seconds`.
- **Providers & allowances:** ordered `providers` (`kind`, `credential` reference, `allowance` unit/grant/period/source/overage/floor), per-class `Route` (`fast`, `everyday`, `frontier`, `routeDefault`).
- **Execution & gates:** `pool_kind` (`cloud_container` | `local_fleet`), `gate_command`, `LAND_RC_CMD`, `LAND_INERT`, `steward` identity/profile/memory banks, and host capacity (`claim_reserve_gb`, `scope_slice`).

---

## 4. Stability Promises

### 4.1 Public API Surfaces

| Surface | Contract & Location | Current Status |
|---|---|---|
| **Gateway views & commands** | 9 canonical JSON views (`fleet.v1`..`chat.v1`), 9 typed commands (`POST /v1/commands`), `Refusal` enum, `ChatTrace` SSE stream (`docs/studies/shared-ui/gateway.md`) | **SPECIFIED** (`Gateway`, `FleetView`, `ChatTrace` unwired); TS codegen **PLANNED** |
| **Plan & state schema** | Postgres tables (`goals`, `initiatives`, `items`, `asks`, `decisions`, `charters`, `allowance_ledger`, `lung.sent`/`outcome`) + `StatePort` (`docs/studies/state-db/schema.md`) | **RUNNING** (`pool/sql/lung.sql`); **PLANNED** (`plan.sql`, `pgroll` `0082`) |
| **Profile & declaration format** | `ServiceDecl`, `ProviderProfile`, `HostProfile`, `WorkProfile`, `vbm-work` `Outcome` alphabet (`0072`, `onboarding.md`, `vendoring-lung` §5.2) | **RUNNING** (`vbm-work`, `WorkProfile`); **SPECIFIED** (`ProviderProfile`); **MISSING** (`ServiceDecl`) |
| **Port contracts** | `LogPort` (`Persist.lean`), `ToolPort`, `InboxPort.Backend`, `VbmDispatcher.Pool.Store`, `StatePort`, `TelemetrySink`, `EvidenceStore`, `LandAuthPort` | **RUNNING** (Journal, Inbox, Tool, Queue); **PLANNED** (State, Telemetry, Evidence, LandAuth) |
| **Library family signed releases** | Annotated signed git tags `<name>/vX.Y.Z` in `witt3rd/vbm` + `tree_sha256=` verified by `land-pin` (`.land/pins.lock`) and `MANIFEST.sha256` for binaries | **RUNNING** (for 9 `vbm-*` libs); **MISSING** (binary release pipeline for `lung` itself, `vendoring-lung` §5.1) |

### 4.2 Versioning, Deprecation, and Migration

- **SemVer & pre-1.0 rule (`release-a-library`):** Before `1.0.0`, any consumer-visible change (new required field, renamed enum/verb, changed view schema or exit code) is a **minor** bump (`0.X.0`) with a `CHANGELOG` entry; internal fixes are **patch** bumps (`0.X.Y`).
- **Schema migrations via `pgroll` (`0082`):** Postgres operational tables use `pgroll` (`pool/migrations/NNNN_<name>.json`) with transaction-local `search_path` selected by each binary's compiled `StatePort.schemaVersion`. Expand-and-contract serves old and new binaries concurrently over dual-write versioned views; non-additive drops are flagged `floor-unrecoverable` (`state-db/schema.md` §5.3). *(Status: **PLANNED**; `pgroll` binary not yet verified in `pool/plan-conformance.sh`.)*
- **Queue SQL compatibility (`vendoring-lung` §5.4):** `lung.sql` moves via expand-then-contract over two releases (`N` adds beside `N-1`; `N+1` drops), checked by `[min, max]` `schema_version` at connect.
- **Cost of a breaking change to an app:** An app pins exact commits/hashes in `.land/pins.lock`. A breaking release never breaks an app silently; upgrading is an explicit pin-bump commit through the app's own `land-direct`, where `land-pin verify` + generated TS types/Lean compiler + `pgroll` fail closed on any incompatibility.

---

## 5. What Is Deliberately Not Included (and Why)

| Excluded Capability | Why Excluded |
|---|---|
| **Human PR review & merge queues** | Replaced by `land-direct` optimistic concurrency + Tier 1 gates + read-only `lung-agent review` (`0012`, `0020`, `0031`). Human review bottlenecks autonomous throughput. |
| **Host-local file state, spools, & cron timers** | Replaced by shared Postgres + `pgmq` visibility-delay wakes (`0080`). Local files split truth across ephemeral hosts and break failover/auditability. |
| **Feature flags & rollout toggles** | Explicitly banned (`0081-no-feature-flags.md`) because parallel paths accumulate dead code and block deletions. |
| **Arbitrary numeric limits (turn caps, byte truncation, day windows)** | Explicitly banned (`docs/limits.md`): truncation caused 121x re-reads in measured runs. Only money/machine protections and measured project cadences are permitted. |
| **Prose-parsing heuristics & keyword routers** | Banned across all languages (`AGENTS.md`, `0026`): brittle and unverifiable. Ambiguous text goes to `Judge` or typed JSON decoders. |
| **Framework-owned UI components or direct-DB web backends** | The framework provides the gateway contract (`*.v1`) and generated TS client; apps own their domain UI (`0065`, `gateway.md` §0). |
| **Direct secret storage in git, DB rows, or agent env** | Secrets live in the operator's secret store or runtime broker (`0070`, `0072`) and are referenced by safe `Ref` names only. |
| **macOS / Windows worker jails** | Worker sandboxing (`bwrap`, `systemd --user` cgroups) and cloud microVMs target Linux (`vendoring-lung` §1.2). Non-Linux hosts are dev/UI clients only. |

---

## 6. Candid Comparison: Agent Library vs. Workflow Engine vs. Web Framework

| Dimension | Agent Library (e.g. AI SDK / LangGraph) | Workflow Engine (e.g. Temporal / Inngest) | Web App Framework (e.g. Rails / Next.js) | This Framework (`lung` + `vbm-*`) |
|---|---|---|---|---|
| **Primary abstraction** | Prompt/tool loop & message arrays | Durable step execution & retries | HTTP routes, ORM, SSR/UI rendering | Fractal multi-agent coordination, typed inbox/outcomes, proved state machines |
| **Verification & safety** | Runtime schemas (Zod) & unit tests | Replay determinism & timeouts | Type systems & integration tests | **Lean 4 proofs** (`0 sorry`), fail-closed `Judge` truth tables, 7-floor `vbm-impact` |
| **Multi-agent & self-building** | Ad-hoc multi-agent graphs | Manual parent/child workflows | None | **Native**: one core, `steward -> item -> review -> land-direct` self-loops |
| **State & durability** | Ephemeral or app-supplied DB | Engine-managed event history | App-managed SQL + migrations | **Shared Postgres + `pgmq` + `pgroll`** (`0080`, `0082`) + hash-chained journals (`vbm-journal`) |
| **What it borrows** | Streaming UI protocol (`x-vercel-ai-ui-message-stream: v1` in `gateway.md` §3) | Durable replayable execution, idempotency keys, lease heartbeats | Opinionated conventions, one-command onboarding, schema migrations | Combines all three under formal specification |
| **Where those are better** | **Rapid prototyping & broad ecosystem**: 5-minute setup, hundreds of community integrations, runs on macOS/Windows laptops | **Mature polyglot SDKs & managed cloud**: battle-tested SDKs in TS/Go/Python/Java without Lean toolchain | **Rich UI, auth, & ecosystem**: mature ORMs, CSS/component ecosystems, zero-friction web DX | Requires Lean 4 for core/spec extensions, Linux for worker jails, and is still **PLANNED**/**MISSING** on `StatePort`, `ServiceDecl`, `vbm-impact`, and `wasm32` UI |

---

## 7. The App's Relation to the Framework's Own Repository

An app repository and the framework (`lung` + `vbm` + `vbm-land`) remain **strictly separate repositories** (`0056`, `vendoring-lung/README.md`):

1. **Vendored and pinned, never fetched at build time:**
   - **Lean apps** vendor `vbm-*` libraries from `witt3rd/vbm` under `vendor/<name>/` at signed tags `<name>/vX.Y.Z` (locked in `.land/pins.lock`, verified offline by `land-pin verify`).
   - **Non-Lean apps** (e.g. TypeScript/SQL) vendor `.lung/` (manifests, SQL, skills, scripts—not the 76 MB `vendor/` proof sources or 483 MB binaries) and `.land/` (`vbm-land`), fetching platform binaries by `sha256` from `MANIFEST.sha256` at host roll (`vendoring-lung/README.md` §2).
2. **Read-only in the app repository:**
   - `.land/*` and `.lung/*` (or `vendor/*`) are in `LAND_PROTECTED` and mounted read-only by `lung-protected` inside worker jails (`vendoring-lung` §3.2 flags a current gap: `ProtectedPlan` must read `.land/land.conf` as well as `scripts/land.conf`).
   - An app's agents never patch the framework locally. Bugs or new general capabilities are sent upstream to the framework's queue (or `witt3rd/vbm` areas per `0062`), landed through the framework's own gates, signed, and consumed by the app as a pin bump.
3. **Areas and disjointness (`0067`):**
   - In `witt3rd/vbm`, each `lib/<name>/` directory is an independent area with acyclic downward dependencies (`modular-factoring/synthesis.md` §3.2).
   - In an app repository, `.land/` areas partition domain specs, UI, and infra so concurrent workers stay disjoint and `LAND_REUSE=1` avoids redundant re-validation.
4. **Release-candidate parity (`land-release --rc`):**
   - Framework releases run uncached `LAND_RC_CMD` (`tier1-clean`, `scoreboard.sh --check`, `cgate.py`) before tagging; apps consume only signed, RC-verified releases.

---

## Unverified Claims & Open Gaps

- `docs/plan/70-components.md` and `witt3rd/vbm/lib/*/card.toml` are absent/unreachable in this sandbox; library family stability promises rely on `.land/pins.lock`, `docs/decisions/0035`–`0038`, `0062`, and `docs/studies/modular-factoring/synthesis.md`.
- `ServiceDecl`, `lung-onboard`, `StatePort`, `vbm-impact`, `vbm-card`, `pgroll` integration, and the `wasm32` UI gateway are **PLANNED** or **MISSING**; their contracts above describe the accepted/studied designs, not running code.
- `vendoring-lung/README.md` §3.2 notes that `lung-protected` (`ProtectedMain.lean`) does not yet read `.land/land.conf` directly and no binary release pipeline (`VERSION`, `MANIFEST.sha256` upload) exists yet for `lung` itself.
