# Application Framework Roadmap, Gaps, and Onboarding (Part 4 of 4)

> Historical gap analysis. Use the [Lung roadmap](../../ROADMAP.md) for current priorities and completion criteria.

Status: roadmap and gap analysis (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.

Depends on Part 1 (`docs/framework/01-inventory.md`), Part 2 (`docs/framework/02-contract.md`), and Part 3 (`docs/framework/03-architecture.md`), whose strict status vocabulary (**SPECIFIED**, **BUILT**, **WIRED**, **RUNNING**, **PLANNED**, **MISSING**) is used throughout. Every claim about code cites the file where it was observed; external or unbuilt items are marked with candour.

---

## 1. Priority Order: Local Fleet First, Then First Product, Then Second Product

The roadmap does not treat framework packaging as an abstract side project. It follows the owner's operational priority order (`0041`, `0055`, `0061`, `0070`, `docs/studies/shared-ui/plan.md` §0, `docs/studies/cloud-parity/slices.md` §1):

1. **Stage A — Local fleet healthy, DB-backed, flag-free, and self-observing (here first):**
   - Retire behaviour-switching flags and retired spec modules (`0081`, `docs/studies/flags-retirement/slices.md`).
   - Move operational state into shared Postgres (`0080`, `docs/studies/state-db/plan.md` Phases A–C), deleting file-backed charters, backlogs, host/mesh JSON, and local cursors in the same slice as each import.
   - Ship the local read-only oversight UI (`docs/studies/shared-ui/plan.md` Slices 1a–1c) and shrink binaries off `Lean.Data.Json` (`docs/studies/binary-diet/slices.md` A1–A5, W1–W7).
   - Run the project steward in shadow mode (`docs/studies/self-governance/handover.md` Slice 0) before graduating queue-feeding and block triage on measured evidence.

2. **Stage B — First product building and running in the cloud (`0070`, `docs/studies/cloud-parity/slices.md` `S0`–`S5`):**
   - Provision managed Postgres + `pgmq`, ClickHouse, object storage, model provider workspace, GitHub App, and root secret store (`S0`).
   - Run identical `StatePort` + `pgmq` migrations against managed Postgres (`S1`).
   - Stand up the Credential Broker Worker and native `TelemetrySink` / `EvidenceStore` (`S2`), then run one real item end-to-end in a pinned `linux/amd64` container with object-store Lake cache and `LandAuthPort` (`S3`).
   - Deploy the `wasm32` UI gateway + console (`S4`), then graduate the autonomous project steward, `vbm-impact` / `vbm-card`, reflective memory (`0076`), and self-healing (`0078`) (`S5`).

3. **Stage C — Second product onboarded in a day (`S6`–`S7`, `docs/studies/vendoring-lung/README.md`):**
   - Separate framework `AGENTS.md` rules from `lung`'s own self-hosting rules (`vendoring-lung/README.md` §4).
   - Fix foreign-repo assumptions in `lung-protected` (`.land/land.conf`), `scripts/task` (Lean toolchain optional), and `pool/loop` (no `git pull` on vendored `.lung/`).
   - Stand up `lung`'s own binary release pipeline (`VERSION` `0.1.0`, `.lung/` distribution tree, `MANIFEST.sha256`, signed tags).
   - Implement `LungSpec.ServiceDecl` and `lung-onboard <service.json>` (`S6`), then onboard a second independent product from data alone (`S7`)—proving the "rule of two" (`0062`) before calling the framework general for external users.

---

## 2. Ordered List of Gaps (What Must Be True to Build an App in a Day)

This table orders Part 1's ten largest gaps alongside the contract and packaging gaps exposed in Part 2 (§4.1, §7) and `docs/studies/vendoring-lung/README.md` (§3.2, §5). Every gap has a ~150-line first slice following `0081-no-feature-flags.md` (branch by abstraction: unwired `spec/` first, then one wiring commit that deletes what it replaces; zero feature flags).

| Order | Gap (from Part 1 & Part 2) | Current Status | First Slice (~150 lines, Branch by Abstraction + Deletion) | Dependencies | Owner-Gated Decisions | Initiative Joined |
|---|---|---|---|---|---|---|
| **1** | **Flag & dead-spec retirement (Part 1 #3; `0081`)** — 32 env switches, 21 profile keys, 58 unwired spec modules. | **PLANNED** (`flags-retirement/slices.md`) | `rf-d3` / `rf-d4`: delete retired chief/steward specs (`19` modules + `9` suites) or live stale env switches (`5` switches + `EditSteer.lean`). Pure deletion, zero flags added. | None (unblocks clean closures for every later slice). | Phase 4 `[OWNER]` switches (`rf-o1`–`rf-o11`: shadow judge, `CallProgress`, `LUNG_MEMORY`, `telemetry`, `addressed`, `identities`, `oauth_dir`, `scope_slice`, `steward`, `Tenant`) | `flags-retirement` (`0081`) |
| **2** | **Operational state in shared Postgres (Part 1 #2; `0080`)** — charters (`17` files), backlogs, host/mesh JSON, `CURSORFILE`, and scoreboard floors still live in files. | **SPECIFIED** (`PlanState`) / **PLANNED** (`StatePort` **MISSING**) | `state-db/plan.md` Slice 1: land `LungSpec.Migrations` + `LungSpec.Decisions` + `pool/sql/001_hierarchy_decisions.sql` (`StatePort` plan/decision primitives), deleting draft SQL outside `pool/sql/`; followed by Slice 2 (`I1`–`I4` import + delete `docs/charters/*.json` and `docs/backlog/`). | Gap 1 (Phase 1 deletions clean up `Asks`/`Chief*` collisions). | **O1** (`scripts/scoreboard/*.txt` vs. Postgres `scoreboard_floors`), **O2** (initial hierarchy & `goals.target`), **O3** (managed Postgres tier/provider) | `state-db` (`0080`, `0082` `pgroll`) |
| **3** | **Local oversight UI & `wasm32` binary diet (Part 1 #9; `0065`, `0068`)** — 10 pure `LungSpec` modules pull `Lean.Data.Json` (~80 MB binaries, blocking `wasm32`); gateway and console not built. | **SPECIFIED** (`Gateway`, `FleetView`) / **PLANNED** (`ui/` **MISSING**) | **Parallel tracks:** (a) `binary-diet` **A1**: replace `import LungSpec` with `import LungSpec.Actor` in `Lung.Runtime` (drops `skeleton` 119.7 MB -> ~2.8 MB, deleting umbrella dep); (b) `shared-ui` **1a/1b**: add `RegisterView.toJson` (`--json` on `lung-queue register`) + read-only local `fleet.v1`/`decisions.v1` gateway, retiring ad-hoc `jq` shell scripts. | Gap 2 (`lung.goals`/`initiatives`/`asks` in Postgres). | Gateway bind host/port & scoped DB role; **D-UI1** (who reads raw journals in `chat.v1`/`flight.v1`) | `binary-diet` + `shared-ui` (`0065`, `0068`) |
| **4** | **Autonomous project steward & queue feeding (Part 1 #1; `0053`)** — `StewardPlan`, `Backlog`, `Pace`, `Strategy`, `Flow` unwired; humans feed queue. | **SPECIFIED** (unwired) / **PLANNED** | `handover.md` **Slice 0**: wire `StewardPlan` + `StewardWake` + `StewardReport` in shadow mode over `StatePort` (`pgmq` `outcomeWake` + delayed `timerWake`), deleting legacy `Asks.lean`/`Wake.lean` and manual markdown work registers. | Gap 2 (`StatePort` + `plan.sql`), Gap 3 (read-only register view). | **D-ORD1** (`goals` weights), **D-CHAN1** (channel & `card_budget`), **D-SOAK1** (shadow graduation criteria) | `self-governance` (`0053`, `0059`) |
| **5** | **Per-project provider profiles, failover & unified allowances (Part 1 #7; `0071`, `0072`)** — host-shared secret scope, host-wide `host.json` models, racy `calls.log`. | **SPECIFIED** (`ProviderProfile`, `ProviderFailover`) / **PLANNED** (`allowance_ledger`) | Land `LungSpec.ProfileResolve` + `allowance_ledger` CAS (`StatePort`), then one wiring commit in `lung-dispatch`/`lung-work` deleting `WorkLaunch.tail`, host-wide `classes` fallbacks, and `$LUNG_HOME/calls.log`. | Gap 2 (`StatePort` `project_providers` & `allowance_ledger`). | **D-OR2** (per-project fuses, allowance floors, and reset policies) | `provider-profile` (`0071`, `0072`) |
| **6** | **Telemetry shipping & `FlightRecord` reconstruction (Part 1 #8; `0054`, `0070`)** — `lung-telemetry` off in fleet; journals stay on local disks; `FlightRecord` unbuilt. | **BUILT** (spool/shipper off) / **SPECIFIED** (`FlightRecord`) | Provision ClickHouse `INSERT`-only user (`0070`) + wire `TelemetrySink` / `EvidenceStore` (object-store chunked upload), deleting host-only unshipped journal assumptions and `telemetry` off-branches (`rf-o5`). | Gap 1 (`rf-o5`), Gap 5 (credential broker or scoped CH/store creds). | **D-CH1** (ClickHouse user & right-sizing), **D-RET1** (CH `ttl_days` & evidence retention) | `cloud-parity` (`S0`, `S2`) + `telemetry` |
| **7** | **Consequence-gated autonomy (`vbm-impact`) & `vbm-card` (Part 1 #5; `0081`)** — only study code exists; actions not gated by `cut <= cap <= 3` or 7 floors. | **PLANNED** (study source in `docs/studies/impact/source/`) | Port `VbmImpact.{Risk,Learn,Shadow,Explain}` and `VbmCard.{Types,Lifecycle,Budget}` into `witt3rd/vbm` (`0` `sorry`), then wire shadow-rating over `StatePort` (`impact_*` tables) for self-healing & protected-path changes, deleting static charter `"autonomy"` lists. | Gap 2 (`StatePort` `asks`/`impact_*` tables), Gap 4 (steward shadow loop). | **D-IMP1** (initial `autonomy_cap` per action class, `min_frontier_evidence`, `silence_default`) | `impact` (`0081`) |
| **8** | **Reflective, judged memory (Part 1 #4; `0076`)** — `Lung.Memory` is built and off; `0076` forbids enabling unjudged recall/verbatim retain. | **BUILT** (`0073` unjudged, **OFF**) / **PLANNED** (`0076`) | `memory-integration` **S0 + S1**: fix `MemoryRetain.postText` redaction parity and land unwired `LungSpec.MemoryObs` + `TelemetryEvent.Kind.memoryCall`, followed by `0076` `MemoryRecallJudge` / `MemoryReflect` before removing `LUNG_MEMORY`. | Gap 6 (ClickHouse migration `0002` for `memoryCall`), Gap 1 (`rf-o4`). | Owner rung approvals (`memory-integration/slices.md` ladder 1–6) | `memory-integration` (`0073`, `0076`) |
| **9** | **Self-healing loop (Part 1 #6; `0078`)** — manual `lung-queue blocks --requeue` only; `IncidentSignature`/`Incident`/`Triage`/`Verify` missing. | **WIRED** (manual requeue) / **MISSING** (`spec/` `Incident*`) | Land `LungSpec.Incident` (8-state machine + `IncidentSignature`) and `Triage.decide` truth table over `outcomeWake`, deleting `CURSORFILE` and manual `blocks --requeue` cron/habits (`state-db` Slice 5). | Gap 2 (`StatePort` `incidents`), Gap 4 (`outcomeWake`), Gap 7 (`vbm-impact` for fix routing). | **D-SOAK1** (soak criteria for autonomous triage vs. `mustAskOwner`) | `self-healing` (`0078`) |
| **10** | **Cloud parity & runtime isolation (Part 1 #10; `0070`)** — no credential broker, object-store Lake cache, container worker, GitHub App `LandAuthPort`, or Postgres RLS. | **PLANNED** / **MISSING** | **S2/S3 walking skeleton:** Credential Broker Worker (per-run model key + GitHub App <=10m token) + pinned `linux/amd64` worker container + object-store `lake cache` + `LandAuthPort`, deleting ambient secret-manager hardcoding and host SSH requirement. | Gap 2 (managed `StatePort` + RLS), Gap 5 (provider profiles), Gap 6 (CH + evidence sinks). | **D-CF1** (edge account/token), **D-SB1** (managed Postgres ref), **D-OR1** (model workspace), **D-GH1** (GitHub App), **D-COMP1** (Containers spike approval) | `cloud-parity` (`S0`–`S3`) |
| **11** | **Framework packaging, `lung-protected` `.land/` fix, & `AGENTS.md` split (Part 2 §3.2, §4.1, §7; `vendoring-lung`)** — `lung` has no `VERSION`/binary release pipeline, `lung-protected` ignores `.land/land.conf`, `scripts/task` requires Lean, and `AGENTS.md` mixes framework & `lung` rules. | **MISSING** (release pipeline) / **BUILT** (broken for foreign repos) | (a) `LungSpec.ProtectedPlan`: read `.land/land.conf` in addition to `scripts/land.conf` (deleting the `scripts/land.conf`-only assumption); (b) split framework `AGENTS.md` rules from `lung`-self-hosting rules; (c) add `LungSpec.ReleaseManifest` + `VERSION` `0.1.0` + `MANIFEST.sha256` distribution tree (`.lung/`). | Gap 3 (slim ~3 MB binaries make distribution practical), Gap 10 (`LandAuthPort` / broker). | Release signing key custody & artifact mirror URL; `vbm-land` destination dir support (`land-pin vendor` -> `.lung/`) | `vendoring-lung` + `modular-factoring` |
| **12** | **One-command onboarding & second product (Part 1 #10, Part 2 §1; `onboarding.md`)** — `ServiceDecl`, `lung-onboard`, and second-product validation do not exist. | **MISSING** | Land `LungSpec.ServiceDecl` (fail-closed decoder) + `lung-onboard <service.json>` (preflight probes, transactional Postgres/RLS/charter/steward/impact seeding, initial `timerWake`, `--deactivate`), deleting manual SQL/checklist onboarding runbooks. | Gaps 2, 4, 5, 7, 10, 11. | **D-PROD2** (8 onboarding answers for the second product, `onboarding.md` §4) | `cloud-parity` (`S6`–`S7`) |

*(Notes: `pool/conformance.sh` moving into Tier 1 and replacing `scripts/task` inside `lung-orchestrate` (`docs/temporary.md`) close as part of Gaps 2 and 10. In Gap 3, `binary-diet` migrates `skeleton` -> `lung-work` -> `lung-judge-report` -> `lung-telemetry` -> `lung-queue` -> `lung-dispatch` -> `lung-serve` -> `lung-orchestrate` -> `lung-sim` -> `lung-agent` -> `lung-check`.)*

---

## 3. Documentation and Onboarding Surface (App-in-a-Day Path)

For someone else to build a domain app on this framework in a day—without reading 80+ historical decisions—the documentation and scaffolding surface must separate **framework consumer docs** from **`lung` internal engineering docs**.

### 3.1 The "Build an App in a Day" Path (Init to Deployed Domain View)

1. **One-time account & infrastructure setup (operator, ~30 min):**
   Provision Postgres (with `pgmq` and `pgvector`), ClickHouse, object storage, model provider workspace, GitHub App (for `software_forge` projects), and root secret store (`docs/studies/cloud-parity/onboarding.md` §3).
2. **Scaffold the app repository (`lung-onboard init` / template, ~15 min):**
   Create the repo with `.land/` (`vbm-land`), `.lung/` (pinned manifest + SQL + skills, no 483 MB binaries in git), `service.json` (`ServiceDecl`), `AGENTS.md` (framework rules + domain disposition only, never `lung`'s own `0.28` handler-ratio rules), and `.land/land.conf` (`LAND_TEST_CMD`, `LAND_RC_CMD`, `LAND_INERT`, areas).
3. **Declare and onboard (`lung-onboard --decl service.json`, ~5 min):**
   Read-only preflight checks DB schema checksums, secret-broker refs, and repo access; one transaction seeds `tenants -> organisations -> portfolios -> projects -> charters -> impact_policy`, binds the scoped DB role + RLS, and enqueues the initial steward `timerWake` (`idempotency_key = "onboard:<project_slug>:v1"`).
4. **Author domain spec, migrations, and views (~2–4 hours):**
   - Domain state machine in `spec/` (Lean 4 over `Init` + `vbm-json`, zero `sorry`) or domain SQL + TS handlers, plus `pool/migrations/NNNN_<name>.json` (`pgroll`, `0082`).
   - Generate `types.generated.ts`, `client.generated.ts`, and `vectors.generated.json` (`docs/studies/shared-ui/gateway.md` §6).
   - Mount `@lung/ops-ui` (optional admin ops panel, extracted after local fleet Slices 1–7) + domain Svelte 5/`ui-sdk` routes talking only to the gateway (`*.v1` views and `POST /v1/commands`).
5. **Run the first autonomous loop & inspect (~1 hour):**
   Submit an item via `POST /v1/commands` (`submit`) or let the project steward wake; observe `fleet.v1`, `queue.v1`, `flight.v1`, and `decisions.v1` in the console; answer the first `DecisionCard` via web or Telegram (`Away`); verify `land-direct` lands the change.

### 3.2 Reference Documentation Needed (Minimum Cohesive Set)

| Document (Target Location) | Audience | What It Covers (and What It Replaces) |
|---|---|---|
| **`docs/framework/quickstart.md`** | App developer | The 5-step day-1 path above, prerequisites (Linux worker, Postgres+`pgmq`), and working `operational_no_repo` + `software_forge` examples. |
| **`docs/framework/service-decl-reference.md`** | App operator / dev | Every field of `ServiceDecl`, `ProviderProfile`, `Charter`, `HostProfile`, and `.land/land.conf`, with exact fail-closed refusal codes. |
| **`docs/framework/ports-and-extensions.md`** | Platform / domain engineer | The 5 closed extension points (Ports, Profiles, Domain Specs/Views, Skills, Gates), conformance suite requirements, and `pgroll` expand-contract rules. |
| **`docs/framework/ops-and-safety.md`** | Operator / owner | The 7 constitutive floors (`vbm-impact`), `DecisionCard` (`vbm-card`), `impact_shadow_all` kill switch, credential broker security model, and `flight.v1` debugging. |
| **`docs/framework/release-and-compat.md`** | App maintainer | Pinning `.land/` and `.lung/`, `MANIFEST.sha256` verification, `[min, max]` SQL compatibility, and upgrading safely via `land-pin`. |

### 3.3 What a Template or Scaffold Command Writes (`lung-onboard init` / Repo Template)

| Path Written | Purpose | Source / Status |
|---|---|---|
| `.land/land.conf`, `.land/pins.lock`, `.land/land.signers` | Direct landing config (`LAND_TEST_CMD`, `LAND_RC_CMD`, `LAND_PROTECTED=".land/* .lung/*"`, areas) + pinned `vbm-land` & `lung` | **RUNNING** (`vbm-land`); `lung` pin **MISSING** |
| `.lung/PIN`, `.lung/MANIFEST.sha256`, `.lung/sql/`, `.lung/scripts/` | Verified binary manifest (no 483 MB binaries in git), queue/plan SQL, and vendorable worker scripts | **MISSING** (`vendoring-lung/README.md` §2.1) |
| `service.json` (`ServiceDecl` template) | Typed tenant/org/portfolio/project, charter (`budget`, `fuse_pico`, `wall_seconds`, `autonomy_cap`, `silence_default`), provider routes, secret refs, steward, execution pool | **MISSING** (`onboarding.md` §1) |
| `AGENTS.md` + `.agents/skills/` | Framework-only rules (code decides/model judges, DB state, no flags, no arbitrary caps) + domain starter skill; excludes `lung`-internal rules | **PLANNED** (needs split from `lung`'s `AGENTS.md`) |
| `pool/migrations/0001_domain_init.json` | Starter `pgroll` migration for app domain tables | **PLANNED** (`0082`) |
| `ui/` (minimal Svelte 5 + `ui-sdk` + `@lung/ops-ui` mount) | Starter domain view + `/admin/ops` mount wired to generated gateway client | **PLANNED** (`shared-ui/plan.md`) |

### 3.4 Minimal Embedding Interface (Non-Lean vs. Lean Apps)

From `docs/studies/vendoring-lung/README.md` §5.5 and `docs/studies/shared-ui/plan.md` §3:
- **Non-Lean app (e.g. TypeScript/SQL):** Vendors `.lung/` + `.land/`, fetches stripped ~3 MB platform binaries by `sha256` from `MANIFEST.sha256` at host roll, runs `pool/migrations/` via `pgroll`, and consumes `types.generated.ts` / `client.generated.ts` + `@lung/ops-ui`. Requires **zero** Lean toolchain on app developer machines or workers.
- **Lean-extended app:** Additionally vendors `vendor/vbm-*` from `witt3rd/vbm` under `.land/pins.lock` and compiles domain `spec/` modules (over `Init` + `vbm-json`, no `Lean.Data.Json`) into `wasm32` gateway handlers and native binaries.

---

## 4. Risks of Calling It an Application Framework (and Checks on Each)

| Risk | How It Fails | Concrete Check / Guardrail |
|---|---|---|
| **1. Over-generalising before the second user** | Abstracting specs, UI components, or `ServiceDecl` fields for hypothetical third/fourth apps before a second real product runs on it—creating unused indirection and bloated `vbm-*` libraries. | **Rule of two (`0062`) & cohesion (`0063`):** Keep new abstractions `incubating` inside `lung` or the first product until a **second independent consumer** (the second product + standalone local fleet app) uses them unchanged. Gate `Stage C` extraction on onboarding the second product (`S7`). |
| **2. Promises we cannot keep** | Advertising cloud tenancy, `wasm32` UI, reflective memory, or `vbm-impact` autonomy as "ready" when they are **PLANNED** or **MISSING**, causing an adopter to hit unbuilt boundaries or broken scripts (`lung-protected`, `scripts/task` requiring Lean). | **Strict status discipline & candour:** Every doc/quickstart uses the 6-state status table (`SPECIFIED`..`MISSING`); `lung-onboard` runs fail-closed preflight probes and refuses unprovisioned/unsupported shapes (`exit 2`); pre-`1.0.0` SemVer explicitly marks consumer-visible changes as minor bumps (`release-a-library`). |
| **3. Naming & identity confusion (`lung` vs. `vbm-*` vs. product)** | Conflating `lung` (the agent runtime & framework assembly), `vbm-*` (the verified Lean library family), `vbm-land` (the trunk-based lander), and domain products—causing app agents to inherit `lung`'s own self-hosting `AGENTS.md` rules or patch `.lung/` locally. | **Clean repo & charter split:** Separate `AGENTS.md` (framework rules vs. `lung`-specific rules); mount `.land/*` and `.lung/*` read-only in worker jails (`LungSpec.ProtectedPlan`); enforce `0083`'s terminology boundary (framework = `lung` + `vbm-*` + `vbm-land`; an app = its own repo + `ServiceDecl`). |
| **4. Premature framework lock-in / heavy toolchain tax** | Forcing non-Lean apps (e.g., TypeScript/SQL web apps) to install Lean 4.35.0, build 80 MB binaries, or clone `vendor/` proofs just to run a worker or steward. | **Binary manifest & `binary-diet`:** Ship `.lung/MANIFEST.sha256` + ~3 MB `Lean.*`-free binaries fetched by digest at host roll (`vendoring-lung` §2.2), and make `scripts/task` require Lean only when the target project declares a Lean toolchain (`vendoring-lung` §5.5). |

---

## 5. Candour & Unverified Claims

- **External / absent inputs:** `docs/plan/70-components.md` does not exist in this checkout, and `witt3rd/vbm` (`lib/*/card.toml`) is unreachable in this sandbox; `vbm-*` library plans rely on `docs/decisions/`, `docs/studies/modular-factoring/synthesis.md`, and `docs/studies/impact/libraries.md`.
- **Not executed here:** No `lake build`, `scripts/tier1.sh`, `pgroll`, or live Postgres/fleet commands were run in this sandbox; all **RUNNING** claims cite existing repository studies and `docs/verified-map.md`.
- **Proposed status:** This roadmap sequences existing studies (`flags-retirement`, `state-db`, `binary-diet`, `shared-ui`, `self-governance`, `provider-profile`, `impact`, `memory-integration`, `self-healing`, `cloud-parity`, `vendoring-lung`) into one path; owner-gated decisions (`rf-o*`, `O1`–`O3`, `D-*`) remain open for the owner.
