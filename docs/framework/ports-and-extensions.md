# Ports, Extension Points, and `pgroll` Rules Reference

Status: consumer reference (documents only, 2026-11-25). No `spec/`, `impl/`, `pool/`, or `scripts/` files are modified by this document.

Depends on `docs/framework/02-contract.md` (§2), `docs/framework/04-roadmap.md` (§3.2), `docs/framework/agents-template.md`, `docs/framework/service-decl-reference.md`, `docs/framework/release-and-compat.md`, `docs/decisions/0007-system-proof-architecture.md` (§11), `docs/decisions/0026-code-decides-a-model-judges.md`, `docs/decisions/0081-no-feature-flags.md`, `docs/decisions/0082-pgroll-for-schema-migrations.md`, and `docs/decisions/0083-lung-is-an-application-framework.md` (§2.2).

**Strict 6-state status vocabulary** (used throughout):
- **SPECIFIED**: Lean specification and proofs exist in `spec/LungSpec/` or `vendor/vbm-*/` (zero `sorry`).
- **BUILT**: Implemented in `impl/Lung/`, `pool/`, or `scripts/`, tested in isolation or unwired.
- **WIRED**: Connected into product binaries (`lakefile.lean`) or pool/lander scripts.
- **RUNNING**: Observed live in the local fleet (cited from repository records, not probed from this sandbox).
- **PLANNED**: Exists only as a decision (`docs/decisions/`) or study (`docs/studies/`).
- **MISSING**: Neither specified nor implemented, or blocked on unverified inputs.

---

## 1. Overview: The 5 Closed Extension Points

An application built on `lung` + `vbm-*` + `vbm-land` extends the framework **only** through five closed mechanisms (`02-contract.md` §2, `0083` §2.2). Custom agent loops, role-specific driver branches, prose-parsing routers, feature flags, and host-local state files are outside the contract.

| # | Extension Point | Who Writes It | Format / Language | How Checked | Status |
|---|---|---|---|---|---|
| 1 | **Ports** | Platform / infra engineers | Lean spec contract + thin I/O adapter (`impl/`) or external Worker | Conformance suite (`lung-check` `selfTest`) rejecting broken/mutant backends | **RUNNING** (Journal, Inbox, Tool, LLM, Jail, Queue); **SPECIFIED**/**BUILT** (`StatePort`, `CachePort`, `EvidenceStore`, `MemoryPort`, `Gateway`) |
| 2 | **Profiles & declarations** | App owner / operator | Typed JSON / SQL rows (`service.json`, `charters`, `host_profiles`, `identities`) | Fail-closed Lean decoders (`ServiceDecl`, `ProviderProfile`, `Charter`) | **SPECIFIED** (`ServiceDecl`, `ProviderProfile`); **BUILT** (`Onboard`, file readers) |
| 3 | **Domain specs & views** | App domain engineers / workers | Pure Lean 4 (`Init` + `vbm-json`, 0 `sorry`) or domain SQL + TS handlers | `lake build` (0 warnings), `AxiomGate`, `ClosureGate`, non-vacuity witnesses; `*.v1` gateway parity | **RUNNING** (Lean gates); **PLANNED** (`wasm32` / TS codegen) |
| 4 | **Skills & instructions** | App engineers / stewards | Markdown (`AGENTS.md` path-chain + `.agents/skills/*/SKILL.md`) | `Lung.Instructions` / `InstructionsPlan` (frontmatter + safe single-component name vetting) | **RUNNING** (`impl/Lung/Instructions.lean`, `spec/LungSpec/InstructionsPlan.lean`) |
| 5 | **Gates** | App engineers (owner-approved if protected) | Commands in `.land/land.conf` (`LAND_TEST_CMD`, `LAND_RC_CMD`, `LAND_AFFECTS_CMD`) | `land-direct` reads `.land/land.conf` from `origin/main`; `lung-protected` mounts `.land/*` read-only | **RUNNING** (`.land/land.conf`, `scripts/tier1-clean`) |

---

## 2. Extension Point 1: Ports & Conformance Suites

Per decision `0007` §11, everything outside the core is a **port**: a pure contract in `spec/`, at least one I/O implementation, and a conformance suite. **A boundary never decides**: if two compliant implementations could change what the system does, the decision belongs in `spec/`.

### 2.1 Conformance Suite Requirements (`lung-check`)

1. **Auto-discovery (`impl/Lung/Check.lean`):** Every module in `impl/Lung/` defining `def selfTest : IO UInt32` is auto-registered into `Lung.Registry` by `scripts/gen-aggregates.sh` and executed by `lung-check` in Tier 1 without editing `lakefile.lean` or `Check.lean`.
2. **Must reject broken backends (mutant discipline):** A conformance suite does not only test the happy path; it constructs intentional mutant/broken backends and verifies the suite **fails** on them (`consuming` or `requeueing` in `InboxPortCheck.lean`; `lossy`, `forgetful`, or `unfenced` in `JnlCheck.lean`; missing dedupe or premature cursor advance in `TelemetryShipCheck.lean`).
3. **Offline & seam-driven:** Network/HTTP ports expose a pure `Transport` seam (e.g., `Lung.EvidenceStore.Transport`) so `lung-check` exercises the exact serialisation, auth-header, and error-mapping boundary offline.
4. **Trust-ledger accounting:** Unverified I/O boundaries carry a named carve-out in `docs/trust-ledger.md` and `docs/verified-map.md`.

### 2.2 Port Inventory

| Port | Pure Contract (`spec/` or `vendor/`) | Adapter / Suite (`impl/` or `cloud/`) | Status |
|---|---|---|---|
| **Journal (`LogPort`)** | `LungSpec.System`, `VbmJournal` | `impl/Lung/Jnl.lean`, `impl/Lung/JnlCheck.lean` | **RUNNING** |
| **Inbox (`InboxPort`)** | `LungSpec.Addressing`, `LungSpec.InboxIntake` | `impl/Lung/InboxPort.lean`, `impl/Lung/InboxPortCheck.lean` | **RUNNING** |
| **Tool (`ToolPort`)** | `LungSpec.ToolPorts`, `LungSpec.Outcome`, `LungSpec.ReviewTool` | `impl/Lung/Ports.lean` (`pythonPort`, `finishPort`, `reportPort`, `recallPort`) | **RUNNING** |
| **Model provider (`Llm`)** | `VbmLlm`, `LungSpec.ProviderProfile`, `LungSpec.ProviderFailover` | `impl/Lung/Llm.lean`, `impl/Lung/ModelCall.lean` | **RUNNING** (`Llm`); **SPECIFIED** (`ProviderProfile`) |
| **Compute / Jail** | `LungSpec.Jail`, `LungSpec.ProtectedPlan` | `impl/Lung/Python.lean`, `impl/Lung/ProtectedMain.lean`, `JailProtectCheck.lean` | **RUNNING** |
| **Queue (`Pool.Store`)** | `VbmDispatcher`, `LungSpec.QueueConn` | `impl/Lung/PoolQueue.lean`, `impl/Lung/PoolQueueCheck.lean` | **RUNNING** |
| **Telemetry sink** | `LungSpec.TelemetryShip`, `LungSpec.SinkLaws` | `impl/Lung/SinkClickHouse.lean`, `TelemetryShipCheck.lean` | **BUILT** (off by default) |
| **Evidence store** | `LungSpec.SinkLaws` | `impl/Lung/EvidenceStore.lean` (`selfTest` included) | **BUILT** (unwired) |
| **State DB (`StatePort`)** | `LungSpec.StatePort`, `LungSpec.StateVersion` | `impl/Lung/CharterDb.lean`, `AllowanceWireDb.lean` (partial) | **SPECIFIED** (unwired `StatePort`) / **PLANNED** |
| **Artifact cache (`CachePort`)** | `LungSpec.CachePort` | — | **SPECIFIED** (unwired) |
| **Memory (`MemoryPort`)** | `LungSpec.MemoryPort`, `VbmMemory` | `impl/Lung/Memory.lean`, `impl/Lung/MemoryCheck.lean` | **BUILT** (off by default) |
| **Gateway channels** | `LungSpec.Gateway`, `LungSpec.ChatTrace` | — | **SPECIFIED** (unwired) |
| **Credential broker** | `LungSpec.BrokerMint` | `impl/Lung/ScopePreflight.lean`, `cloud/broker/src/index.ts` | **BUILT** (unwired) |
| **Lander auth (`LandAuthPort`)** | — (planned `<= 600 s` single-repo GitHub App token) | `cloud/broker/src/index.ts` (`/v1/github/mint`) | **PLANNED** (`LandAuthPort` spec **MISSING**) |

---

## 3. Extension Point 2: Profiles & Declarations (Data Only)

Applications configure tenancy, budgets, models, roles, and hosts strictly through typed data—never code branches (`0006`, `0072`, `0083`).

- **Declaration & profile types:** `ServiceDecl` (`service.json`), `ProviderProfile`, `Charter`, `HostProfile`, `WorkProfile`, and `Identity`.
- **Fail-closed decoding rules** (`spec/LungSpec/ServiceDecl.lean`, `spec/LungSpec/ProviderProfile.lean`, `docs/framework/service-decl-reference.md`):
  1. **Zero hardcoded defaults:** Required limits (`fuse_pico`, `wall_seconds`, `budget.amount_pico`, `budget.window_s`, `stall_window_s`, `cadence_delay_s`) and `owner_principal` have no fallback defaults; missing or zero values fail closed.
  2. **Zero inline secrets:** Any string starting with `sk-`, `cfk_`, `ghp_`, `glpat-`, or `-----BEGIN ` is refused before any I/O (`inlineSecret`).
  3. **Safe `Ref` identifiers:** All `Ref` values accept only `[A-Za-z0-9._-]` (non-empty).
  4. **Route & allowance integrity:** `providers` is non-empty with unique `ref`s; every class route (`fast`, `everyday`, `frontier`, `routeDefault`) is non-empty and resolves to a declared provider; `Fleet.wellFormed` forbids sharing a credential reference across charters.

---

## 4. Extension Point 3: Domain Specs & Views

An app supplies its own domain state machines and UI projections without modifying the framework core:

1. **Lean-extended apps:**
   - Write pure domain specifications over Lean `Init` + `vbm-json` (`LeanJson.Compat`), **never** importing `Lean.Data.Json` (preserving ~3 MB stripped native/`wasm32` footprints).
   - Zero `sorry`, `admit`, new `axiom`, `unsafe`, or unproven `[implemented_by]`/`[csimp]` (checked by `AxiomGate`).
   - Every conditional theorem must include a concrete `decide`/`simp` non-vacuity witness beside it (`AGENTS.md`).
   - Handlers in `impl/` must keep deciding logic in `spec/` (`ClosureGate`).
2. **Non-Lean apps (e.g., TypeScript + SQL):**
   - Author domain tables via `pool/migrations/NNNN_<name>.json` (`pgroll`, §7) and domain handlers over generated `types.generated.ts`, `client.generated.ts`, and `vectors.generated.json` (`docs/studies/shared-ui/gateway.md` §6, **PLANNED**).
   - Domain UI routes (Svelte 5 / `ui-sdk`) and `@lung/ops-ui` talk only to the gateway's closed `*.v1` JSON views (`fleet.v1`..`chat.v1`) and `POST /v1/commands`—never directly to Postgres.

---

## 5. Extension Point 4: Skills & Instructions

Orientation and domain workflows are supplied as Markdown files rather than code (`impl/Lung/Instructions.lean`, `spec/LungSpec/Instructions.lean`, `spec/LungSpec/InstructionsPlan.lean`):

1. **`AGENTS.md` path-chain stacking:** `agentsFiles` loads every `AGENTS.md` from the filesystem root down to the workspace, outermost first (more specific wins). Nested `AGENTS.md` files below the workspace are surfaced lazily by `guest.py` (`LUNG_AGENTS_SEEN`) on first file touch in that subtree.
2. **Framework vs. `lung`-internal split (`docs/framework/agents-template.md`):** App repositories inherit framework invariants (code decides / model judges, DB state, no feature flags, no arbitrary caps, generic/open-source) and **must not** copy `lung`-self-hosting rules (`scripts/scoreboard.sh`, `ClosureGate`, `0.28` handler ratio, `mise.toml` Lean tarball).
3. **Agent Skills (`SKILL.md`):** Discovered in `<dir>/.agents/skills/` and `<dir>/.claude/skills/` along the workspace ancestor chain (`scanRoots`, disabled only when `LUNG_SKILLS=0`). Each directory requires a `SKILL.md` with YAML `name` and `description` frontmatter. `InstructionsPlan.vet` enforces that `name` is a single safe path component; on name collision, the closest directory to the workspace wins; each vetted skill directory is mounted read-only at `/tmp/skills/<name>`.

---

## 6. Extension Point 5: Gates

Every repository landing through `vbm-land` defines its deterministic verification gate in `.land/land.conf`:

- **Gate commands:** `LAND_TEST_CMD` (or per-area steps in `.land/areas.json` with `LAND_REUSE=1`), `LAND_RC_CMD` (uncached release-candidate suite for `land-release --rc`), `LAND_AFFECTS_CMD`, and `LAND_INERT` (paths that skip Tier 1 on edit/add, never on delete).
- **Tamper-proof enforcement:** `land-direct` reads `.land/land.conf` from `origin/main`, not from the worker's branch. `.land/*` (and `.lung/*` in vendored app repos) are listed in `LAND_PROTECTED`; `land-direct` refuses worker edits to protected paths (`exit 12`), and `lung-protected` (`LungSpec.ProtectedPlan` + `ProtectedMain`) mounts them read-only inside worker jails.

---

## 7. `pgroll` Expand-and-Contract Rules (`0082`)

Operational state tables (`state-db` / plan layer) and app domain tables use **`pgroll`** (`0082-pgroll-for-schema-migrations.md`).

### 7.1 Scope Separation: `pgroll` vs. Queue Layer

| Layer | Location | Managed By | Compatibility Mechanism |
|---|---|---|---|
| **Operational state & app domain tables** | `pool/migrations/NNNN_<name>.json` (`0001_plan_init.json`..`0015_auth_principals.json`) | **`pgroll`** (`pgroll.migrations` ledger) | Dual-write versioned view schemas + transaction-local `search_path` (`LungSpec.StateVersion`) |
| **Queue & pool functions (`pgmq.*`, `lung.*`)** | `pool/sql/lung.sql`, `pool/sql/grants.sql` | Manual two-release expand-then-contract SQL (**unmanaged** by `pgroll`) | `lung.*` pins `SET search_path = lung, pgmq, pg_temp`; `[min, max]` `LungSpec.SchemaCompat` + `lung.meta` (`schema_version`) |

### 7.2 Mandatory 4-Step Lifecycle

1. **Author numbered migration in git:** Add `pool/migrations/NNNN_<name>.json` alongside code changes. Prefer structured `pgroll` operations (`create_table`, `add_column`, etc.) so `pgroll` generates versioned views automatically; use raw `sql` operations only for objects like triggers (`lung.prevent_mutation()`).
2. **Expand (`pgroll start <file>`):** Run on **one** designated migration runner per database over a direct TLS/session connection (`sslmode=require`, port `5432`—**never** a transaction pooler on port `6543`, because `pgroll` takes DDL locks and runs multi-statement transactions). Worker hosts never run `pgroll`. `pgroll start` creates dual-write triggers and a new versioned view schema beside the old one.
3. **Rolling deploy (`StatePort.schemaVersion`):** Every binary compiles in its `schemaVersion : String` (`LungSpec.StateVersion`). Before querying state tables, `StatePort` validates `validSchemaName` (`[A-Za-z_][A-Za-z0-9_]*`, length `≤ 63`, proved free of SQL metacharacters by `validSchemaName_no_sql_meta`) and executes:
   ```sql
   SELECT set_config('search_path', '<versioned_schema>, public', true)
   ```
   inside each transaction (transaction-pooler safe) and issues **unqualified** state table names so old and new binaries concurrently read/write their respective `pgroll` versioned views. Invalid or empty schema names fail closed (`Refusal.emptySchema` / `invalidSchema`).
4. **Contract (`pgroll complete`) or Abort (`pgroll rollback`):** Run `pgroll complete` **only after** every worker host has rolled to the new binary (dropping the old versioned view schema and old columns). If a roll fails mid-way, run `pgroll rollback` to drop the new view schema cleanly without breaking running old binaries.

### 7.3 Non-Additive Drops, Checksums, and Candour

- **Constitutive floor (`floor-unrecoverable`):** Non-additive migrations (`additive = false` in `LungSpec.ServiceDecl.MigrationEntry`, or `nonAdditiveDrop = true` in `LungSpec.ImpactFloors`) require an accountable-human `DecisionCard` (`requiresOwnerCard = true`) before execution.
- **Migration checksum verification:** `Lung.Onboard` probes `pgroll.migrations` (`where done = true`) and compares SHA-256 checksums of `NNNN_*.json` / `NNNN_*.sql` files in `--migrations <dir>`, failing closed on divergence.
- **Candour note:** Per `docs/decisions/0082-pgroll-for-schema-migrations.md`, the `pgroll` CLI binary was absent on the study host; verifying `pgroll init` against a non-superuser owner role in `pool/plan-conformance.sh` remains an open precondition before wiring live `pgroll` execution.
