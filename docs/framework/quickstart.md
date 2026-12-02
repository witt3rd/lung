# Application Framework Quickstart: Day-1 App Path

Status: guide and onboarding path (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.

Depends on `docs/framework/01-inventory.md`, `02-contract.md`, `03-architecture.md`, `04-roadmap.md`, and `agents-template.md`.

**Strict 6-state status vocabulary** (used throughout):
- **SPECIFIED**: Lean specification and proofs exist in `spec/LungSpec/` or `vendor/vbm-*/` (zero `sorry`).
- **BUILT**: Implemented in `impl/Lung/` or `scripts/`/`pool/`, tested in isolation or unwired.
- **WIRED**: Connected into product binaries (`lakefile.lean`) or pool/lander scripts.
- **RUNNING**: Observed live in the local fleet (cited from repository measurements, not probed from this sandbox).
- **PLANNED**: Exists only as a decision (`docs/decisions/`) or study (`docs/studies/`).
- **MISSING**: Neither specified nor implemented, or blocked on unverified inputs.

> **Day-1 Reality Check (Candour First).** You can run `vbm-land` (`.land/land-direct`), the `pgmq` queue (`pool/sql/lung.sql`), and the worker/agent runtime (`lung-serve`, `lung-dispatch`, `lung-work`, `lung-orchestrate`, `lung-agent`, `lung-protected`) **today** (**RUNNING**). However, the packaged day-1 onboarding surface—`LungSpec.ServiceDecl`, `lung-onboard`, the `.lung/` signed binary release manifest (`MANIFEST.sha256`), Postgres `StatePort` plan tables, `pgroll` migrations, `vbm-impact`/`vbm-card`, and the `wasm32` UI gateway/console—is still **MISSING** or **PLANNED**. Each step below states both the target day-1 command and what works today.

---

## 1. Prerequisites

| Requirement | Target Day-1 Role | Current Status | Notes |
|---|---|---|---|
| **Linux worker host (`x86_64-linux-gnu`)** | Runs `bwrap --unshare-all`, `systemd --user` cgroup slices, and worker binaries | **RUNNING** | `bwrap` and `systemd` slices are Linux-only (`vendoring-lung/README.md` §1.2). macOS/Windows laptops are dev/UI clients only, never worker jails. |
| **Worker host tools** | `bash`, `git`, `python3`, `jq`, `psql`, `timeout`, `wt`, `bwrap`, `mise` (if Lean-extended) | **RUNNING** | Required on worker hosts by `scripts/task`, `pool/loop`, and `Lung.Python`. |
| **Postgres + `pgmq` (and `pgvector` for memory)** | Shared queue, leases, and operational state (`0080`) | **RUNNING** (`pool/sql/lung.sql` `pgmq`) / **MISSING** (`StatePort` plan tables) | Local or managed Postgres; fails closed when unreachable (`0080`). |
| **ClickHouse + Object Storage (e.g. R2)** | Analytical telemetry sink & per-run evidence/Lake cache | **BUILT** (`lung-telemetry` off) / **MISSING** (R2 `EvidenceStore` & cache) | Optional for local-only queue runs; required for cloud parity (`0070`). |
| **Model Provider Workspace & Secret Store** | LLM inference (`OpenRouter` / `Copilot`) + scoped secrets | **RUNNING** (env/Doppler) / **MISSING** (Credential Broker Worker) | Root keys never enter worker sandboxes (`0056`, `0070`). |
| **GitHub App (`software_forge` only)** | Scoped `Contents: RW` landing tokens (`≤10m`) | **PLANNED** (`LandAuthPort` **MISSING**) | Local fleet uses host SSH keys today; cloud workers require `LandAuthPort`. |

---

## 2. Choose Your App Shape and Embedding Mode

### 2.1 Project Kinds (`ServiceDecl.project.kind`)
1. **`software_forge`**: Has a git repository, `.land/land.conf`, `LAND_TEST_CMD` gates, and lands commits via `.land/land-direct`.
2. **`operational_no_repo`**: No git repository (`"repository": null`). Goals, initiatives, items, asks, and charters live in Postgres; agents coordinate through the inbox without cloning or landing code.

### 2.2 Toolchain Embedding (`04-roadmap.md` §3.4)
- **Non-Lean app (e.g. TypeScript / SQL):** Vendors `.land/` and `.lung/` (manifests, SQL, skills—no `vendor/` proof sources). Fetches stripped ~3 MB binaries by `sha256` from `.lung/MANIFEST.sha256` at host roll. Requires **zero** Lean toolchain on developer or worker machines. *(Status: `.land/` **RUNNING**; `.lung/` binary release & `scripts/task` Lean-optional fix **MISSING**.)*
- **Lean-extended app:** Additionally vendors `vendor/vbm-*` under `.land/pins.lock` and authors domain `spec/` modules over `Init` + `vbm-json` (never `Lean.Data.Json`, keeping binaries ~3 MB and `wasm32`-compatible). *(Status: `vbm-*` pinning **RUNNING**; `wasm32` gateway **PLANNED**.)*

---

## 3. The 5-Step Day-1 App Path

### Step 1: One-Time Account & Infrastructure Setup (Operator, ~30 min)
Provision the backing services once per account/organisation (`docs/studies/cloud-parity/onboarding.md` §3):
1. **Postgres (`pgmq`):** Provision Postgres with `pgmq` installed. *(Today: run `pool/sql/pgmq.sql`, `pool/sql/lung.sql`, and `pool/sql/grants.sql` — **RUNNING**.)*
2. **Model workspace & secret store:** Create a model provider workspace with a daily guardrail and place root credentials in your secret store (Doppler for local fleet; Cloudflare Secrets Store for cloud). *(Today: `doppler` / env vars — **RUNNING**; Secrets Store broker — **MISSING**.)*
3. **Telemetry & storage (optional for local day-1):** Provision ClickHouse (`INSERT`-only worker role + `CREATE TABLE` admin role) and an R2/object-storage bucket. *(Status: **PLANNED** / **MISSING**.)*
4. **Forge App (`software_forge` cloud only):** Install a GitHub App (`Contents: RW`, `Metadata: RO`, webhooks off) and store its App ID + PEM in the root secret store. *(Status: **MISSING**.)*

### Step 2: Scaffold the App Repository (~15 min, `software_forge`)
*(Target command: `lung-onboard init` — **MISSING**. Today, scaffold the files below directly.)*

Create the repository layout (`docs/framework/04-roadmap.md` §3.3):
- **`.land/` (`vbm-land`)** (**RUNNING**): Vendor `vbm-land`, configure `.land/land.conf` (`LAND_BASE=main`, `LAND_PROTECTED=.land/* .lung/*`, `LAND_TEST_CMD`, `LAND_RC_CMD`, `LAND_INERT`, `LAND_AUTHORS`), and set up `.land/areas.json`.
  > **Note on `lung-protected`:** `impl/Lung/ProtectedMain.lean` currently reads `scripts/protected-paths.txt` or `scripts/land.conf` rather than `.land/land.conf` (`vendoring-lung/README.md` §3.2). Until `ProtectedPlan` is updated, include `.land/` and `.lung/` in `scripts/protected-paths.txt`.
- **`.lung/`** (**MISSING**): Target directory for `PIN`, `lung.signers`, `MANIFEST.sha256`, `sql/`, `scripts/`, and `skills/`. Today, copy/reference `pool/` and `pool/sql/` from `lung`.
- **`AGENTS.md` + `.agents/skills/`** (**PLANNED** template in `docs/framework/agents-template.md`): Copy the template from `docs/framework/agents-template.md` §3. **Never** copy `lung`'s own root `AGENTS.md` (exclude `scripts/scoreboard.sh`, `ClosureGate`, `0.28` handler ratio, `mise.toml`, and `substrate/`).
- **`service.json` (`ServiceDecl`)** (**MISSING** schema): Author the typed declaration (see Section 4 examples).

### Step 3: Declare and Onboard (~5 min)
- **Target day-1 command (`MISSING`):**
  ```bash
  lung-onboard --decl service.json
  ```
  Runs read-only preflight checks (schema validation against `LungSpec.ServiceDecl`, DB checksums, secret-ref probes, conflict check; exits `2` on inline secrets or missing limits), then in one transaction seeds `tenants -> organisations -> portfolios -> projects -> charters -> impact_policy`, binds the scoped DB role + RLS, and enqueues an idempotent initial steward `timerWake` (`idempotency_key = "onboard:<project_slug>:v1"`). Reversible via `lung-onboard --deactivate <project_slug>`.
- **What works today (`RUNNING`):**
  Apply `pool/sql/lung.sql` and `pool/sql/grants.sql` to Postgres, configure the host profile (`~/.lung/host.json`), and verify queue connectivity with `lung-queue snapshot` / `pool/lung-q`.

### Step 4: Author Domain Specs, Migrations, and Views (~2–4 hours)
1. **Database schema (`pool/migrations/NNNN_<name>.json`):**
   - **Target (`PLANNED`, `0082`):** `pgroll` expand-and-contract migrations with transaction-local `search_path` per binary's `StatePort.schemaVersion`.
   - **Today (`RUNNING` for queue SQL):** Plain SQL migrations in Postgres.
2. **Domain logic:**
   - **Lean-extended:** Author pure state machines in `spec/` using `Init` + `vbm-json` (zero `sorry`, non-vacuity `decide`/`simp` witnesses for conditional theorems). *(Status: **RUNNING** gate pattern via `lake build` + `land-lean`.)*
   - **Non-Lean:** Author domain SQL + TypeScript handlers, keeping deterministic rules in typed code and ambiguous judgments behind the `Judge` port (`0026`).
3. **Gateway views & UI (`PLANNED`):**
   - Generate `types.generated.ts`, `client.generated.ts`, and `vectors.generated.json` from the gateway contract (`docs/studies/shared-ui/gateway.md` §6), and mount Svelte 5 / `ui-sdk` routes (plus optional `@lung/ops-ui`) talking only to `*.v1` views and `POST /v1/commands`.

### Step 5: Run the First Autonomous Loop & Inspect (~1 hour)
1. **Enqueue work:**
   - **Target (`PLANNED`):** `POST /v1/commands` (`submit`) or automatic steward wake (`StewardPlan`).
   - **Today (`RUNNING`):** `pool/enqueue` or `lung.send` via `pool/lung-q`.
2. **Claim, execute, and land:**
   - **Today (`RUNNING`):** `lung-serve` / `lung-dispatch` claims the item (`120 s` lease, `30 s` heartbeat), `lung-work` launches `lung-orchestrate` + `lung-agent` inside a `bwrap` jail, and `.land/land-direct` validates `LAND_TEST_CMD` on the rebased commit and fast-forward pushes to `main`.
3. **Inspect and govern:**
   - **Today (`RUNNING`):** `lung-queue snapshot`, `lung-queue outcomes`, `lung-queue health`, and hash-chained journals under `$LUNG_HOME`.
   - **Target (`PLANNED`):** Live `fleet.v1`, `queue.v1`, `flight.v1`, and `decisions.v1` console views, ClickHouse/R2 `lung-trace`, and 7-part `DecisionCard`s (`vbm-card`) over web or Telegram (`Away`).

---

## 4. Concrete Examples

*(Note: `service.json` / `LungSpec.ServiceDecl` is **MISSING** today; these examples follow the studied contract in `docs/studies/cloud-parity/onboarding.md` §1.)*

### 4.1 Example A: `software_forge` Application (`service.json` + `.land/land.conf`)

```json
{
  "version": 1,
  "tenant": "acme",
  "organisation": "acme-eng",
  "portfolio": "core-products",
  "project": {
    "slug": "invoice-ledger",
    "name": "Invoice Ledger",
    "kind": "software_forge",
    "repository": {
      "url": "https://github.com/acme/invoice-ledger.git",
      "default_branch": "main",
      "areas": ["spec", "db", "api", "ui"],
      "gate_command": "scripts/gate.sh",
      "lander_mode": "land_direct"
    }
  },
  "charter": {
    "owner_principal": "alice@acme.example",
    "budget": { "amount_pico": "50000000000000", "window_s": 86400 },
    "stall_window_s": 3600,
    "limits": { "fuse_pico": "10000000000000", "wall_seconds": 21600 },
    "autonomy_cap": 2,
    "silence_default": "wait"
  },
  "provider": {
    "providers": [
      {
        "ref": "primary",
        "kind": "openrouter",
        "credential": { "source": "broker", "ref": "or-factory-workspace" },
        "allowance": {
          "id": "invoice-ledger-daily",
          "unit": "money(USD)",
          "grant": { "balance": "50000000000000" },
          "period": "rolling:86400",
          "source": "both(lower)",
          "overage": "refused",
          "floor": "2000000000000",
          "check": ["claim"]
        }
      }
    ],
    "models": {
      "fast":     [{ "providerRef": "primary", "model": "deepseek/deepseek-chat" }],
      "everyday": [{ "providerRef": "primary", "model": "anthropic/claude-sonnet-4", "cache": "breakpoint" }],
      "frontier": [{ "providerRef": "primary", "model": "anthropic/claude-opus-4", "reasoning": { "high": "high" } }],
      "routeDefault": "everyday"
    }
  },
  "secrets": {
    "runtime_store": "cloudflare_secrets_store",
    "scope_ref": "acme-invoice-ledger-runtime",
    "provisioning_holder": "owner"
  },
  "steward": {
    "identity": "invoice-ledger-steward",
    "profile": "steward",
    "orientation_ref": "AGENTS.md",
    "memory_banks": {
      "class_prefix": "lung-class-",
      "domain_prefix": "lung-domain-",
      "identity_bank": "invoice-ledger-steward"
    },
    "cadence_delay_s": 900
  },
  "execution": {
    "pool_kind": "cloud_container",
    "pool_ref": "linux-amd64-ts-sql",
    "telemetry_tenant": "acme",
    "evidence_prefix": "runs/invoice-ledger/"
  }
}
```

Paired `.land/land.conf` (**RUNNING** pattern via `vbm-land`):
```ini
LAND_BASE=main
LAND_CONVENTIONAL=0
LAND_PROTECTED=.land/* .lung/*
LAND_TEST_CMD=scripts/gate.sh
LAND_RC_CMD=scripts/gate.sh --full
LAND_REUSE=1
LAND_AUTHORS=bot@acme.example
```

### 4.2 Example B: `operational_no_repo` Application (`service.json`)

For a non-software operational project (e.g. compliance triage or incident coordination), set `"kind": "operational_no_repo"` and `"repository": null`, and omit the **Trunk-Based Landing** section from `AGENTS.md` (`docs/framework/agents-template.md` §5):

```json
{
  "version": 1,
  "tenant": "acme",
  "organisation": "acme-ops",
  "portfolio": "compliance",
  "project": {
    "slug": "vendor-reviews",
    "name": "Vendor Security Reviews",
    "kind": "operational_no_repo",
    "repository": null
  },
  "charter": {
    "owner_principal": "bob@acme.example",
    "budget": { "amount_pico": "25000000000000", "window_s": 86400 },
    "stall_window_s": 3600,
    "limits": { "fuse_pico": "5000000000000", "wall_seconds": 7200 },
    "autonomy_cap": 1,
    "silence_default": "decline_and_park"
  },
  "provider": {
    "providers": [
      {
        "ref": "primary",
        "kind": "openrouter",
        "credential": { "source": "scope", "ref": "acme-ops-scope" },
        "allowance": {
          "id": "vendor-reviews-daily",
          "unit": "money(USD)",
          "grant": { "balance": "25000000000000" },
          "period": "rolling:86400",
          "source": "both(lower)",
          "overage": "refused",
          "floor": "1000000000000",
          "check": ["claim"]
        }
      }
    ],
    "models": {
      "fast":     [{ "providerRef": "primary", "model": "deepseek/deepseek-chat" }],
      "everyday": [{ "providerRef": "primary", "model": "anthropic/claude-sonnet-4", "cache": "breakpoint" }],
      "frontier": [{ "providerRef": "primary", "model": "anthropic/claude-opus-4" }],
      "routeDefault": "everyday"
    }
  },
  "secrets": {
    "runtime_store": "doppler",
    "scope_ref": "acme-ops-vendor-reviews",
    "provisioning_holder": "operator_role"
  },
  "steward": {
    "identity": "vendor-reviews-steward",
    "profile": "steward",
    "orientation_ref": "AGENTS.md",
    "memory_banks": {
      "class_prefix": "lung-class-",
      "domain_prefix": "lung-domain-",
      "identity_bank": "vendor-reviews-steward"
    },
    "cadence_delay_s": 1800
  },
  "execution": {
    "pool_kind": "local_fleet",
    "pool_ref": "ops-linux-pool",
    "telemetry_tenant": "acme",
    "evidence_prefix": "none"
  }
}
```

---

## 5. Strict 6-State Status Summary for Day-1 Capabilities

| Capability | Status | Where It Lives / What Blocks It |
|---|---|---|
| **Trunk-based direct landing (`vbm-land`)** | **RUNNING** | `.land/land-direct`, `.land/land.conf`, `.land/areas.json` |
| **Queue, leases, worker & agent runtime** | **RUNNING** | `pool/sql/lung.sql`, `lung-serve`, `lung-dispatch`, `lung-work`, `lung-orchestrate`, `lung-agent`, `bwrap` jail |
| **`AGENTS.md` template & rule split** | **PLANNED** | `docs/framework/agents-template.md` (document ready; not yet wired into an `init` command) |
| **Protected-path enforcement (`.land/land.conf`)** | **BUILT** (partial) | `lung-protected` **RUNNING** for `scripts/land.conf`; reading `.land/land.conf` is a known gap (`vendoring-lung` §3.2) |
| **Plan layer, charters, failover, `Gateway` specs** | **SPECIFIED** | `LungSpec.{PlanState,Charter,ProviderProfile,ProviderFailover,Gateway,Tenant,Deployment}` (unwired in `spec/`) |
| **Inbox addressing & spend accounting** | **WIRED** (flagged) | `Lung.InboxPort`, `Lung.Spend` (gated behind legacy flags slated for retirement under `0081`) |
| **Reflective memory & ClickHouse telemetry** | **BUILT** (off) | `Lung.Memory` (`0076` forbids enabling unjudged), `lung-telemetry` (off in fleet) |
| **`pgroll` migrations, `vbm-impact`, `vbm-card`, UI console** | **PLANNED** | `0081`, `0082`, `docs/studies/shared-ui/`, `docs/studies/impact/` |
| **`ServiceDecl`, `lung-onboard`, `.lung/` `MANIFEST.sha256`** | **MISSING** | Not yet in `spec/`, `impl/`, or release pipeline (`04-roadmap.md` Gaps 11–12) |

---

## 6. Candour & Unverified Claims

- **Not executed in this sandbox:** No `lake build`, `scripts/tier1.sh`, `psql`, `pgroll`, or live fleet host commands were executed while authoring this document; **RUNNING** statuses cite `docs/framework/01-inventory.md`, `docs/verified-map.md`, and `docs/studies/cloud-parity/inventory.md`.
- **Unverified external hub:** `witt3rd/vbm` (`lib/*/card.toml`) and `docs/plan/70-components.md` are unavailable/absent in this checkout; library plans rely on `.land/pins.lock` and `docs/studies/`.
- **Example schemas are uncompiled:** The `service.json` examples in Section 4 reflect the studied schema in `docs/studies/cloud-parity/onboarding.md` §1 and will not be validated by code until `LungSpec.ServiceDecl` and `lung-onboard` are implemented.
