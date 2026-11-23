# Onboarding Any New Service: Data Plus One Command

Status: study (documents only, 2026-11-23). No `spec/`, `impl/`, `pool/`, `scripts/`, profile, or charter files are modified by this document.

Onboarding a new service to lung—whether a cloud-native product, a local-fleet repository, or a non-software operational project—must be **a typed data declaration plus one idempotent command**, not a bespoke engineering project.

---

## 1. The Minimal Service Declaration

A service is declared as a single typed record (validated by a proved Lean decoder in `LungSpec.ServiceDecl` before any side effect runs). No field names a machine, secret value, or code path.

```json
{
  "version": 1,
  "tenant": "<tenant_slug>",
  "organisation": "<org_slug>",
  "portfolio": "<portfolio_slug>",
  "project": {
    "slug": "<project_slug>",
    "name": "<Human-Readable Name>",
    "kind": "software_forge | operational_no_repo",
    "repository": {
      "url": "https://github.com/<owner>/<repo>.git",
      "default_branch": "main",
      "areas": ["spec", "impl", "ui", "infra"],
      "gate_command": "scripts/tier1.sh",
      "lander_mode": "land_direct"
    }
  },
  "charter": {
    "owner_principal": "<principal_id>",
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
        "kind": "<adapter_id>",
        "credential": { "source": "broker | scope | login", "ref": "<cred_ref>" },
        "allowance": {
          "id": "<allowance_id>",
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
      "fast":     [{ "providerRef": "primary", "model": "<model_id>" }],
      "everyday": [{ "providerRef": "primary", "model": "<model_id>", "cache": "breakpoint" }],
      "frontier": [{ "providerRef": "primary", "model": "<model_id>", "reasoning": { "high": "high" } }],
      "routeDefault": "everyday"
    }
  },
  "secrets": {
    "runtime_store": "cloudflare_secrets_store | doppler | vault",
    "scope_ref": "<scope_or_workspace_ref>",
    "provisioning_holder": "owner | operator_role"
  },
  "steward": {
    "identity": "<project_slug>-steward",
    "profile": "steward",
    "orientation_ref": "AGENTS.md",
    "memory_banks": {
      "class_prefix": "lung-class-",
      "domain_prefix": "lung-domain-",
      "identity_bank": "<project_slug>-steward"
    },
    "cadence_delay_s": 900
  },
  "execution": {
    "pool_kind": "cloud_container | local_fleet",
    "pool_ref": "<pool_or_container_profile>",
    "telemetry_tenant": "<tenant_slug>",
    "evidence_prefix": "<r2_prefix_or_none>"
  }
}
```

### Field Notes
- **`project.kind`**:
  - `software_forge`: requires `repository` (`url`, `default_branch`, `areas`, `gate_command`, `lander_mode`).
  - `operational_no_repo`: `repository` is `null`; decisions, goals, initiatives, and asks live in Postgres (`0080`), with no git clone or lander.
- **`secrets.provisioning_holder`**: separates who holds root provisioning credentials (human/operator once) from runtime credentials (minted per run or scoped per project).
- **`charter.limits` & `provider`**: zero hardcoded defaults; missing required numbers cause the decoder to fail closed naming the key.

---

## 2. The Onboarding Command: `lung-onboard <service.json>`

One idempotent, reversible command executes against the shared Postgres (`StatePort`) and configured port probes.

### What `lung-onboard` Checks (Read-Only Preflight, Fails Closed)
1. **Schema & decoder validation:** Verifies `ServiceDecl` against `LungSpec.ServiceDecl` (unique provider refs, non-empty routes, valid allowance units, valid `Ref` identifiers, `software_forge` has repository fields).
2. **Database connectivity & migration prefix:** Confirms Postgres is reachable and `schema_migrations` matches the binary's expected checksums (`StatePort`).
3. **Credential & port probes (no secret printed):**
   - *Cloud pool:* verifies the broker endpoint is reachable, the project's GitHub App installation ID has read/write `Contents` access on `repository.url`, the OpenRouter workspace/management key or broker scope resolves, and the R2/ClickHouse endpoints accept writes for `telemetry_tenant`.
   - *Local fleet:* verifies the `repo_url` is reachable by SSH/git and the host secret scope names exist.
4. **Conflict check:** Ensures `project.slug` does not collide with an existing project belonging to a different `tenant` or `repository.url`.

### What `lung-onboard` Refuses (Exit 2, Zero Side Effects)
- Any secret value embedded inline in the declaration (e.g., `sk-...`, `cfk_...`, PEM private keys).
- A `software_forge` repository that lacks `.land/land.conf` or `scripts/land-direct` (or `gate_command`) on `default_branch`.
- Missing `owner_principal` or missing `fuse_pico` / `wall_seconds` / `allowance`.
- A `tenant` or `project.slug` collision across incompatible owners.

### What `lung-onboard` Creates (Idempotently, in One Transaction + Safe Port Setup)
1. **Postgres hierarchy & charter (`StatePort`):** Upserts `tenants`, `organisations`, `portfolios`, `projects` (stable UUIDv7 keys, never recycled), inserts initial `charters` + `charter_versions` (version 1), and initialises `steward_cursors`.
2. **Identity & assignment:** Registers `steward.identity` in `identities` and links it in `project_assignments` (`active = true`).
3. **Impact policy:** Seeds `impact_policy` rows for the project at `cut = 0` / shadow mode bounded by `charter.autonomy_cap`, with all 7 constitutive floors active.
4. **Scoped DB role & RLS binding:** Creates (or verifies) the project's non-superuser runtime role / RLS project scope (`app.allowed_project_ids()`).
5. **Initial steward wake:** Enqueues one idempotent `pgmq.send` wake item (`idempotency_key = "onboard:<project_slug>:v1"`) addressed to `steward.identity` so the steward orients from `AGENTS.md` and `StatePort`.
6. **Telemetry sink destination (cloud):** If `OpenRouter Broadcast` is configured and no workspace destination exists for `telemetry_tenant`, registers the ClickHouse/R2 destination idempotently.

### Reversibility
- Every database row created is tagged with `onboard_batch_id` (`plan_events` / `charter_versions`).
- `lung-onboard --deactivate <project_slug>` soft-archives the project (`status = 'archived'`), deactivates `project_assignments`, and places a `project` hold—never hard-deleting audit history or reusing UUIDs (`0080`).

---

## 3. The Human One-Time Checklist (What Automation Cannot Do)

A human owner/admin performs these steps **once per account/org** (never per run, and never repeated for a second project in the same org unless a new isolated account is desired):

1. **Forge App installation:** Create/install the GitHub App on the target repository (`Contents: RW`, `Metadata: RO`, webhooks off) and store the App ID + private key PEM in the root secret store (e.g., Cloudflare Secrets Store).
2. **Model provider workspace & management key:** Create the workspace in OpenRouter, set the workspace daily guardrail, and place the management key in the root secret store.
3. **Managed database & telemetry account:** Provision the Postgres project (with `pgmq`) and ClickHouse service/user (with `CREATE TABLE` for Broadcast + `INSERT`-only role for workers), and place their root/admin pointers in the root secret store / supervisor Doppler.
4. **Root secret store & owner principal:** Ensure the owner's `principal_id` and channel binding (web/Telegram) exist in `principals`.

Everything after those four steps—database rows, charters, steward identity, impact policy, initial wake, per-run keys, App installation tokens, telemetry routing, and queue feeding—is executed by `lung-onboard` and lung itself.

---

## 4. Separating Generic Platform vs. Service-Specific Setup (Loamis -> Second Service `co-opt`)

### What in Loamis's Setup Is Generic (Reused Unchanged for Any Service)
- The `StatePort` Postgres schema (`tenants`, `projects`, `charters`, `goals`, `initiatives`, `items`, `asks`, `allowance_ledger`, `pgmq` queue).
- The Credential Broker Worker (mints per-run OpenRouter keys, GitHub App installation tokens, R2 prefix tokens, and ClickHouse insert credentials).
- The `wasm32` UI Gateway Worker + Svelte 5 Lung Ops components (`fleet.v1`, `queue.v1`, `flight.v1`, `decisions.v1`, `chat.v1`).
- The pinned Lean 4.35.0 container image, R2 Lake cache protocol, and ClickHouse `TelemetryEvent` schema.
- The `steward` profile, `vbm-impact` / `vbm-card` gating, and `lung-onboard` command.

### What Is Service-Specific (Data in `ServiceDecl`)
- `tenant`, `organisation`, `portfolio`, `project.slug`, `repository.url`, `areas`, `gate_command`.
- `charter` budget envelope, `fuse_pico`, `wall_seconds`, `autonomy_cap`, and `owner_principal`.
- `provider` routes, models per class, and `allowance` grant/period.
- Whether the service runs in `cloud_container` or `local_fleet` (or both, as separate pools).
- Product-specific runtime infrastructure (e.g., Loamis's own web app Workers, Supabase Vault app secrets).

### Questions to Ask About the Second Service (`co-opt`)
Because `co-opt` already lands with the same lander (`land-direct`), onboarding it requires answering only these data questions (zero code changes):

1. **Forge & repository:** What is the exact GitHub `owner/repo`, `default_branch`, and `.land/` area list? Does it use `scripts/tier1.sh` or a custom `LAND_GATES_CMD`?
2. **GitHub App scope:** Should `co-opt` be added as a second repository on the existing GitHub App installation, or does it live in a separate GitHub org requiring its own App installation?
3. **Build environment & toolchain:** Does `co-opt` build Lean 4.35.0 (reusing the same pinned container image and R2 Lake cache), or does it require additional language toolchains/runtimes (e.g., Node, Rust, Python) in the worker image?
4. **Execution pool:** Should `co-opt` run on the **cloud container pool**, the **local fleet**, or start on one and move to the other?
5. **Tenancy & isolation:** Should `co-opt` share the same `tenant_id` (under a separate `project_id` / `portfolio_id`) or have its own isolated `tenant_id` and OpenRouter workspace/key?
6. **Budget & autonomy:** What are `co-opt`'s `budget` (amount + window), `fuse_pico`, `wall_seconds`, `owner_principal`, and initial `autonomy_cap`?
7. **Provider profile:** Which primary/fallback providers and models (`fast`, `everyday`, `frontier`) should `co-opt` use?
8. **Telemetry & retention:** Does `co-opt` share the same ClickHouse database (separated by `tenant_id` / `project_id`) and R2 bucket (separated by prefix), and what `ttl_days` does it require?
