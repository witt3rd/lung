# Service Declaration (`ServiceDecl`) Reference

Status: consumer reference (documents only, 2026-11-25). No `spec/`, `impl/`, `pool/`, or `scripts/` files are modified by this document.

Depends on `spec/LungSpec/ServiceDecl.lean`, `spec/LungSpec/ProviderProfile.lean`, `impl/Lung/Onboard.lean`, `impl/Lung/OnboardMain.lean`, `docs/framework/02-contract.md`, `docs/framework/04-roadmap.md` (§3.2), `docs/decisions/0071-allowances.md`, `docs/decisions/0072-per-project-provider-profile.md`, and `docs/decisions/0080-state-lives-in-the-database.md`.

**Strict 6-state status vocabulary** (used throughout):
- **SPECIFIED**: Lean specification and proofs exist in `spec/LungSpec/` or `vendor/vbm-*/` (zero `sorry`).
- **BUILT**: Implemented in `impl/Lung/` or `scripts/`/`pool/`, tested in isolation or unwired.
- **WIRED**: Connected into product binaries (`lakefile.lean`) or pool/lander scripts.
- **RUNNING**: Observed live in the local fleet (cited from repository measurements, not probed from this sandbox).
- **PLANNED**: Exists only as a decision (`docs/decisions/`) or study (`docs/studies/`).
- **MISSING**: Neither specified nor implemented, or blocked on unverified inputs.

---

## 1. Overview & Implementation Status

`service.json` is the single typed data declaration used to onboard a project onto `lung` without bespoke SQL or per-project code. Every field is decoded fail-closed before any database write or external probe runs.

| Surface | Status | Source |
|---|---|---|
| **`LungSpec.ServiceDecl` (`decode`, `planMigrations`, `planOnboard`, `onboardSql`, `deactivateSql`)** | **SPECIFIED** (unwired from `lakefile.lean` binaries; 0 `sorry`) | `spec/LungSpec/ServiceDecl.lean` |
| **`LungSpec.ProviderProfile` (`decode`, `WellFormed`, `Fleet.wellFormed`)** | **SPECIFIED** | `spec/LungSpec/ProviderProfile.lean` |
| **`Lung.Onboard` (preflight, `pgroll.migrations` probe, `applyOnboard`, `deactivateProject`)** | **BUILT** | `impl/Lung/Onboard.lean` |
| **`Lung.OnboardMain` (`lung-onboard preflight\|apply\|deactivate`)** | **BUILT** (CLI module exists; `lung-onboard` executable wiring in `lakefile.lean` pending) | `impl/Lung/OnboardMain.lean` |

**Key invariants:**
- **Zero hardcoded defaults:** Required limits (`fuse_pico`, `wall_seconds`, `budget.amount_pico`, `budget.window_s`, `stall_window_s`, `cadence_delay_s`) and `owner_principal` have no fallback defaults; omitting them or passing `0` fails closed.
- **Zero inline secrets:** Any string starting with `sk-`, `cfk_`, `ghp_`, `glpat-`, or `-----BEGIN ` is refused before any I/O (`inlineSecret`).
- **Safe `Ref` identifiers:** All `Ref` fields accept only `[A-Za-z0-9._-]` (non-empty, no whitespace or shell metacharacters).
- **Idempotence & reversibility:** `deriveKeys` hashes names into deterministic UUIDs; `onboardSql` runs inside one `begin; ... commit;` transaction with `on conflict` upserts and an idempotent wake key `onboard:<project_slug>:v<version>`; `deactivateSql` soft-archives (`status = 'archived'`) and places a project hold without hard-deleting audit history.

---

## 2. Top-Level `ServiceDecl` Schema (`service.json`)

The root JSON value must be a JSON object (`.notObject` otherwise).

| Field | Type | Required | Rule / Constraint | Refusal on Failure |
|---|---|---|---|---|
| `version` | `Nat` | Yes | Must equal `1` | `missing "version"`, `wrongType "version"`, `unsupportedVersion <n>` |
| `tenant` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret`, `invalidRef` |
| `organisation` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret`, `invalidRef` |
| `portfolio` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret`, `invalidRef` |
| `project` | `Object` | Yes | See §2.1 | `missing "project"`, `wrongType "project"` |
| `charter` | `Object` | Yes | See §2.2 | `missing "charter"`, `wrongType "charter"` |
| `provider` | `Object` | Yes | See §2.3 (`LungSpec.ProviderProfile`) | `missing "provider"`, `wrongType "provider"`, `providerError <err>` |
| `secrets` | `Object` | Yes | See §2.4 | `missing "secrets"`, `wrongType "secrets"` |
| `steward` | `Object` | Yes | See §2.5 | `missing "steward"`, `wrongType "steward"` |
| `execution` | `Object` | Yes | See §2.6 | `missing "execution"`, `wrongType "execution"` |

*(Note: `reqPosNat` in `ServiceDecl.lean` returns `wrongType <key>` when a required positive natural number is `0`, as well as when the JSON value is not a natural number.)*

### 2.1 `project` (`ProjectDecl` & `RepoDecl`)

| Field | Type | Required | Rule / Constraint | Refusal on Failure |
|---|---|---|---|---|
| `project.slug` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty | `missing`, `wrongType`, `empty`, `inlineSecret`, `invalidRef` |
| `project.name` | `String` | Yes | Non-empty string, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `project.kind` | `String` | Yes | `"software_forge"` or `"operational_no_repo"` | `invalidProjectKind <kind>` |
| `project.repository` | `Object \| null` | Conditional | **Required** object when `kind = "software_forge"`; **must be absent or `null`** when `kind = "operational_no_repo"` | `missing "project.repository"` (`software_forge`), `unexpectedRepo` (`operational_no_repo`) |

When `project.kind = "software_forge"`, `project.repository` requires all five fields:

| Field | Type | Required | Rule / Constraint | Refusal on Failure |
|---|---|---|---|---|
| `project.repository.url` | `String` | Yes | Non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `project.repository.default_branch` | `String` | Yes | Non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `project.repository.areas` | `List String` | Yes | Non-empty JSON array of non-empty strings, no inline secrets | `missing`, `wrongType`, `empty "project.repository.areas"`, `inlineSecret` |
| `project.repository.gate_command` | `String` | Yes | Non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `project.repository.lander_mode` | `String` | Yes | Non-empty, no inline secret (e.g. `"land_direct"`) | `missing`, `wrongType`, `empty`, `inlineSecret` |

### 2.2 `charter` (`CharterDecl`)

| Field | Type | Required | Rule / Constraint | Refusal on Failure |
|---|---|---|---|---|
| `charter.owner_principal` | `String` | Yes | Non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `charter.budget` | `Object` | Yes | Object containing `amount_pico` and `window_s` | `missing "charter.budget"`, `wrongType "charter.budget"` |
| `charter.budget.amount_pico` | `Nat` | Yes | Strictly positive (`> 0`) | `missing`, `wrongType` (includes `0`) |
| `charter.budget.window_s` | `Nat` | Yes | Strictly positive (`> 0`) | `missing`, `wrongType` (includes `0`) |
| `charter.stall_window_s` | `Nat` | Yes | Strictly positive (`> 0`) | `missing`, `wrongType` (includes `0`) |
| `charter.limits` | `Object` | Yes | Object containing `fuse_pico` and `wall_seconds` (injected into `provider.limits` before calling `ProviderProfile.decode`) | `missing "charter.limits"`, `wrongType "charter.limits"` |
| `charter.limits.fuse_pico` | `Nat` | Yes | Strictly positive (`> 0`) | `missing`, `wrongType` (includes `0`) |
| `charter.limits.wall_seconds` | `Nat` | Yes | Strictly positive (`> 0`) | `missing`, `wrongType` (includes `0`) |
| `charter.autonomy_cap` | `Nat` | Yes | `0 <= autonomy_cap <= 3` (bounds consequence-gated autonomy `cut <= autonomy_cap <= 3`) | `missing`, `wrongType`, `invalidAutonomyCap <cap>` |
| `charter.silence_default` | `String` | Yes | `"wait"` or `"hold"` | `invalidSilenceDefault <val>` |

> **Schema note (`quickstart.md` vs. `ServiceDecl.lean`):** `ServiceDecl.lean` decodes `charter.budget.amount_pico`, `charter.limits.fuse_pico`, and `charter.limits.wall_seconds` as JSON numbers (`Nat` via `Json.getNat?`), and accepts only `"wait"` or `"hold"` for `charter.silence_default`. Any string-encoded numbers or other `silence_default` values fail closed.

### 2.3 `provider` (`LungSpec.ProviderProfile`)

`ServiceDecl.decode` injects `charter.limits` (`{"fusePico": ..., "wallSeconds": ...}`) into the `provider` object and delegates to `LungSpec.ProviderProfile.decode`. Any failure is wrapped as `.providerError <ProviderProfile.Refusal>`.

| Field | Type | Required | Rule / Constraint | `ProviderProfile.Refusal` |
|---|---|---|---|---|
| `provider.providers` | `Array Object` | Yes | Non-empty array; every `ref` unique | `missing "providers"`, `wrongType "providers"`, `empty "providers"`, `duplicateProviderRef <ref>` |
| `providers[i].ref` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty, unique across `providers` | `missing "ref"`, `empty "ref"`, `invalidRef "ref" <v>` |
| `providers[i].kind` | `String` | Yes | Non-empty adapter name (e.g. `"openrouter"`, `"copilot"`) | `missing "kind"`, `wrongType "kind"`, `empty "kind"` |
| `providers[i].credential` | `Object` | Yes | `source` in `{"scope", "login", "broker"}`; `ref` is a valid `Ref` | `missing "credential"`, `invalidCredential "credential.source"`, `invalidRef "credential.ref" <v>` |
| `providers[i].allowance` | `Object` | Yes | Typed allowance (`id`, `unit`, `grant`, `period`, `source`, `overage`, optional `floor`, non-empty `check`); must satisfy `Allowance.WellFormed` | `missing "allowance.*"`, `wrongType "allowance.*"`, `invalidAllowance <id>` |
| `providers[i].adapter` | `Object \| null` | No | Optional flat map of `String -> String` | `wrongType "adapter"`, `wrongType "adapter.<k>"` |
| `provider.models` | `Object` | Yes | Must include non-empty routes for `"fast"`, `"everyday"`, `"frontier"`, optional extra `ModelClass` keys (valid `Ref`), and `"routeDefault"` matching a configured class; every hop's `providerRef` must exist in `providers` | `missing "models"`, `missing "models.<cls>"`, `emptyRoute <cls>`, `unknownProviderRef <cls> <ref>`, `invalidClass <routeDefault>` |
| `models.<cls>[j]` | `Object` | Yes | `providerRef` (`Ref`), `model` (non-empty `String`), optional `reasoning` (`{"none"\|"low"\|"normal"\|"high": String}`), optional `cache` (`String \| null`) | `missing`, `wrongType`, `empty`, `invalidRef` |
| `provider.defaults` | `Object \| null` | No | Optional `reasoning` and `cache` fallback strings (`String \| null`) | `wrongType` |

**`allowance` subfields (`ProviderProfile.decodeAllowance`):**
- `unit`: `"credits"`, `"requests"`, `"tokens"`, `"money(USD)"`, or `"money(<CCY>)"`.
- `grant`: `{"entitlement": <Nat>}`, `{"balance": <Nat | null>}`, or `{"unlimited": true}`.
- `period`: `"resetAt"`, `"rolling"`, or `"none"`. (`Allowance.WellFormed` requires `period != "none"` for `entitlement`, and `period = "none"` for `balance`.)
- `source`: `"reported"`, `"counted"`, `"both(lower)"`, or `"both(fresh)"`.
- `overage`: `"refused"` or `{"billed": {"allowance": <String>, "rate": <PosNat>}}`.
- `floor`: optional `Nat` (defaults to `0`).
- `check`: non-empty array of `"claim"` / `"call"`.

### 2.4 `secrets` (`SecretsDecl`)

| Field | Type | Required | Rule / Constraint | Refusal on Failure |
|---|---|---|---|---|
| `secrets.runtime_store` | `String` | Yes | `"cloudflare_secrets_store"`, `"doppler"`, or `"vault"` | `invalidRuntimeStore <store>` |
| `secrets.scope_ref` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty (reference only, never a secret value) | `missing`, `empty`, `inlineSecret`, `invalidRef` |
| `secrets.provisioning_holder` | `String` | Yes | `"owner"` or `"operator_role"` | `invalidProvisioningHolder <holder>` |

### 2.5 `steward` (`StewardDecl` & `MemoryBanksDecl`)

| Field | Type | Required | Rule / Constraint | Refusal on Failure |
|---|---|---|---|---|
| `steward.identity` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty | `missing`, `empty`, `inlineSecret`, `invalidRef` |
| `steward.profile` | `String` | Yes | Non-empty profile name (e.g. `"steward"`) | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `steward.orientation_ref` | `String` | Yes | Non-empty path/ref (e.g. `"AGENTS.md"`) | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `steward.memory_banks` | `Object` | Yes | Object with `class_prefix`, `domain_prefix`, `identity_bank` | `missing "steward.memory_banks"`, `wrongType` |
| `steward.memory_banks.class_prefix` | `String` | Yes | Non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `steward.memory_banks.domain_prefix` | `String` | Yes | Non-empty, no inline secret | `missing`, `wrongType`, `empty`, `inlineSecret` |
| `steward.memory_banks.identity_bank` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty | `missing`, `empty`, `inlineSecret`, `invalidRef` |
| `steward.cadence_delay_s` | `Nat` | Yes | Strictly positive (`> 0`) | `missing`, `wrongType` (includes `0`) |

### 2.6 `execution` (`ExecutionDecl`)

| Field | Type | Required | Rule / Constraint | Refusal on Failure |
|---|---|---|---|---|
| `execution.pool_kind` | `String` | Yes | `"cloud_container"` or `"local_fleet"` | `invalidPoolKind <kind>` |
| `execution.pool_ref` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty | `missing`, `empty`, `inlineSecret`, `invalidRef` |
| `execution.telemetry_tenant` | `Ref` | Yes | `[A-Za-z0-9._-]+`, non-empty | `missing`, `empty`, `inlineSecret`, `invalidRef` |
| `execution.evidence_prefix` | `String` | Yes | Non-empty prefix or `"none"` | `missing`, `wrongType`, `empty`, `inlineSecret` |

---

## 3. Complete Refusal Code Catalogue (`LungSpec.ServiceDecl.Refusal`)

All 19 `Refusal` constructors in `spec/LungSpec/ServiceDecl.lean` and their human-readable messages in `Lung.Onboard.refusalMessage` (`impl/Lung/Onboard.lean`, exiting `2` in `Lung.OnboardMain`):

| Constructor | Trigger Condition | `Lung.Onboard.refusalMessage` |
|---|---|---|
| `.notObject` | Root JSON of `service.json` is not a JSON object | `service declaration must be a JSON object` |
| `.missing key` | Required object or field `key` is absent | `missing required field: <key>` |
| `.wrongType key` | Field `key` has wrong JSON type, or a required positive `Nat` is `0` | `wrong type for field: <key>` |
| `.empty key` | Required string or array `key` is empty (`""` or `[]`) | `empty value for field: <key>` |
| `.invalidRef key value` | `Ref` field `key` contains chars outside `[A-Za-z0-9._-]` or is empty | `invalid ref for <key>: <value>` |
| `.unsupportedVersion v` | `version != 1` | `unsupported service declaration version: <v>` |
| `.invalidProjectKind k` | `project.kind` not in `{"software_forge", "operational_no_repo"}` | `invalid project.kind: <k>` |
| `.unexpectedRepo` | `project.kind = "operational_no_repo"` and `project.repository` is present and non-`null` | `project.repository is forbidden when project.kind = operational_no_repo` |
| `.invalidAutonomyCap c` | `charter.autonomy_cap > 3` | `invalid charter.autonomy_cap (must be 0..3): <c>` |
| `.invalidSilenceDefault s` | `charter.silence_default` not in `{"wait", "hold"}` | `invalid charter.silence_default: <s>` |
| `.invalidRuntimeStore s` | `secrets.runtime_store` not in `{"cloudflare_secrets_store", "doppler", "vault"}` | `invalid secrets.runtime_store: <s>` |
| `.invalidProvisioningHolder h` | `secrets.provisioning_holder` not in `{"owner", "operator_role"}` | `invalid secrets.provisioning_holder: <h>` |
| `.invalidPoolKind k` | `execution.pool_kind` not in `{"cloud_container", "local_fleet"}` | `invalid execution.pool_kind: <k>` |
| `.inlineSecret key` | String at `key` starts with `sk-`, `cfk_`, `ghp_`, `glpat-`, or `-----BEGIN ` | `inline secret value refused in field: <key>` |
| `.providerError err` | Nested `LungSpec.ProviderProfile.decode` failed (see §2.3) | `provider profile error: <reprStr err>` |
| `.migrationOrder prev curr` | Local migration versions are not strictly increasing (`!(prev < curr)`) | `migration versions out of order: <prev> before <curr>` |
| `.migrationMismatch v rec file` | Applied migration `v` checksum `rec` differs from local file checksum `file` | `migration <v> checksum mismatch (applied=<rec>, file=<file>)` |
| `.migrationMissingFile v` | Applied migration `v` in DB is absent from local migration directory | `applied migration <v> is missing from migration directory` |
| `.migrationOutOfOrder v` | Applied migration `v` appears out of sequence relative to local files | `applied migration <v> is out of order` |

**Additional CLI / I/O refusals in `Lung.Onboard` & `Lung.OnboardMain` (all exit `2`):**
- File read or JSON parse error on `service.json`.
- Postgres unreachable (`SELECT 1` fails in `preflight`).
- Non-additive migration planned (`additive = false`, classified `.floorUnrecoverable` with `requires_owner_card = true`) when `--allow-non-additive` is not passed: `non-additive migration requires owner card (floor_unrecoverable)`.
- Invalid CLI subcommand, missing/extra positional argument, or unknown/misplaced flag (`parseArgs`).

---

## 4. `lung-onboard` CLI, Migration Planning, and Deterministic Keys

### 4.1 CLI Subcommands (`impl/Lung/OnboardMain.lean`)

```text
lung-onboard preflight <service.json> [--migrations <dir>] [--profile <host.json>] [--json]
lung-onboard apply <service.json> [--migrations <dir>] [--dry-run] [--allow-non-additive] [--profile <host.json>] [--json]
lung-onboard deactivate <project_slug> [--dry-run] [--profile <host.json>] [--json]
lung-onboard --help
```

Exit codes: `0` on success; `2` on usage error, `Refusal`, non-additive gate refusal, or database error.

### 4.2 Deterministic Keys & Transactional SQL (`ServiceDecl.deriveKeys`, `onboardSql`, `deactivateSql`)

`deriveKeys` derives stable UUIDs via `deterministicUuid`:
- `tenant_id`: `deterministicUuid "tenant:<tenant>"`
- `organisation_id`: `deterministicUuid "org:<tenant>:<organisation>"`
- `portfolio_id`: `deterministicUuid "portfolio:<tenant>:<organisation>:<portfolio>"`
- `project_id`: `deterministicUuid "project:<tenant>:<project.slug>"`
- `charter_id`: `deterministicUuid "charter:project:<project_id>"`
- `steward_id`: `deterministicUuid "identity:<tenant>:<steward.identity>"`
- `wake_key`: `"onboard:<project.slug>:v<version>"`

`onboardSql` executes one `begin; ... commit;` transaction upserting `lung.tenants`, `lung.organisations`, `lung.portfolios`, `lung.projects`, `lung.charters`, `lung.identities`, `lung.project_assignments`, and `lung.steward_wakes` (`kind = 'timerWake'`, `on conflict (idempotency_key) do nothing`).

`deactivateSql` runs one `begin; ... commit;` transaction setting `lung.projects.status = 'archived'`, `lung.project_assignments.active = false`, and inserting a `lung.holds` row (`scope_type = 'project'`, `reason = 'deactivated'`).

### 4.3 Migration Planning (`planMigrations`)

When `--migrations <dir>` is supplied, `Lung.Onboard` reads `NNNN_*.json` / `NNNN_*.sql` files (hashed with SHA-256) and compares them against `pgroll.migrations` (`where done = true`):
- Versions must be strictly increasing (`checkStrictOrder`).
- Applied migrations must match a prefix of local files by version and checksum (`matchApplied`).
- Unapplied JSON migrations with `"additive": false` produce `.floorUnrecoverable` (`requires_owner_card = true`), blocking `apply` unless `--allow-non-additive` is explicitly supplied.
- Re-running `planMigrations` once all files are applied returns `[]` (`planMigrations_idempotent`).

---

## 5. Related Configuration Surfaces (`.land/land.conf` & `lung.host_profiles`)

Two companion configuration files sit beside `service.json` (documented here per `04-roadmap.md` §3.2):

1. **`.land/land.conf`** (for `software_forge` repos using `vbm-land`; **RUNNING**):
   - `LAND_BASE=main` — target integration branch.
   - `LAND_PROTECTED=.land/* .lung/*` — paths mounted read-only in worker jails (`LungSpec.ProtectedPlan`).
   - `LAND_TEST_CMD` — fast gate executed by `.land/land-direct` on the rebased commit.
   - `LAND_RC_CMD` / `LAND_RC_TIMEOUT` — full release-candidate validation command.
   - `LAND_REUSE=1` — skips re-running Tier 1 when `main` moved only in disjoint areas.
   - `LAND_CONVENTIONAL=0` — disables conventional-commit subject enforcement.
   - `LAND_AUTHORS` — allowed author/committer email address(es).
2. **`lung.host_profiles` (`LungSpec.HostProfileDb` — SPECIFIED, unwired):**
   - Stores per-host `host_id` (`isSafeWord`), `labels`, `repos` (`RepoUrl.validName`), `repo_urls` / `repo_url_template` (`{name}` placeholder), `credentials` (`scope` / `login` / `broker`, never raw secret values), `limits` (`calls_per_hour`, `http_ms`, `py_ms`, optional `fuse_pico`, `claim_reserve_gb`), optional `telemetry_sink`, optional `judge`, and `updated_at`.
   - Fails closed on missing `host_id`/`updated_at`, unsafe words, foreign credential projects, non-positive limits, or raw secret keys (`secret`, `api_key`, `password`, `token`, `private_key`).

---

## 6. Candour & Unverified Claims

- **Not executed in this sandbox:** No `lake build`, `scripts/tier1.sh`, `lung-onboard`, or `psql` commands were executed while authoring this document; all field names, types, and refusal constructors are cited directly from `spec/LungSpec/ServiceDecl.lean`, `spec/LungSpec/ProviderProfile.lean`, `spec/LungSpec/HostProfileDb.lean`, `impl/Lung/Onboard.lean`, and `impl/Lung/OnboardMain.lean`.
- **Wiring note:** `LungSpec.ServiceDecl` is currently unwired from `lakefile.lean` executables, and `lung-onboard` (`impl/Lung/OnboardExe.lean` / `OnboardMain.lean`) is not yet registered as a `lean_exe` target in `lakefile.lean`.
