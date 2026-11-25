# State in the Database, Part 2 of 3: Configuration, Identity, Records, Contracts, and Bootstrap

Status: design specification (documents only, 2026-11-22). Builds directly on `docs/studies/state-db/schema.md` (Part 1) and governs every remaining kind of state in `docs/studies/steward-state/inventory.md`. No `spec/`, `impl/`, `pool/`, `scripts/`, profile, or charter files are modified by this document.

---

## 0. Governing Rules Applied Here

1. **All factory state lives in the shared Postgres database (`0080-state-lives-in-the-database.md`).** Local LAN Postgres and managed cloud Postgres run the **exact same schema, migrations, RLS policies, and Lean/driver code**; only the connection pointer differs.
2. **Code-related state lives in the repository (for projects that have one).** For a software project on a git forge, `.land/` (areas, settings, pins and lock, skills lock, protected paths), vendored libraries, specs, proofs, gate scripts, generated baselines, and repo-local conventions live in git, read from `main`. For a project without a repository (a farm, company, research programme, or household), its artifacts live in its own domain store referenced by pointer; its factory state still lives in the shared Postgres database.
3. **ClickHouse is for output only.** Telemetry events, journals, logs, metrics, and rollups are append-only analytical output in ClickHouse (or object storage indexed by pointer). Control-plane code never reads ClickHouse to decide or act.
4. **No feature flags (`0081-no-feature-flags.md`).** There are no boolean rollout toggles in any table, host profile, or environment variable. Configuration **values** (provider routes, runaway ceilings, capacity facts, membership) are data rows; changes that replace old behaviour delete what they replace.
5. **No caps of our own (`docs/limits.md`).** Every numeric ceiling in `limits` protects the machine or money and names the harm it prevents. Nothing limits what a model reads, produces, or does below its context window.
6. **Triggers are inbox messages (`pgmq`).** No systemd timer, cron job, or daemon loop starts a steward, being, or triage handler.
7. **Generic and open source.** No product, person, machine, or forge name appears in schemas, specs, or defaults; all such values are data rows.

---

## 1. Host and Profile Configuration (Splitting `host.json`)

Today `~/.lung/host.json` mixes **facts about the machine** with **fleet/project policy** (models, routes, failover, credentials, agent environment, limits). Under `0080` and `0072` (including the 2026-11-22 Addendum), `host.json` is deleted as a state file and split strictly along the **host-facts vs. project-policy** boundary:

- **On the host (outside DB):** ONLY the database connection pointer (endpoint + credential from the secret manager).
- **In Postgres — Host Facts (`lung.hosts`, `lung.host_credential_bindings`, `lung.host_capacities`):** What is true of this machine.
- **In Postgres — Project & Profile Policy (`lung.project_providers`, `lung.project_model_routes`, `lung.agent_profiles`):** What runs, how it routes, what pays, and what environment an agent receives.

### 1.1 What Belongs to the Host (`lung.hosts` and `lung.host_credential_bindings`)

```sql
create table if not exists lung.hosts (
  host_id            uuid primary key,
  tenant_id          uuid not null,
  host_name          text not null check (host_name ~ '^[a-z0-9][a-z0-9._-]{0,62}$'),
  host_class         text not null check (host_class <> ''),       -- e.g. 'workstation', 'cloud-microvm'
  status             text not null default 'active'
                       check (status in ('active', 'draining', 'retired')),
  -- Machine capacity & headroom facts (never policy)
  lanes              jsonb not null default '[]'::jsonb,          -- [{name, slots, mem_gb}]
  claim_reserve_gb   integer not null check (claim_reserve_gb >= 0),
  pressure_ceil_pm   integer not null check (pressure_ceil_pm between 1 and 1000),
  mem_ceil_pm        integer not null check (mem_ceil_pm between 1 and 1000),
  disk_floor_gb      integer not null check (disk_floor_gb >= 0),
  mem_floor_gb       integer not null check (mem_floor_gb >= 0),
  served_projects    uuid[] not null default '{}',                -- projects this host has clones/access for
  labels             text[] not null default '{}',
  -- Host-local operational knobs (non-policy execution environment)
  scope_slice        text not null default '',
  scope_bind_unit    text not null default '',
  orphan_grace_s     integer check (orphan_grace_s is null or orphan_grace_s > 0),
  -- Live heartbeat/headroom snapshot published by the host loop for fleet freeSlots
  free_slots         integer not null default 0 check (free_slots >= 0),
  last_heartbeat_at  timestamptz,
  version            bigint not null default 1 check (version >= 1),
  created_at         timestamptz not null default now(),
  updated_at         timestamptz not null default now(),
  unique (tenant_id, host_name)
);

-- Which credential references this host can fetch and HOW (never secret values)
create table if not exists lung.host_credential_bindings (
  host_id            uuid not null references lung.hosts (host_id),
  tenant_id          uuid not null,
  credential_ref     text not null check (credential_ref ~ '^[A-Za-z0-9._-]+$'),
  project_id         uuid not null,                               -- must be in host's served_projects
  credential_source  text not null check (credential_source in ('scope', 'login', 'broker')),
  binding_spec       jsonb not null check (jsonb_typeof(binding_spec) = 'object'),
  -- binding_spec shapes:
  --   scope:  {"launcher": ["<cmd>", ...], "names_cmd": ["<cmd>", ...]}
  --   login:  {"store_ref": "<path_or_secret_name>"}
  --   broker: {"endpoint": "<url>", "run_identity_ref": "<ref>"}
  active             boolean not null default true,
  updated_at         timestamptz not null default now(),
  primary key (host_id, credential_ref)
);
```

**Why `free_slots` and `last_heartbeat_at` live on `lung.hosts`:** Part 1 (`schema.md` §1.6) and `inventory.md` noted that `StewardPlan` needs fleet-wide `freeSlots` without SSHing to every box. Each host updates its own `free_slots` and `last_heartbeat_at` in `lung.hosts` on tick; stewards sum `free_slots` across `status = 'active'` hosts whose `last_heartbeat_at` is fresh.

### 1.2 What Belongs to the Project and Profile (`lung.project_providers`, `lung.project_model_routes`, `lung.agent_profiles`)

Project model policy already has its migration tables in `pool/sql/provider_config.sql` (`lung.project_providers`, `lung.project_model_routes`, `lung.project_provider_history`). Completing the split removes `model`, `classes`, `route_default_class`, `route_default_level`, `agent_env`, and `memory` from host files:

```sql
-- Profile policy (worker, steward, investigator, reviewer, being, etc.)
-- Role is purely data (0006, 0028); no code path branches on profile_name.
create table if not exists lung.agent_profiles (
  profile_id         uuid primary key,
  tenant_id          uuid not null,
  scope_type         text not null check (scope_type in ('tenant', 'organisation', 'portfolio', 'project')),
  scope_id           uuid not null,
  profile_name       text not null check (profile_name ~ '^[a-z0-9][a-z0-9._-]{0,62}$'),
  default_class      text not null check (default_class ~ '^[A-Za-z0-9._-]+$'),
  route_default_lvl  text not null default 'low',
  tool_set           text[] not null default '{}',
  read_only          boolean not null default false,
  agent_env          jsonb not null default '{}'::jsonb,          -- non-secret env vars only; credential keys stripped by ProviderEnv
  orientation_tpl    text not null default '',                    -- base prompt disposition (never a secret)
  version            bigint not null default 1 check (version >= 1),
  updated_at         timestamptz not null default now(),
  unique (scope_type, scope_id, profile_name)
);
```

### 1.3 Failover State and Zero-Touch Provider/Model Switching

To support `0072` Addendum's pure `Failover.choose` without a host restart:

- **`lung.provider_observations`:** `(tenant_id, project_id, provider_ref, observed_kind, detail, observed_at)` records the latest typed provider observations (`ok | refused | forbidden | quota | auth | overflow | stuck | unreachable`).
- **How a model or provider change takes effect on the next claim:**
  1. An operator (via UI/CLI) updates one row in `lung.project_model_routes` (or `lung.project_providers`) and appends to `lung.project_provider_history` in one transaction.
  2. When any host runs `dispatch tick` / `lung-work` to claim a queued item, it reads `(lung.project_providers, lung.project_model_routes, lung.provider_observations, lung.allowance_ledger)` from Postgres at claim time.
  3. `Failover.choose` selects the active route entry; `resolve` checks `lung.host_credential_bindings` for the winning `provider_ref`. If this host lacks the binding, it declines (`noHostBinding`) and leaves the item `ready` for another host.
  4. **Zero host files touched, zero host restarts, zero feature flags.**

### 1.4 What Is Deleted from Host Files

When this slice lands: `~/.lung/host.json` is deleted (replaced by the DB pointer only). Host-wide `model`, `classes`, `agent_env`, `memory`, `queue`, `repos`, `repo_urls`, `credentials`, `usd_cap`, and every rollout switch (`addressed`, `identities`, `wake`, `telemetry`, `provider_profiles`) cease to exist as host files.

---

## 2. Identities, the Mesh, and Memory Bank Pointers

Today `~/.lung/mesh.json` holds `identities` per host and risks drift across hosts. Under `0028`, `0029`, `0053`, and `0073`, an identity is a **tenant-scoped database row**—never a host file and never a process lock.

### 2.1 Registry of Beings, Stewards, and Assignments

```sql
create table if not exists lung.identities (
  identity_id        uuid primary key,
  tenant_id          uuid not null,
  slug               text not null check (slug ~ '^[a-z0-9][a-z0-9._-]{0,62}$'),
  display_name       text not null check (display_name <> ''),
  kind_label         text not null check (kind_label in ('project_steward', 'portfolio_steward', 'org_steward', 'being', 'service')),
  profile_id         uuid not null references lung.agent_profiles (profile_id),
  orientation_text   text not null default '',                    -- identity-specific disposition (AGENTS.md/persona prose)
  -- Memory bank pointers (0073): exact bank names, never secret tokens
  identity_bank      text,                                        -- e.g. '<identity>-v2', nullable for nameless/non-being
  class_bank_prefix  text not null default 'lung-class-',
  domain_bank_prefix text not null default 'lung-domain-',
  memory_zdr         boolean not null default true,
  -- Channel bindings for gateway routing (0029, gateway.md §4)
  channel_bindings   jsonb not null default '{}'::jsonb,          -- {"telegram_chat_id": ..., "web_principal_id": ...}
  active             boolean not null default true,
  version            bigint not null default 1 check (version >= 1),
  created_at         timestamptz not null default now(),
  updated_at         timestamptz not null default now(),
  unique (tenant_id, slug)
);

-- Maps which steward identity watches which project, portfolio, or organisation
create table if not exists lung.scope_assignments (
  assignment_id      uuid primary key,
  tenant_id          uuid not null,
  scope_type         text not null check (scope_type in ('organisation', 'portfolio', 'project')),
  scope_id           uuid not null,
  identity_id        uuid not null references lung.identities (identity_id),
  active             boolean not null default true,
  assigned_at        timestamptz not null default now(),
  unique (scope_type, scope_id, identity_id)
);
```

### 2.2 Memory Endpoint and Bank Pointers (`memory` Schema on Same Postgres Server)

Per `0073` and the owner's premise, fuzzy experiential memory lives in its **own schema (`memory`, using `pgvector`) on the same Postgres server**—separate from exact operational state in `lung`:

- **No `memory` object in host profiles:** The `memory` block (`url`, `token_env`, `zdr`, `profile`, `class_prefix`, `domain_prefix`, `identity_bank`) moves out of `host.json`.
  - `class_prefix`, `domain_prefix`, `identity_bank`, and `zdr` live in `lung.identities` (and `lung.projects.memory_zdr` for nameless workers).
  - `LungSpec.MemoryBanks.attach` computes the exact three scopes (`class`, `domain`, optional `identity`) at claim time from `lung.identities` + `lung.agent_profiles` + `item.project_id`.
  - The memory service connection uses the same Postgres pointer (or a tenant-level `lung.service_endpoints` row with `token_ref` resolved from the host's secret manager, never a secret value in DB).
- **Concurrency without locks (`0028` §4):** Many instances of one identity (a relational being or a project steward) can run on different hosts simultaneously. `lung.identities` has **no lease column**. Thread ordering for conversational beings uses `Addressing.thread` (`thread:<thread_key>` in `queue_entries.keys`), and memory writes use idempotent keys (`lung:<run_id>:<part|note:n>`).

---

## 3. Decisions, Limits, Scoreboard, and Allowance Ledger

### 3.1 Decision Records vs. Design Documents (Owner's Ruling A)

Part 1 (`schema.md` §2) defines `lung.decisions`, `lung.decision_links`, and `lung.decision_events`. Applying the owner's 2026-11-22 ruling cleanly separates the two artifacts:

| Aspect | Decision Record (Audit Trail) | Design Document (Authored Prose) |
|---|---|---|
| **Home** | **Postgres (`lung.decisions`, `lung.decision_links`)** for **every** project (software or non-software). | **Software project:** markdown in the git repository (e.g. `docs/studies/`, `docs/theory/`, `docs/decisions/00*.md`). **Non-software project:** domain artifact store (e.g. object store, document folder), referenced by pointer. |
| **Owns** | `decision_number`, `status` (`proposed \| accepted \| superseded \| rejected`), `decided_by`, `decided_at`, `supersedes`, `scope`, `areas`, and `binds` (what it constrains). | The engineering reasoning, proofs explanation, trade-off analysis, and examples. |
| **Cross-references** | `design_doc_refs` JSONB array: `[{"kind": "git_path", "repo": "...", "path": "docs/...", "commit_sha": "..."}]` or `[{"kind": "uri", "uri": "...", "digest": "..."}]`. | May cite decision IDs/numbers (`0080`, `0081`), never duplicates status or supersession chains. |
| **How recalled** | Typed SQL/Lean query (`StatePort.loadDecisionsFor` filtered by `scope` + `areas` + `status = 'accepted'`, supersession-aware) **AND** indexed into `memory` schema so semantic search finds relevant decisions. | Indexed into `memory` schema (derived, rebuildable cache—never authoritative state) for automatic recall by agents and Ask chats. |
| **Existing `docs/decisions/00*.md`** | One-time import extracts `(number, title, status, date, decided_by, supersession, what_it_binds, design_doc_ref)` into `lung.decisions`. | Remains in git as the authored design rationale that `design_doc_refs` points to; status/supersession headers in markdown are no longer authoritative. |

**Boundary check:** Does a decision document belong in git or Postgres? Applying the rule: *status, who decided, when, and supersession* are factory/audit state → **Postgres**. *Authored prose explaining how the system is built* is code-adjacent documentation → **git** (for software) or **domain store by pointer** (for non-software). Neither copies the other.

### 3.2 Runaway Limits (`lung.limits`)

Every numeric ceiling that protects the machine or money (`docs/limits.md`) moves from host profiles and environment defaults into `lung.limits`—**requiring a non-empty `harm_prevented` column** so no cap of our own can be inserted without naming the harm:

```sql
create table if not exists lung.limits (
  limit_id           uuid primary key,
  tenant_id          uuid not null,
  scope_type         text not null check (scope_type in ('tenant', 'organisation', 'portfolio', 'project', 'host_class')),
  scope_id           uuid not null,
  limit_key          text not null check (limit_key <> ''),
  -- e.g. 'fuse_pico', 'calls_per_hour', 'http_silence_ms', 'prep_s', 'build_s', 'wall_s', 'orchestrate_wall_s', 'tick_watchdog_s'
  limit_value        numeric(39,0) not null check (limit_value > 0),
  unit               text not null check (unit <> ''),             -- 'pico_usd', 'calls', 'ms', 's', 'bytes', 'items'
  harm_prevented     text not null check (length(trim(harm_prevented)) > 0),
  updated_by         uuid not null,                               -- FK -> principals
  version            bigint not null default 1 check (version >= 1),
  updated_at         timestamptz not null default now(),
  unique (scope_type, scope_id, limit_key)
);
```

### 3.3 Scoreboard Floors, Targets, and Weights

**Boundary check (explicitly required by the boundary rule):**
Today `scripts/scoreboard/<binary>.txt` holds `(binary, unspecified_mass, deciding, exe_bytes)`. Is the scoreboard floor **code-related gate state** (in git) or **factory state** (in Postgres)?

- **Under the boundary rule:** `scripts/scoreboard/<binary>.txt` is read by `scripts/scoreboard.sh` during local builds/CI, and `docs/scorecard.md` holds targets/weights. However, the **hard rule** explicitly lists *"a scoreboard floor or a target"* as factory state in Postgres, and `inventory.md` documents that storing `scripts/scoreboard/*.txt` in git caused **11+ merge conflicts (`conflictUnresolved`)** when concurrent landings edited the shared baseline files (Case C1 in `self-healing/design.md`).
- **Resolution (no duplication):**
  - **What stays in git:** `scripts/ClosureGate.lean` and `scripts/scoreboard.sh` (the **measurement code** that computes `unspecified`, `deciding`, and `exe_bytes` as typed JSON for a commit).
  - **What lives in Postgres (`lung.scoreboard_floors`, `lung.scoreboard_resets`, `lung.goal_metrics`):** The **enforced floors** (ratchet state), **owner targets**, **goal weights**, and **metric definitions**.
  - **Contract:** `scoreboard.sh --check` (or `lung-check`) queries `lung.scoreboard_floors` via `StatePort` (or compares against the latest floor fetched at claim time). Ratchet banking (`--write` / `integrate`) calls a single transactional `UPDATE` (`new_floor = LEAST(old_floor, measured)`) in Postgres—eliminating git merge conflicts on baseline files forever.

```sql
create table if not exists lung.scoreboard_floors (
  project_id         uuid not null,
  subject_key        text not null,                               -- binary name or metric key
  metric_kind        text not null check (metric_kind in ('unspecified_mass', 'deciding_mass', 'exe_bytes', 'block_rate_pm', 'idle_hours', 'custom')),
  direction          text not null check (direction in ('lower', 'higher')),
  floor_value        numeric(39,0) not null,
  target_value       numeric(39,0),                               -- owner-set target (nullable)
  goal_id            uuid references lung.goals (goal_id),        -- every metric serves a goal (stewardship.md §3.1)
  weight             integer not null default 1 check (weight >= 0),
  last_commit_sha    text not null default '',
  updated_at         timestamptz not null default now(),
  primary key (project_id, subject_key, metric_kind)
);

create table if not exists lung.scoreboard_resets (
  reset_id           uuid primary key,
  project_id         uuid not null,
  subject_key        text not null,
  metric_kind        text not null,
  old_floor          numeric(39,0) not null,
  new_floor          numeric(39,0) not null,
  reason             text not null check (reason <> ''),
  authorized_by      uuid not null,                               -- FK -> principals (owner only)
  ask_id             uuid references lung.asks (ask_id),
  created_at         timestamptz not null default now()
);
```

### 3.4 Budget Envelopes and the Allowance Ledger (`0071`)

Budget envelopes live on `lung.charters` (`budget_amount_pico`, `budget_window_s`, `policy_ceilings` at `'organisation' | 'portfolio' | 'project'` scopes; `schema.md` §4.2). Per-credential entitlements and spend accounting (`0071`) live in two tables:

```sql
-- Allowance definitions (one per credential_ref; mirrors 0071 §1)
create table if not exists lung.allowances (
  allowance_id       text primary key check (allowance_id <> ''),
  tenant_id          uuid not null,
  project_id         uuid not null,
  unit               text not null check (unit ~ '^(money\([A-Z]{3}\)|requests|tokens|credits)$'),
  grant_kind         text not null check (grant_kind in ('entitlement', 'balance', 'unlimited')),
  grant_amount       numeric(39,0) check (grant_amount is null or grant_amount >= 0),
  period_kind        text not null check (period_kind in ('reset_at', 'rolling', 'none')),
  period_param       text not null default '',                    -- ISO timestamp / rolling seconds
  source_kind        text not null check (source_kind in ('reported', 'counted', 'both_lower', 'both_fresh')),
  overage_kind       text not null check (overage_kind in ('refused', 'billed')),
  overage_rate_pico  numeric(39,0),
  overage_money_id   text references lung.allowances (allowance_id),
  floor_amount       numeric(39,0) not null default 0 check (floor_amount >= 0),
  check_points       text[] not null default '{claim}',           -- subset of {'claim', 'call'}
  cost_fn_spec       jsonb not null,                              -- perToken / perRequest / tokens / reported
  updated_at         timestamptz not null default now()
);

-- Append-only ledger (schema.md §5.1, CAS-fenced by (allowance_id, version))
-- Entry kinds: 'reserve' | 'settle' | 'release' | 'topup' | 'snapshot' | 'drift'
-- cost_reported vs cost_computed: every settle row carries `cost_source` ('reported' | 'computed')
-- so audit views distinguish provider-reported usage.cost from token-computed cost.
```

`lung.allowance_ledger` (already defined in `schema.md` §5.1) adds `cost_source text not null default 'computed' check (cost_source in ('reported', 'computed', 'none'))` and `period_id text not null`. Two hosts racing on the last of an allowance execute compare-and-append at `(allowance_id, expected_version)`: Postgres `UNIQUE (allowance_id, version)` guarantees at most one winner (`append_stale_none`).

---

## 4. Cursors, Leases, Holds, Serialisation Keys, and Steward Reported State

Every host-local cursor (`CURSORFILE`), lock file, or kill-switch file (`~/.lung/pgmq/pool.off`, `fleet-published.json`) is deleted and replaced by Postgres rows:

| Today's File / Mechanism | Postgres Table / Column | Concurrency & Invariants |
|---|---|---|
| `CURSORFILE` (`lung-queue blocks`) | **`lung.steward_cursors`** (`last_seen_outcome_at`, `last_seen_outcome_msg_id`, `last_seen_ask_at`) | Keyed by `(project_id, steward_identity_id)` (or named consumer key). Updated inside the same transaction that reacts/enqueues triage; survives host death and cross-host wakes. |
| `last_reported_at`, `last_reported_status` | **`lung.steward_cursors`** (`last_reported_at`, `last_reported_status`) | Ensures `StewardReport.due` emits a report only when state changed since `last_reported_at`, regardless of which host ran the previous steward wake. |
| `~/.lung/fleet-published.json` | **`lung.publish_cursors`** `(tenant_id, target_key PK, last_hash text, published_at timestamptz)` | Any host publishing `fleet.v1` compares canonical SHA-256 against `last_hash` and skips unchanged snapshots. |
| `~/.lung/pgmq/pool.off` | **`lung.holds`** (`scope_type = 'host' \| 'fleet' \| 'project' \| 'item' \| 'away'`) | Draining a host sets an active `holds` row for `target_id = host_id` (or sets `lung.hosts.status = 'draining'`). Visible to all stewards and `fleet.v1`. |
| Leases (`claimed.json` + `vt`) | **`pgmq.q_<queue>.vt` + `lung.hold (q, msg_id, gen, host)`** | Fenced by `(msg_id, gen)` delivery number. Dead leases are reaped atomically by `lung.reap` (`FOR UPDATE SKIP LOCKED`) and settled in `allowance_ledger`. |
| Serialisation keys (`file:<p>`, `thread:<t>`, `about`) | **`pgmq` message `body.keys` + `body.about`** | Evaluated deterministically by `Backlog.select` / `Queue.keysFree` over `lung.snapshot` before `lung.claim`. |

---

## 5. Run Records, Journals, and Spools

Today a kept run creates a directory on the worker host (`$LUNG_HOME/runs/<id>/`) holding `claimed.json`, `scope`, `patch`, `report`, `.beat`, `journal.jsonl`, and stdout/stderr logs, plus a telemetry spool (`<spool_dir>/<run>.jsonl` + `.ship/<run>.cursor`).

### 5.1 Split Between State (Postgres) and Output (ClickHouse / Object Store)

| Artifact | Store | Why |
|---|---|---|
| **Run state & metadata (`lung.runs`)** | **Postgres (state)** | Active runs must be visible across hosts for `fleet.v1`, orphan detection, `steer` targeting, and `claim_reserve_gb` accounting. |
| **Outcome, spend, commit SHA, block kind (`lung.outcome`)** | **Postgres (state)** | Control-plane state read by `StewardPlan`, `Backlog`, `AllowanceLedger`, and `Verify`. |
| **Execution telemetry (`tick`, `run`, `modelCall`, `gateStep`)** | **ClickHouse (output)** | High-volume time-series output (`TelemetryEvent`), written directly (or via short-lived memory buffer) with `(tenant_id, project_id, run_id, seq)` join keys. |
| **Agent journal, stdout/stderr, kept patch** | **ClickHouse or Object Store (output)** *(indexed in `lung.runs` by pointer)* | Large append-only execution artifacts for `flight.v1` and `chat.v1`. Never read by control-plane code to decide dispatch. |

```sql
create table if not exists lung.runs (
  run_id             uuid primary key,
  tenant_id          uuid not null,
  project_id         uuid not null,
  item_id            text not null,
  queue_name         text not null,
  msg_id             bigint not null,
  gen                integer not null,
  host_id            uuid not null references lung.hosts (host_id),
  identity_id        uuid references lung.identities (identity_id),
  profile_name       text not null,
  status             text not null check (status in ('preparing', 'running', 'finishing', 'ended', 'reaped')),
  -- Live worker health (replaces local .beat mtime checks)
  last_beat_at       timestamptz not null default now(),
  scope_unit         text not null default '',                    -- systemd scope name on host_id (host-local cleanup only)
  -- Output pointers (never raw blobs in Postgres)
  journal_uri        text not null default '',                    -- ClickHouse partition key or object-store URI
  patch_uri          text not null default '',                    -- kept patch URI for rescue/audit
  log_uri            text not null default '',
  commit_sha         text not null default '',
  image_digest       text not null default '',
  started_at         timestamptz not null default now(),
  ended_at           timestamptz
);
create index if not exists idx_runs_active_host on lung.runs (host_id, status) where status in ('preparing', 'running', 'finishing');
create index if not exists idx_runs_item on lung.runs (project_id, item_id, started_at desc);
```

### 5.2 Eliminating the Local Telemetry Spool (`<spool_dir>`)

- **Why the local `.ship/<run>.cursor` spool existed:** To survive `lung-work` exiting before ClickHouse accepted rows.
- **Database-first replacement:**
  - `lung.runs` holds the authoritative run lifecycle and `journal_uri` / `patch_uri` pointers.
  - Analytical events (`TelemetryEvent`) stream to ClickHouse; if ClickHouse is temporarily unreachable during a run, the run's outcome and `lung.runs` state in Postgres are **unaffected** (ClickHouse is output only). A retryable delivery queue or object-store flush handles analytical durability without keeping state files on the worker host.
  - Rescue of a gate-blocked patch (`0053` duty 7) fetches `patch_uri` from `lung.runs` on **any** host—no longer trapped on the disk of the host that happened to run the failed attempt.

---

## 6. Contract Between the Repository Gate and the State Database

Per the owner's binding boundary, `.land/` (settings, areas, pins and lock, skills lock, protected paths), specs, proofs, and gate scripts (`scripts/tier1.sh`, `scripts/tier1-clean`) **stay in the git repository** as code-related state, read from `origin/main` and cloned per host. The gate must **never depend on Postgres** to validate or fast-forward push a commit.

### 6.1 What a Worker Reads from Each Side

| Source | What Is Read | When Read |
|---|---|---|
| **Git clone (`origin/main` + CoW worktree)** | Source code, Lean specs/proofs, `.land/` config (`areas`, `protected-paths.txt`, `pins.lock`), `.land/land.d/prepare`, `mise.toml`, `scripts/tier1.sh`. | At worktree creation and during gate validation (`land-direct`). |
| **Shared Postgres (`StatePort`)** | `items` (brief, `done_when`, `files`), `initiatives` & `goals`, `charters` (budget, ceilings), `decisions` (accepted for project + areas), `project_providers` & `project_model_routes`, `allowances` & `allowance_ledger`, `hosts` & `host_credential_bindings`, `identities`, and `memory` lessons. | At **claim time** (`lung-dispatch` / `lung-work` start). |

### 6.2 Recording Landing Outcomes Without Coupling the Gate to Postgres

1. **Gate remains pure over git + local build:** `.land/land-direct` rebases onto `origin/main`, runs `scripts/tier1.sh`, and executes the fast-forward `git push`. It produces a **typed JSON landing summary** on stdout/file descriptor (`commit_sha`, `base_sha`, `areas_touched`, `gate_steps` with durations, `scoreboard_measured` `{unspecified, deciding, exe_bytes}`, `validation_mode: "full" | "reused"`). It never opens a Postgres connection.
2. **Harness (`lung-work` / `lung-orchestrate`) records the outcome:** After `land-direct` returns exit `0` and its typed JSON summary:
   - The harness calls `lung.finish(q, msg_id, gen, outcome_body)` (recording `commit_sha`, `areas_touched`, and `scoreboard_measured` in `lung.outcome` and `lung.runs`), updates `lung.items.status = 'landed'`, settles `lung.allowance_ledger`, and banks any improved `scoreboard_floors` (`LEAST(old_floor, measured)`).

### 6.3 What Happens If Postgres Is Unreachable During or After a Landing

Because `land-direct` does not depend on Postgres, a **claimed, already-running worker** may finish `tier1.sh` and push a valid commit to `origin/main` while Postgres is momentarily unreachable:

- **Validation & push succeed safely:** The code on `origin/main` passed every Tier 1 check; git's fast-forward lock ensured no conflict.
- **No silent loss, no local fallback state:**
  1. `lung-work` **waits and retries** `lung.finish` with exponential backoff until either Postgres returns or the worker's `orchestrate_wall_s` / process terminates (fail-closed: it never writes an outcome to a local spool file to "pretend" it finished).
  2. If `lung-work` exits before Postgres returns, the `pgmq` lease eventually expires and `lung.reap` marks the delivery `blocked(runFailed, leaseLapsed)`.
  3. **Idempotent reconciliation:** When a steward (or a re-claimed retry) inspects the item, `land-direct` / git check sees `Task-ID: <item_id>` is **already an ancestor of `origin/main`** (a deterministic git plumbing check, not prose parsing). The steward/reconciler records the `landed` outcome with that `commit_sha` and closes the item without re-running or duplicating work.
  4. **New claims fail closed:** While Postgres is unreachable, `lung-dispatch` / `lung-serve` cannot read `lung.snapshot` or `hosts`, so **zero new items are claimed** until the database returns.

---

## 7. Bootstrap, Migrations, Fail-Closed Behaviour, and Backup/Restore

### 7.1 The One Host Secret: The Database Pointer

A fresh host (or ephemeral cloud worker) holds **nothing** from the repository's state files. Its only external configuration is the **database pointer** injected from the secret manager (`DATABASE_URL` or `(PGHOST, PGPORT, PGDATABASE, PGUSER, PGPASSWORD, PGSSLMODE)`):

- **No fallback:** If `DATABASE_URL` / pointer is missing or Postgres is unreachable, every binary (`lung-serve`, `lung-dispatch`, `lung-work`, `lung-queue`, `lung-gateway`) **waits (bounded by connection retry/backoff) and fails closed**. There is no local JSON file, no SQLite cache, and no offline spool.
- **Secret manager scope:** Each host's secret-manager token grants read access to (a) the Postgres pointer for its scoped `h_<host>` role and (b) the runtime credential scopes of its `served_projects` (`0072` §5).

### 7.2 Fresh Host Registration

1. **Provision role (admin/infra step):** Create Postgres login role `h_<host_name>` (non-superuser, member of `lung_host` with RLS scoped to `tenant_id`).
2. **Start host with pointer:** Host boots `lung-serve` with its Postgres pointer.
3. **Verify schema:** Startup checks `lung.schema_migrations` against the binary's compiled `LungSpec.Migrations` `(version, checksum)` prefix. Any mismatch fails closed (exit 2).
4. **Upsert host registration:** Host registers/updates its row in `lung.hosts` (`host_name`, `host_class`, measured `claim_reserve_gb`, `lanes`, `served_projects`, `free_slots`) and populates `lung.host_credential_bindings` (with credential references, never secret values).
5. **Ready to claim:** On the next tick (or `LISTEN lung_ready` hint), the host participates in `lung.claim`.

### 7.3 Migrations: Application and Verification

Per `schema.md` §5.3:
- **Lean-first definition:** `LungSpec.Migrations` defines every migration as `(version, name, additive, reversible, sql, checksum)`.
- **Identical SQL:** Generated `migrations/NNNN_<name>.sql` files run identically against local LAN Postgres and managed cloud Postgres, using only standard Postgres DDL + `pgmq`.
- **Execution:** `lung-migrate apply` (with a dedicated admin role, never a worker role) runs inside a transaction per migration, acquires a Postgres transaction advisory lock (`pg_advisory_xact_lock`) so concurrent runners serialize cleanly, verifies `(version, checksum)` prefix match on `lung.schema_migrations`, applies pending migrations in order, and records each checksum.
- **Verification:** Every binary checks `schema_migrations` at startup; `StatePortCheck` verifies migration idempotence and checksum enforcement.

### 7.4 Backup, Restore, and Blast Radius

- **Backup:** Standard Postgres physical backups + WAL archiving (Point-in-Time Recovery) on both local Postgres (e.g. `pgBackRest` / `pg_basebackup` to off-host object storage) and managed Postgres (platform PITR + daily logical snapshots).
- **Restore drill:** Restore Postgres to a point in time, point hosts at the restored endpoint, and start `lung-serve`:
  - Any `pgmq` lease that was active at the backup instant expires after `vt`, and `lung.reap` cleanly marks/recovers it.
  - Any code already pushed to `origin/main` between the backup instant and restore is reconciled by `Task-ID` ancestry in git.
- **What is lost if Postgres is lost past the last backup (RPO):**
  - **Not lost:** All source code, Lean specs, proofs, `.land/` gate config, and authored design prose (in git); all analytical telemetry and archived journals/patches already flushed to ClickHouse / object storage.
  - **Lost (between last WAL/snapshot and failure):** In-flight plan mutations, newly opened/answered `asks` not yet replayed, un-backed-up `allowance_ledger` reservations/settlements, recent `decisions` records, and `steward_cursors` positions (requiring stewards to re-scan recent outcomes from the last known timestamp).

---

## 8. What Is Read by an Agent (The Typed Orientation Bundle)

An agent's sandbox (`Jail`) has **no network access and no Postgres connection** (`docs/studies/self-healing/design.md` §0). It sees only its git worktree and the environment/files prepared for it by `lung-work` at claim time.

### 8.1 The Typed Orientation Bundle (`OrientationBundle`)

Before starting `lung-orchestrate` / `lung-agent` inside the sandbox, `lung-work` (running outside the jail with Postgres access via `StatePort`) queries the database **once at claim time** and materialises a single read-only typed JSON/markdown bundle inside the run's scratch directory (passed via `LUNG_ORIENT_BUNDLE` / `LUNG_ORIENT_FILES`, replacing ad-hoc file grepping):

```
OrientationBundle (pure Lean record in spec/LungSpec/Orientation.lean)
  ├── identity       : { slug, profile_name, orientation_text }
  ├── project        : { project_id, slug, kind, repo_url }
  ├── item           : { item_id, slug, title, brief, done_when, files, priority }
  ├── initiative     : { initiative_id, title, summary, status, next_step, goal_title }
  ├── charter        : { version, budget_remaining_pico, autonomy_cuts }
  ├── decisions      : List { decision_number, title, areas, decision_summary, design_doc_refs }
  │                    -- queried by (project, portfolio, org, tenant) AND item's areas, status = 'accepted'
  ├── open_asks      : List { ask_id, question, status }   -- avoids re-asking open questions
  └── memory_recall  : List { bank, note_id, excerpt, pointer_handle }
                       -- recalled from `memory` schema (0073 / 0076) before launch; full notes via `recall`
```

### 8.2 Why This Eliminates File State for Agent Context

1. **No `docs/backlog/*.json`, `docs/charters/*.json`, or `docs/decisions/*.md` parsing in the agent:** The agent receives the exact accepted decisions binding its project and area, its initiative context, its charter limits, and its item brief directly in `OrientationBundle`—whether the project is a software repository or a non-software project with no git repo at all.
2. **Design documents stay reachable:** `decisions[].design_doc_refs` tells the agent which markdown files in its local git worktree (e.g. `docs/studies/state-db/schema.md`) explain the *rationale* behind a binding decision, so the agent reads them directly from disk without bloating the bundle.
3. **Cache-coherent and bounded (`0002`):** Excerpts in `memory_recall` and `decisions` are bounded at admission with pointer handles (`recall(handle)`), keeping the initial prompt prefix deterministic and cache-friendly.

---

## 9. Summary of Deletions (Nothing Added Without Deleting Something)

When the slices implementing Part 2 land (via branch-by-abstraction per `0081`), the following files and mechanisms are deleted at zero references:

1. `~/.lung/host.json` and `~/.lung/mesh.json` (replaced by the single DB pointer + `lung.hosts`, `lung.host_credential_bindings`, `lung.identities`).
2. `docs/charters/*.json` and `docs/backlog/*.json` (imported into `lung.charters`, `lung.goals`, `lung.initiatives`, `lung.items`, then deleted).
3. `scripts/scoreboard/*.txt` and `docs/scorecard.md` as hand-edited/file-stored floors (replaced by `lung.scoreboard_floors` + generated views; `scripts/scoreboard.sh` keeps measurement only).
4. Host-local `CURSORFILE` (`lung-queue blocks`), `~/.lung/fleet-published.json`, `~/.lung/pgmq/pool.off`, and `<spool_dir>/.ship/<run>.cursor` (replaced by `lung.steward_cursors`, `lung.publish_cursors`, `lung.holds`, and `lung.runs`).
5. Host-local `$LUNG_HOME/runs/<id>/` state files as cross-host truth (replaced by `lung.runs` + output URIs in ClickHouse/object store).
6. All `LUNG_*` behaviour-switching flags and host-profile rollout switches (`0081`).
