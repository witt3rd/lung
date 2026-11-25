# State in the Database, Part 3 of 3: The Migration, the Deletions, and a Real Thing Early

Status: design specification and execution plan (documents only, 2026-11-22). No `spec/`, `impl/`, `pool/`, `scripts/`, profile, or charter files are modified by this document.

This document completes the three-part design under decision `0080-state-lives-in-the-database.md` and decision `0081-no-feature-flags.md`, building on Part 1 (`docs/studies/state-db/schema.md`). It specifies:
1. The **source-by-source import** of every existing file-state into Postgres, its round-trip read-back verification, and **what is deleted in the very same slice** as each import.
2. The **Lean specifications** in dependency order (`spec/`), each with its proved theorems, non-vacuity witnesses, and the typed `StatePort` conformance suite.
3. The **small, ordered slices** that put a real thing running early (plan layer + decisions + rendered work register + shadow steward) without feature flags, reverting cleanly via `git revert`.
4. **Local vs. managed Postgres parity** (identical migrations, extensions, RLS, CI verification) plus cost and operational risk of the managed instance.
5. **Risks, rollback, fail-closed semantics, and owner decisions** required at each step.
6. **Reconciliation** with the queued studies (`shared-ui`, `self-healing`, `impact`, `memory`, `telemetry`).

---

## 0. Binding Rulings and Boundary Audit

Every item below applies the owner's hard rule (2026-11-22):
- **State about running the factory lives in Postgres** (`schema.md` §0). Nothing operational stays in a file.
- **Code-related state lives in the repository** (only for a project that has a git repository): build, verification, and landing configuration (`.land/`, vendored libraries, specs, proofs, gate scripts, repo-local conventions).
- **For a project without a repository** (e.g., an operations programme, research programme, farm, or company): factory state still lives in Postgres with the exact same schema (`projects.kind` records `'software_git' | 'external_store' | 'non_repo'`, and `projects.artifact_store_ref` holds a pointer to whatever external store holds its authored artifacts; all schemas and plan machines are independent of `project.kind`).
- **Decisions vs. design documents:** A decision is an append-only audit-trail record in Postgres (`decisions`, `decision_links`); a design document is authored prose in the repository (or external store by pointer) indexed by memory (`memory` schema). Existing decision markdown files are imported as `decisions` rows (the database owns `status`, `supersedes`, `decided_at`, `decided_by`, and `scope`); the markdown files stay in git only as the design documents that those records point to via `design_doc_refs`.
- **No feature flags (`0081`):** No boolean switch in any schema, environment variable, host profile, or code selects between old and new execution paths. Each slice lands an unwired proved spec first, then ONE wiring commit switches the implementation and deletes what it replaces.
- **Fail closed:** A host keeps only the Postgres connection pointer from its secret manager. When Postgres is unreachable or `schema_migrations` mismatches, the system waits and fails closed—never falling back to local files.

### Boundary Rulings on Line-Ball State

| Item | Ruling | Side | Why & Deletion/Handling |
|---|---|---|---|
| **Existing `docs/decisions/*.md` (84 files)** | Split record vs. prose | **Postgres** (audit record) + **Git** (design prose) | DB owns status, supersession, actor, date, and scope; markdown stays as authored rationale referenced by `design_doc_refs`. No status or supersession fact is duplicated in markdown after import. |
| **Scoreboard floors (`scripts/scoreboard/*.txt`, 9 files)** | **Flagged / Split by rule** | **Postgres** (`scoreboard_floors` + `scoreboard_resets`) for steward/history/targets; **Wait for owner on gate baseline** | Under the boundary rule, "generated baselines the gate compares against" are code-related state in git (`scripts/scoreboard/*.txt` is read by `scripts/tier1.sh` / `scripts/scoreboard.sh --check` offline during landing). However, the hard rule explicitly names "a scoreboard floor or a target" as factory state in Postgres. **Do not duplicate:** keep `scripts/scoreboard/*.txt` as the gate's code-baseline ONLY if the owner confirms it belongs on the git side of the boundary, OR import floors into Postgres `scoreboard_floors` and have `scripts/scoreboard.sh` read/write Postgres (failing closed if unreachable) and delete `scripts/scoreboard/*.txt`. *Owner decision O1 required before Slice 5.* |
| **Project's own feature flags** | **Deleted / Banned** (`0081`) | Neither (deleted) | No flag rows exist in Postgres or in files. Configuration values (provider routes, runaway ceilings, capacity) are data rows in Postgres. |
| **Hand-kept work register & `docs/scorecard.md`** | **Generated view** | **Postgres** (source) → **Rendered view** | Replaced by `v_work_register` and `StewardReport` queries; hand-edited register files and `docs/scorecard.md` snapshots are deleted. |
| **`.land/` (`land.conf`, `pins.lock`, areas, `protected-paths.txt`), `vendor/`, `spec/`, `impl/`, `scripts/tier1*`** | **Code-related state** | **Git repository** | Exists to build, verify, and land code; versioned with the code it judges and tamper-resistant from `main`. |

---

## 1. Source-by-Source Import and Paired Deletions

Every import tool is a deterministic, idempotent CLI verb (e.g., `lung-migrate import <source>`) backed by proved Lean decoders in `spec/`. Running an import twice produces the exact same rows (keyed by deterministic UUIDv5/UUIDv7 or natural keys `(project_id, slug)` / `(scope_type, scope_id, decision_number)`).

**Verification rule (read-back equivalence):** After importing a source into Postgres, a read-back exporter queries Postgres and renders the canonical representation (JSON/markdown/text), asserting field-for-field equivalence against the pre-import file before the file is deleted.

**Deletion rule:** Every import slice deletes its source file(s) and obsolete file-reading script/code in the **same commit** (or same initiative if a multi-host roll is required, which cannot close until the deletion lands).

| # | Source Today | Target Postgres Table(s) | Deterministic Idempotency Key & Transform | Read-Back Verification | What Is Deleted in the Same Slice |
|---|---|---|---|---|---|
| **I1** | **Owner's hand-kept work register** (active threads, open questions, operating rules) | `lung.goals`, `lung.initiatives`, `lung.asks`, `lung.plan_events` | Keyed by `(project_id, slug)` for goals/initiatives and deterministic `ask_id` from `(project_id, thread_key, question_hash)`. Parses threads into `initiatives` (`status`, `next_step`, `waiting_on_kind`, `waiting_ask_id`, `progress_evidence`). | Render `v_work_register` view and verify every active thread, blocker, and open question matches the register 1:1. | Hand-kept register file/notes retired; `v_work_register` becomes the sole source. |
| **I2** | **Existing decision documents** (`docs/decisions/00*.md`, 84 files) | `lung.decisions`, `lung.decision_links`, `lung.decision_events` | Keyed by `(scope_type, scope_id, decision_number)`. Extracts `decision_number`, `title`, `status`, `decided_at`, `decided_by`, `areas`, `sections`, `supersedes`/`amends` links, and sets `design_doc_refs = ['docs/decisions/00xx-....md']`. Advances `decision_number_seq` past max imported number. | Query `decisions` + `decision_links` ordered by `decision_number` and verify count, statuses, supersession edges, and pointers match all 84 files. | Markdown files **stay** as design docs referenced by `design_doc_refs`, **minus** any duplicate status/index ledger if one exists; new decisions are created in Postgres only (rendered to markdown views on demand). |
| **I3** | **Project charters** (`docs/charters/*.json`, 17 files) + **hierarchy** (from `0060` prose / owner seed) | `lung.tenants`, `lung.organisations`, `lung.portfolios`, `lung.projects`, `lung.charters`, `lung.charter_versions`, `lung.goals` | Keyed by `(tenant_id, slug)`, `(scope_type, scope_id)`. Maps `repoUrl`, `budget` (`amountPico`, `windowSeconds`), `goals[]` → `lung.goals`, `autonomy` → initial `impact_preference_event` / charter `policy_ceilings`, and sets `projects.kind = 'software_git'`. | Export each project's charter JSON from `projects` + `charters` + `goals` and diff structurally against `docs/charters/*.json`. | Delete `docs/charters/*.json` (all 17 files) and file-based `Charter` loader (`CharterCheck` switches to `StatePort` fixture/DB). |
| **I4** | **Backlog files** (`docs/backlog/*.json`, e.g., `10-mesh-telemetry.json`) | `lung.items`, `lung.item_deps`, `lung.plan_events` | Keyed by `(project_id, slug)` from each entry's `id`. Maps `title`, `files`, `priority`, `class`, `done_when`, `brief`, and `deps[]` → `lung.item_deps`. Cross-references `lung.outcome` to mark already-landed items as `'landed'`. | Export `(items, item_deps)` per project as canonical JSON and verify exact match on id, files, deps, priority, and brief against `docs/backlog/*.json`. | Delete `docs/backlog/` directory (`10-mesh-telemetry.json`) and file-based backlog reader; `Backlog` reads exclusively from `StatePort`. |
| **I5** | **Host profiles** (`~/.lung/host.json` on each host) + `docs/pool-hosts.md` host table | `lung.host_profiles`, `lung.project_providers` (where host holds credential bindings) | Keyed by `(tenant_id, host_name)`. Imports `repos`, `labels`, `capacity_facts` (`claim_reserve_gb`, `lanes`, pressure ceilings), and `credential_refs` (**names/paths/launchers only, never secret values**). | Query `host_profiles` for each host and verify canonical JSON equals the host's `host.json` non-secret configuration. | Delete `~/.lung/host.json` on each rolled host (hosts keep only the Postgres pointer from secret manager); remove duplicated host tables from `docs/pool-hosts.md`. |
| **I6** | **Identity / mesh registry** (`~/.lung/mesh.json`, identity banks & channel bindings) | `lung.identities`, `lung.project_assignments`, `lung.principals` | Keyed by `(tenant_id, identity_name)`. Imports profile, `orientation_ref`, `memory_banks` (`class`, `domain`, `identity`), and `channel_bindings`; creates `project_assignments` linking each project steward identity to its `project_id`. | Query `identities` + `project_assignments` and verify exact parity with `mesh.json` and `Identity.attach` rules. | Delete `~/.lung/mesh.json` on all hosts; delete file-reading `mesh.json` loader and `identities` feature switch. |
| **I7** | **Provider profiles & allowances** (from `docs/charters/*.json` / `0072` / `0071` + local call logs) | `lung.project_providers`, `lung.project_model_routes`, `lung.project_provider_history`, `lung.allowance_ledger` | Keyed by `(project_id, provider_ref)` and `(project_id, model_class, hop_order)`. Imports ordered `providers`, `CredentialSource` refs, `Allowance` definitions, and initial `allowance_ledger` snapshot (`version = 1`). | Run `ProviderProfile.decode` on exported DB rows and verify `Fleet.wellFormed` (unique credential refs, unique allowance IDs, non-empty routes). | Delete host-wide `classes` / `default_launcher` fallbacks and local `$LUNG_HOME/calls.log` file-based call breaker. |
| **I8** | **Pool's own records & cursors** (`lung.sent`, `lung.hold`, `lung.outcome`, `CURSORFILE`, `queue.off`) | `lung.sent`, `lung.hold`, `lung.outcome` (backfilled `tenant_id`, `project_id`, `initiative_id`), `lung.steward_cursors`, `lung.holds` | Additive migration adds `tenant_id` / `project_id` to `lung.*` tables and backfills from `body->>'project'` / `projects.slug`. Imports host-local `CURSORFILE` (`AT_US MSGID`) into `steward_cursors` and any `queue.off` / `pool.off` marker into `holds`. | Verify zero `NULL` `project_id` on active items; verify `steward_cursors` matches `CURSORFILE` `(at_us, msg_id)`. | Delete `CURSORFILE` (`lung-queue blocks` local cursor), `queue.off`/`pool.off` file checks, and `Lung.Inbox` directory-spool files (`spec/LungSpec/Wake.lean`, `InboxFiles.lean`). |
| **I9** | **Scoreboard floors & targets** (`scripts/scoreboard/*.txt`, `docs/scorecard.md`) *(subject to Owner Decision O1)* | `lung.scoreboard_floors`, `lung.scoreboard_resets`, `lung.goals.target` | Keyed by `(project_id, binary_or_metric)`. Imports `unspecified`, `deciding`, and `exe_bytes` floors from the 9 `.txt` files plus owner-confirmed targets into `goals.target`. | Run `scoreboard.sh --check` against DB rows and verify identical pass/fail verdict against the 9 `.txt` files. | If O1 puts floors in DB: delete `scripts/scoreboard/*.txt` and `docs/scorecard.md` snapshot table (keeping `scoreboard.sh` reading DB). Always delete `docs/scorecard.md` duplicated snapshot prose. |

---

## 2. Lean Specifications in Dependency Order (`spec/`)

Following the **Core first, then the family, then the product** rule (`0062`) and **Lean-first** (`0080`), specifications land in strict dependency order. Each module is proved with zero `sorry`/`axiom`/`unsafe`, includes concrete non-vacuity witnesses (`decide` / `simp`), and is **unwired** until its wiring slice lands.

| Order | Module (`spec/LungSpec/...` or `vbm-*`) | Status Today | What It Specifies & Proves | Key Theorems & Non-Vacuity Witnesses |
|---|---|---|---|---|
| **1** | **`LungSpec.Migrations`** *(new)* | Missing | Ordered `List Migration` (`version`, `name`, `additive`, `reversible`, `sql`, `checksum`), prefix verification, and additive-vs-destructive classification (`additive = false` → `floor-unrecoverable`). | `versions_strictly_increasing`, `prefix_match_fail_closed`, `non_additive_is_floored` + concrete witness over migrations `1..8`. |
| **2** | **`LungSpec.PlanState`** *(exists, unwired)* | Landed (`spec/LungSpec/PlanState.lean`) | `Goal`, `Initiative`, `Item`, `ItemDep`, `Ask`, `StewardCursor`; total `step` function; DAG cycle check (`canReach`); `silence_never_approves`. | Already proved: `acyclic_preserved`, `initiative_close_requires_closed_items_and_ask`, `ask_answered_no_silent_change`, `silence_never_approves`. Extend with `CrossProjectDep` blocking theorem (`cross_project_dep_blocks_initiative`) and `waiting_decision_never_auto_resumes`. |
| **3** | **`LungSpec.Decisions`** *(new)* | Missing | `Decision` record (`scope_type`, `scope_id`, `decision_number`, `status`, `areas`, `sections`, `design_doc_refs`), `DecisionLink` (`supersedes`, `amends`, `builds_on`), and scope-inheritance query semantics (`tenant → org → portfolio → project`). | `superseded_excluded_from_active`, `scope_inheritance_monotonic`, `no_self_supersession`, `decision_number_unique` + witnesses. |
| **4** | **`LungSpec.Asks`** *(replace legacy)* | Legacy `Asks.lean` deleted in `flags-audit` D3 | Unifies `StewardPlan.Ask`, `proposeGoalChange`, `Hold` escalations, and `vbm-card` `DecisionCard` (`PlanState.Ask` + 7-part card + `AuthorityDelegation`). | `floor_never_delegate`, `silence_never_approves`, `answer_emits_single_wake`, `change_answer_preserves_prior_immutable` + witnesses. |
| **5** | **`LungSpec.ProfileResolve`** *(new, over `ProviderProfile` & `Host`)* | `ProviderProfile.lean` exists, unwired | Resolves fleet `WANT` (`charter.provider_profile` + `ProjectLimits`) against host `FACT` (`host_profiles.credential_refs`) into `Resolution` (`ok` \| `decline noHostBinding` \| `decline bindingNotYours` \| `decline kindMismatch` \| `refuse profileUndecodable`). | `host_only_declines` (host can never override model/allowance/route), `no_secret_value_in_resolution`, `fallback_hop_order_preserved` + witnesses. |
| **6** | **`LungSpec.StewardWake`** *(new)* | In backlog (`mt-steward-wake`) | Pure `outcomeWake` and slotted `timerWake` (`slot = now / period`, `period > 0` enforced) producing `Addressing` inbox items with `reply_to = none`. | `slot_idempotent`, `distinct_slots_distinct_ids`, `outcome_wake_unique_per_delivery`, `wake_has_no_reply_to` + witnesses. |
| **7** | **`LungSpec.StewardPlan`** & **`StewardReport`** | `StewardPlan.lean` exists; `StewardReport` in backlog | Compose `PlanState` (`active` initiatives, `ready` items, `open` asks, `cross_project_deps`) with `Backlog.select` and `Pace.decide`/`circuit`; `StewardReport.due` emits scoreboard-first report only on change. | `plan_selects_active_initiative_items_only`, `halted_sends_nothing`, `report_due_iff_changed`, `scoreboard_first` + witnesses. |
| **8** | **`LungSpec.StatePort`** *(new)* | Missing | Abstract typed port interface (`loadStewardInputs`, `commitStewardPlan`, `answerAsk`, `appendAllowance`, `appendDecision`, `loadDecisionsFor`, `loadWorkRegister`, `verifyMigrations`) + error taxonomy (`unreachable`, `schemaMismatch`, `staleVersion`, `rlsDenied`, `refusal`). | `fail_closed_on_unreachable`, `cas_stale_changes_nothing`, `rls_scope_enforced`, `idempotent_commit` + in-memory reference model. |

### The `StatePortCheck` Conformance Suite

Every `StatePort` adapter—(1) the pure in-memory Lean reference model, (2) local Postgres, and (3) managed Postgres—must pass the identical conformance suite:
1. **Migration & fail-closed gate:** Connecting to an unmigrated DB or one with a altered checksum returns `.error .schemaMismatch`; an unreachable DB returns `.error .unreachable` (never reads a fallback file).
2. **Transactional atomicity:** Injecting a fault after `ask_answers` insert rolls back both the `asks` status update and the `pgmq.send` wake item.
3. **CAS & concurrency safety:** Two concurrent `appendAllowance` calls at `expected_version = V` yield one `.ok (V + 1)` and one `.stale`; two concurrent `commitStewardPlan` calls with the same cursor yield one commit and one stale refusal.
4. **Idempotency:** Replaying `commitStewardPlan`, `answerAsk`, or `importDecision` with the same idempotency key creates at most one `pgmq` message and one event row.
5. **Portable RLS isolation:** A session configured with `app.tenant_id = T1` and `app.project_ids = P1` cannot `SELECT`, `INSERT`, `UPDATE`, or `DELETE` rows of `T2` or `P2`, while `lung.upstream_status` exposes only `(satisfied, satisfied_at)` for declared `cross_project_deps`.
6. **Append-only enforcement:** `UPDATE` or `DELETE` on `ask_answers`, `plan_events`, `decision_events`, `charter_versions`, `allowance_ledger`, or `project_provider_history` fails with SQLSTATE `42501`.

---

## 3. Small, Ordered Slices: A Real Thing Running Early

**No feature flags (`0081`):** Every slice lands wired to live code (or as an unwired proved spec immediately followed by its wiring slice) and deletes what it replaces in the same slice. Rollback of any slice is `git revert <sha>` (plus additive-migration down-compatibility: additive tables/columns stay harmlessly ignored if code reverts).

### Phase A — The First Real Loop (Plan Layer + Decisions + Rendered Register + Shadow Steward)

Goal: get a real end-to-end loop running against Postgres early, replacing the hand-kept work register and reading live decisions.

- **Slice 1: Core Hierarchy, Plan, and Decisions Schema + `LungSpec.Migrations` + `LungSpec.Decisions`**
  - *Adds:* `LungSpec.Migrations`, `LungSpec.Decisions`, `pool/sql/001_hierarchy_decisions.sql` (extends `pool/sql/plan.sql` with `tenants`, `organisations`, `portfolios`, `projects`, `decisions`, `decision_links`, `decision_events`, `cross_project_deps`, `plan_events`, and RLS policies), and `StatePort` read/write primitives for plans and decisions.
  - *Deletes:* Any prototype/draft SQL outside `pool/sql/` migrations.
  - *Verify & Revert:* `StatePortCheck` passes against local Postgres; `git revert` cleanly un-wires `StatePort` (additive tables remain inert).

- **Slice 2: Import Work Register (I1) + Existing Decisions (I2) + Charters/Backlog (I3, I4)**
  - *Adds:* `lung-migrate import` CLI verbs for register → `goals`/`initiatives`/`asks`, `docs/decisions/*.md` → `decisions` (keeping markdown as `design_doc_refs`), `docs/charters/*.json` → `projects`/`charters`/`goals`, and `docs/backlog/*.json` → `items`/`item_deps`.
  - *Deletes (in the same commit):* `docs/charters/*.json` (17 files), `docs/backlog/10-mesh-telemetry.json`, hand-kept work register file, and file-based charter/backlog loaders.
  - *Verify & Revert:* Read-back verifier confirms 100% structural parity before deletion; `git revert` restores files if needed while DB rows remain intact.

- **Slice 3: Rendered Work Register (`v_work_register`) + Steward Shadow Loop (`lung-queue plan` / `StewardReport`)**
  - *Adds:* `lung-queue register` (renders the owner's work register directly from Postgres `v_work_register`) and wires `StewardPlan` + `StewardWake` + `StewardReport` so a project steward runs in **shadow** on an inbox timer/outcome wake, reads Postgres plans + decisions + `lung.snapshot`, and writes its proposed tranche and Duty-10 report as an inbox item to the owner's identity (never submitting work items yet).
  - *Deletes:* Legacy `LungSpec.Asks` / `Chief*` / `Wake.lean` (per `flags-audit` Slice D3) and `docs/scorecard.md` duplicated snapshot prose.
  - *Verify & Revert:* Shadow steward produces valid `StewardPlan` and `StewardReport` inbox items against live DB state; `git revert` stops the shadow loop immediately.

### Phase B — Configuration, Identity, and Provider Move

Goal: move host profiles, identity mesh, provider profiles, and allowance ledgers into Postgres and delete host-local config files.

- **Slice 4: Identities & Host Profiles in Postgres (I5, I6)**
  - *Adds:* `host_profiles`, `identities`, `project_assignments`, `principals`, `authority_delegations` migration + import from `~/.lung/host.json` and `~/.lung/mesh.json` + `StatePort` readers in `lung-work` and `lung-serve`.
  - *Deletes (in the same commit):* `~/.lung/mesh.json` and `~/.lung/host.json` readers (hosts keep only the DB pointer), `identities` feature flag, and duplicated host tables in `docs/pool-hosts.md`.
  - *Verify & Revert:* `lung-work` resolves identity banks and host capacity from Postgres; fails closed when DB is unreachable.

- **Slice 5: Provider Profiles, Allowance Ledger, and Scoreboard Floors (I7, I8, I9)**
  - *Adds:* `LungSpec.ProfileResolve` wired into `lung-dispatch`/`lung-work` using `lung.project_providers` + `lung.project_model_routes` + `lung.allowance_ledger` (`appendAllowance` CAS); backfills `tenant_id`/`project_id` on `lung.sent`/`hold`/`outcome`; imports `CURSORFILE` → `steward_cursors`, `queue.off` → `holds`, and (pending O1) `scoreboard_floors`.
  - *Deletes (in the same commit):* `$LUNG_HOME/calls.log` local breaker, host-wide `default_launcher` / `classes` fallback, `CURSORFILE` in `lung-queue blocks`, `queue.off`/`pool.off` file checks, and `scripts/scoreboard/*.txt` (if O1 puts floors in Postgres).
  - *Verify & Revert:* `StatePortCheck` CAS race test + live worker run using DB-resolved provider route and allowance ledger.

### Phase C — Autonomous Steward, Unified Asks, and Final Gate

- **Slice 6: Unified Asks (`asks` + `ask_answers` + Inbox Wake) and Assisted/Autonomous Steward**
  - *Adds:* Gateway/CLI `answerAsk` transactional handler (writes `ask_answers`, updates `asks`, sends `pgmq` wake to waiting `initiative`), reminder visibility-delay messages (never auto-approving), and enables the project steward to submit `ready` items under `Pace.decide` and `Charter` budgets.
  - *Deletes:* Any remaining ad-hoc clarification/hold side-paths.

- **Slice 7: Exit Gate — Forbidden State-in-a-File Check (`0080` Exit Criterion)**
  - *Adds:* Tier 1 check in `scripts/tier1.sh` (or `lung-check`) that refuses any new JSON/YAML/TOML/markdown state file outside the `.land/` / `docs/` design-prose boundary and verifies zero remaining `LUNG_*` feature flags (`0081`).
  - *Deletes:* `docs/studies/state-db/` temporary migration scaffolding once closed.

---

## 4. Parity: Local Postgres vs. Managed Postgres

Both local LAN Postgres and managed cloud Postgres run **the exact same SQL migrations, RLS policies, extensions, and Lean `StatePort` code**. Only the connection string (`DATABASE_URL` from the host's secret manager) differs.

### How Parity Is Enforced

1. **Extension set:** Restrict strictly to extensions available on both local Postgres and managed Postgres: `pgmq` (work queue), `pgcrypto` / `gen_random_uuid()` (or app-generated UUIDv7), and `vector` (`pgvector`, isolated in the `memory` schema). **No** custom C extensions, **no** `COPY FROM PROGRAM`, **no** `pg_read_file`, **no** superuser-only hooks.
2. **Non-superuser roles & RLS:** All migrations run as a plain schema-owner role; runtime connections use least-privilege roles (`lung_host`, `lung_steward`, `lung_gateway`, `lung_view`). `app.current_tenant_id()` reads `coalesce(nullif(current_setting('app.tenant_id', true), ''), auth.jwt()->>'tenant_id')::uuid` so both local `set_config` sessions and managed JWT sessions use **one** RLS policy.
3. **CI parity gate:** Every migration PR/landing runs `StatePortCheck` (all 6 conformance categories) against an ephemeral local Postgres container (`pool/PGIMAGE`); release candidates (`land-release --rc`) additionally run `StatePortCheck` against a staging managed Postgres branch/instance.
4. **Connection pooling:** Both local (direct or PgBouncer) and managed (transaction pooler) use transaction-scoped `set_config(..., true)` inside explicit `BEGIN ... COMMIT` blocks, never session-level GUCs, except for the dedicated `LISTEN lung_ready` wake-hint connection which connects directly (bypassing transaction poolers) and falls back to polling on disconnect.

### Cost and Risk of Managed Postgres

- **Cost:** Operational factory state is small (kilobytes to tens of megabytes: charters, plans, asks, decisions, active queue, recent outcomes), while high-volume telemetry/journals go to ClickHouse/object storage (`schema.md` §6). A small managed Postgres tier suffices; the main cost driver is **compute/IOPS from polling** if `lung-dispatch` polls every few seconds across many hosts—mitigated by `LISTEN/NOTIFY` wake hints reducing idle poll frequency, and by keeping `pg_stat_statements` / `EXPLAIN` clean on hot indexes (`items`, `asks`, `lung.outcome`).
- **Risks:**
  - *Connection exhaustion* under many ephemeral cloud workers: mitigated by transaction pooling for `StatePort` reads/writes and capping per-worker connections to 1.
  - *Extension version skew* (`pgmq` version lag on managed Postgres vs. local container): pinned in `pool/PGIMAGE` to match the managed provider's supported `pgmq` version, and verified by `LungSpec.Migrations` preflight.
  - *Network latency* on remote managed Postgres vs. LAN: batching `loadStewardInputs` and `commitStewardPlan` into single round-trip transactions keeps wake latency bounded.

---

## 5. Risks, Rollback, Fail-Closed Behaviour, and Owner Decisions

### 5.1 Database as a Single Point of Failure
- **What waits and fails closed:** Any operation that reads or mutates factory state (`lung-dispatch` claim, `lung-work` start/finish, steward wake, gateway commands/views, `answerAsk`, `appendAllowance`) **waits and fails closed** when Postgres is unreachable or `schema_migrations` mismatches. No local spool, cache, or file fallback exists (`0080`).
- **What continues safely:** An already-claimed worker inside its lease continues running its current model/tool round until it needs to renew its lease or record `finish` (if Postgres remains unreachable past `vt`, the lease expires cleanly and `lung.reap` recovers it once Postgres returns). Git clones and local worktrees remain intact for inspection.
- **High availability:** Managed Postgres provides automated failover/backups; local LAN Postgres uses streaming backup/WAL archiving.

### 5.2 Migrations That Cannot Be Undone
- **Additive-first rule (`0080` / `0081`):** Slices 1–6 use **strictly additive** migrations (`additive = true` in `LungSpec.Migrations`). New tables and nullable columns are added alongside existing ones; code switches atomically via `git`-versioned `StatePort` wiring. Rolling back code via `git revert` leaves additive tables harmlessly unused.
- **Non-additive / destructive migrations (`additive = false`):** Dropping legacy columns or tables is classified automatically by `LungSpec.Migrations` as `floor-unrecoverable` in `vbm-impact`, requiring an explicit owner `Ask` authorization and a verified pre-drop `pg_dump` snapshot.

### 5.3 Import Going Wrong
- Every import (`I1`–`I9`) runs inside a single transaction with deterministic keys, followed by an automated **read-back equivalence check** before the source file is deleted in git.
- If an import fails mid-way, the transaction rolls back cleanly with zero partial rows. If a semantic mismatch is discovered *after* landing, `git revert` restores the source files (git history is never rewritten) while the bad imported rows are corrected by a new additive fix-forward migration or re-import.

### 5.4 Agent Changing Its Own Configuration (Impact System Boundary)
- An agent changing a **rule's meaning** (charters, goals, autonomy caps, reserved action classes, gate/protected-path definitions, or `schema_migrations` non-additive drops) hits **`floor-rule-meaning`** or **`floor-protected-path`** in `docs/studies/impact/model.md`.
- **Database + Impact enforcement:**
  - `charters` updates require a valid `ask_id` in `charter_versions` (`asks.status IN ('answered', 'changed')`, `floored = true`, `responder_kind = 'human'`, enforced by `allow_floored = false` DB constraint on `authority_delegations`).
  - Agents run under a scoped Postgres role (`lung_host` / `lung_steward`) that has `INSERT` on `asks` and `items`, **not** `UPDATE` on `charters`, `authority_delegations`, or `scoreboard_floors` (except downward ratchets on `scoreboard_floors`).
  - Thus, an agent cannot widen its own autonomy, raise its own budget, or relax the rules that judge it.

### 5.5 Owner Decisions Needed at Each Step

| ID | Needed Before | Question for the Owner |
|---|---|---|
| **O1** | Slice 5 (Scoreboard) | **Scoreboard floors (`scripts/scoreboard/*.txt`):** Under the boundary rule, do the 9 `.txt` floor files stay in git as gate baselines (removing only `docs/scorecard.md` and adding `scoreboard_floors` in Postgres as a mirror/history), OR do we move the authoritative floors into Postgres (`scoreboard_floors`), delete `scripts/scoreboard/*.txt`, and have `scripts/scoreboard.sh --check` fail closed if Postgres is unreachable? *(Recommendation: move authoritative floors to Postgres `scoreboard_floors` and delete `.txt` files so no floor lives in a file, keeping `scripts/scoreboard.sh` as the gate script.)* |
| **O2** | Slice 2 (Import I1/I3) | **Initial hierarchy & targets:** Confirm the initial `tenant -> organisation -> portfolio -> project` tree (currently prose in `0060`), the accountable `principal_id` for each project, and initial numeric `goals.target` values (currently blank in `docs/scorecard.md`). |
| **O3** | Slice 4 / Parity | **Managed Postgres provider & tier:** Confirm the target managed Postgres project/region and backup/PITR retention policy for production factory state. |
| **O4** | Slice 6 (Autonomous Steward) | **Soak criteria:** Confirm when the shadow steward (Slice 3) graduates to assisted submission and then autonomous submission (decision `0053`: zero idle-capacity-with-ready-backlog hours, block rate, zero scoreboard regressions). |

---

## 6. Reconciliation with Other Queued Studies

| Queued Study | How It Connects to Postgres State (`0080`) | Required Alignment / Deletions |
|---|---|---|
| **Shared UI (`docs/studies/shared-ui/gateway.md`)** | All 9 views (`fleet.v1`, `decisions.v1`, `backlog.v1`, `reports.v1`, `queue.v1`, etc.) read from `StatePort` (Postgres) + `TelemetryStore` (ClickHouse) + `EvidenceStore` (object storage). All 9 commands (`cancel`, `retry`, `hold`, `submit`, `answer_decision`, `approve_confirmation`, `send_chat`, `steer`) write to `StatePort` + `pgmq` in one transaction. | `decisions.v1` and `answer_decision` target the unified `lung.asks` / `lung.ask_answers` tables (and `lung.decisions` for audit trail), not separate UI-only tables; `backlog.v1` reads `initiatives` + `items` + `item_deps`. |
| **Self-Healing (`docs/studies/self-healing/design.md`)** | Triggers are `pgmq` inbox messages (`triage:<item>:<msg_id>`, `anomaly:<project>:<kind>:<bucket>`), never cron/timers. `Incident` and `IncidentOccurrence` are Postgres tables (`incidents`, `incident_occurrences`); `decisionId` links directly to `lung.asks(ask_id)`; `fixItemIds` links to `lung.items(item_id)`. | Supersedes `lung-queue blocks --requeue` and its host-local `CURSORFILE` in Slice 5. |
| **Impact System (`docs/studies/impact/model.md`)** | `impact_assessment`, `impact_outcome` (`CHECK (recorder_id <> acting_agent)`), and `impact_preference_event` live in Postgres (`schema.md` §5.1). `vbm-card` `DecisionCard` and `impact_decision`/`impact_answer` are unified into `lung.asks` and `lung.ask_answers`. Static `"autonomy"` in `docs/charters/*.json` is replaced by `effectiveCut` + `authority_delegations`. | Deletes `LungSpec.Asks` (legacy file/issue-tracker ledger) in Slice 3; `allow_floored = false` is enforced both in Lean and in Postgres `CHECK` constraints. |
| **Memory (`0073` / `docs/decisions/0028`)** | Fuzzy experiential memory lives in its own **`memory` schema (`pgvector`) on the same Postgres server**, completely separate from exact operational state (`lung` schema). Design documents in git (including `docs/decisions/*.md` prose) and `decisions` records in Postgres are indexed into `memory` for semantic recall, while exact queries hit `lung.decisions` / `lung.initiatives`. | Deletes `~/.lung/mesh.json` (`identities` registry) and host-profile `memory` toggles (`LUNG_MEMORY`); `identities.memory_banks` in Postgres drives `MemoryBanks` attachment. |
| **Telemetry (`0054` / `0070`)** | **ClickHouse is output only:** `TelemetryEvent` (`tick`, `run`, `modelCall`, `log`), provider broadcast traces, and historical scoreboard series go to ClickHouse keyed by `(tenant_id, ts)` with `project_id`, `run_id`, `item_id`, `msg_id`, `initiative_id`, `commit_sha`. The control plane never reads ClickHouse to decide or dispatch; `costs.v1` / `health.v1` in the UI reconcile ClickHouse rollups against Postgres `charters` and `lung.outcome`. | Deletes host-local run records/journals as authoritative state; local `$LUNG_HOME/calls.log` replaced by Postgres `allowance_ledger` + ClickHouse `modelCall` output. |
