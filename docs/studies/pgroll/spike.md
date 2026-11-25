# Study: Adopting `pgroll` for the Shared Postgres Schema Migrations (Spike)

Status: study + spike (2026-11-24). No `spec/`, `impl/`, `pool/`, or `scripts/` files are modified.

## Context & Question

Under decision `0080-state-lives-in-the-database.md`, all operational state lives in a single shared Postgres database (local LAN Postgres now; managed Postgres such as Supabase later; same schema, migrations, and code). Because hosts roll at different times, binaries built from different commits use the shared database concurrently.

Currently, `pool/sql/plan.sql` uses hand-rolled idempotent DDL (`CREATE TABLE IF NOT EXISTS`, `do $$ ... end $$;`) and a custom `lung.plan_migrations` ledger table, while `docs/studies/state-db/schema.md` §5.3 sketched a custom `LungSpec.Migrations` runner and `schema_migrations` table. Per the rule **"Core first, then the family, then the product"** (`AGENTS.md` / decision `0062`), we evaluate **`pgroll`** (Xata's open-source zero-downtime, reversible, versioned-view Postgres schema migration tool) to replace the hand-rolled migration machinery.

---

## Environment & Honest Verification Scope

**What was available and executed on this host:**
- Local Docker daemon with cached `spire-postgres:pg16-pgmq1.13.0` (PostgreSQL 16 + `pgmq` 1.13.0) and `psql`.
- Throwaway container spike (`lung-pgroll-spike-*`, destroyed in trap on exit) testing:
  1. Non-superuser database owner role (`rolsuper = f`) applying `pool/sql/plan.sql` alongside `pgmq` and `pool/sql/lung.sql`.
  2. Non-superuser `CREATE EVENT TRIGGER` permission check.
  3. Simulated versioned-view `search_path` mechanism (expand/dual-write trigger/two versioned view schemas `lung_0001` & `lung_0002` over `lung.goals`) + concurrent `lung.open_queue`/`lung.send`/`lung.snapshot` and `pgmq.meta` isolation.

**What was NOT available on this host (not executed directly):**
- The `pgroll` binary and `~/src/ext/pgroll/docs` were absent on this host, and outbound HTTPS was blocked in the sandbox (`curl: (7) Failed to connect`).
- Therefore, **`pgroll init`, `pgroll start`, `pgroll complete`, and `pgroll rollback` CLI invocations were not executed** against Postgres. Claims about `pgroll`'s exact CLI flags, `--pgroll-schema` / `--schema` / `pgroll.migrations` internals, and whether `pgroll init` attempts `CREATE EVENT TRIGGER` or only table/function creation are based on `pgroll`'s documented architecture and **must be verified with the real `pgroll` binary before wiring** (see §7).

---

## 1. Non-Superuser Owner Role & `pgroll init` Privileges

### Measured in throwaway Postgres
- Creating a non-superuser login role (`lg_own`, `rolsuper = f`) owning database `lungspike` succeeded.
- Applying `pool/sql/plan.sql` as `lg_own` succeeded cleanly once `lg_own` owned schema `lung` (`ALTER SCHEMA lung OWNER TO lg_own`, or if `lg_own` creates schema `lung` itself).
- Attempting `CREATE EVENT TRIGGER` as `lg_own` **failed** as expected:
  ```
  ERROR:  permission denied to create event trigger "test_evt"
  HINT:  Must be superuser to create an event trigger.
  ```
- Note on `pool/sql/lung.sql`: when `pgmq` is installed as an extension by a superuser, `lg_own` lacks `USAGE` on schema `pgmq` unless granted (or `lung.sql` is applied by the admin/extension installer, or `pgmq.sql` plain SQL is installed by `lg_own` as in `pool/conformance.sh --plain`).

### What `pgroll init` and raw-SQL migrations need
- `pgroll init` creates a metadata schema (default `pgroll`) and its `migrations` history table (plus helper functions). On managed Postgres (e.g. Supabase) where the application/migration role is **not** a superuser (`postgres` on Supabase is `rds_superuser`-like / `createrole` / `createdb`, not true `rolsuper = t`), `pgroll` must not require `CREATE EVENT TRIGGER` or superuser-only catalog writes for `init`.
- **Risk / check required:** In `pgroll` versions that install an event trigger (to track out-of-band DDL) or require `pg_catalog` hooks, `pgroll init` will fail for a non-superuser unless `--skip-init-triggers` / equivalent or a superuser-less mode is used, or `pgroll init` is run once by the DB admin role. **Verify `pgroll init` against a non-superuser owner role in `pool/plan-conformance.sh` before adopting.**
- Applying `pool/sql/plan.sql` as a `pgroll` raw-SQL migration (`sql` operation): `pgroll`'s raw `sql` operation executes arbitrary SQL inside the target schema (`--schema lung`), which only requires ownership/CREATE privileges on schema `lung` (already proven for `lg_own`). Note that `pgroll`'s automatic versioned-view generation only inspects tables created/altered via structured `pgroll` operations (or after `pgroll` knows the schema state), so an initial raw-SQL baseline migration should be followed by structured operations—or `plan.sql` decomposed into structured `create_table` operations—so `pgroll` builds versioned views for all plan tables.

---

## 2. Non-Additive Change Example & Client Version Selection (`search_path`)

### How `pgroll` solves concurrent old/new binaries
Hosts roll at different times, so an old binary (expecting `lung.goals.slug`) and a new binary (expecting `lung.goals.key`) run against the same database simultaneously.

`pgroll` uses **expand-and-contract with versioned view schemas**:
1. **`pgroll start`** (expand phase):
   - Keeps the base table `lung.goals` in schema `lung`.
   - Adds the new column (`key text`), drops/relaxes `NOT NULL` on the old column (`slug`) if needed, backfills `key = slug`, and installs dual-write triggers (`up`/`down` SQL expressions) so writes through either column populate both.
   - Creates a **versioned schema** (e.g. `lung_0002_rename_slug`) containing updatable `VIEW`s (`CREATE VIEW lung_0002_rename_slug.goals AS SELECT goal_id, ..., key, ... FROM lung.goals;`), while the prior version schema (`lung_0001_init`) continues to expose `slug`.
2. **Rolling deploy:**
   - Old binaries connect with `search_path = lung_0001_init, public` and use **unqualified** table names (`SELECT ... FROM goals`, `INSERT INTO goals ...`). They see `slug` and continue working.
   - New binaries connect with `search_path = lung_0002_rename_slug, public`. They see `key` and continue working.
3. **`pgroll complete`** (contract phase, once all hosts have rolled):
   - Drops the old view schema (`lung_0001_init`), drops the dual-write triggers, and drops the old column `slug` from `lung.goals`.

### Measured in throwaway Postgres
In our container spike (`lung_0001` exposing `slug`, `lung_0002` exposing `key`, dual-write `BEFORE INSERT OR UPDATE` trigger on `lung.goals`):
- A `v2` client (`SET search_path = lung_0002`) inserting `key = 'g2'` succeeded and populated `lung.goals.slug = 'g2'`; the `v1` client (`SET search_path = lung_0001`) immediately read `'g2'` as `slug`.
- A `v1` client (`SET search_path = lung_0001`) inserting `slug = 'g3'` succeeded and populated `lung.goals.key = 'g3'`; the `v2` client (`SET search_path = lung_0002`) immediately read `'g3'` as `key`.
- **Critical observation:** A **schema-qualified** query (`SELECT ... FROM lung.goals`) **bypasses** `search_path` and hits the base table directly!

### Impact on the Typed Lean State Port (`StatePort`) and `pool/` SQL
1. **Typed Lean `StatePort` (small, specified change):**
   - `StatePort` has not been wired in `impl/` yet (`grep StatePort impl/` is empty).
   - When `StatePort` is implemented, it must:
     1. Accept a configured schema-version string (from the binary's compiled-in migration version constant, e.g., `StatePort.schemaVersion : String`, **not** a feature flag—it is the binary's own schema contract).
     2. Set `SET search_path = <versioned_schema>, public` on every connection/transaction (or in connection startup options / `options=-c search_path=...`, **safe with transaction poolers like Supavisor/PgBouncer** if set via `SELECT set_config('search_path', $1, true)` inside the same transaction as `app.tenant_id` in `schema.md` §5.2!).
     3. Use **unqualified** table names (`goals`, `initiatives`, `items`, `item_deps`, `asks`, `ask_answers`, `steward_cursors`) for all `StatePort` queries so Postgres resolves them through the session/transaction `search_path` to the versioned view schema.
   - In `spec/`: `LungSpec.Migrations` (`schema.md` §5.3) shrinks to a single typed `schemaVersion : String` contract (no SQL strings, no checksum runner in Lean).
2. **Hand-written SQL in `pool/`:**
   - `pool/sql/lung.sql` functions (`lung.send`, `lung.claim`, `lung.renew`, `lung.finish`, `lung.snapshot`, `lung.outcomes`, `lung.original`, `lung.reap`, `lung.cancel`, `lung.release`, `lung.open_queue`, `lung.close_queue`) are **`SECURITY DEFINER`** and explicitly pin `SET search_path = lung, pgmq, pg_temp` on every function definition, and reference `lung.sent`, `lung.hold`, `lung.outcome`, and `pgmq.*` **schema-qualified**.
   - `pool/lung-q` invokes `lung.*` functions **schema-qualified** (`select lung.send(...)`).
   - Therefore, `pool/sql/lung.sql` and `pool/lung-q` are **completely unaffected** by client `search_path` changes!

---

## 3. Isolation of `pgmq` and Existing `lung.*` Pool Tables

### Measured in throwaway Postgres
- With `search_path = lung_0002, public` active on the session:
  - `lung.open_queue('pool')` and `lung.send('pool', 'item-1', '{"hello":1}', 0)` worked normally.
  - `SELECT * FROM lung.snapshot('pool')` returned `1|0|t|{"id": "item-1", "hello": 1}`.
  - `pgmq.meta` and `lung.sent` retained their rows untouched.
- **Why:** `pgroll` only creates/manages versioned view schemas for the schema it targets (e.g. `lung` or a dedicated `plan` schema) and stores its own history in `pgroll.*`. It does not alter `pgmq.*` tables, `pgmq` extension objects, or `lung.sent`/`lung.hold`/`lung.outcome` unless a migration explicitly targets them.
- **Recommendation for clean separation:** Even though `pgroll` can target `lung`, keeping `lung.sent`/`lung.hold`/`lung.outcome` unmanaged by `pgroll` (or placing `state-db` tables in `lung` while only writing `pgroll` migrations for the `state-db` tables) leaves the queue layer (`pool/sql/lung.sql` + `pool/sql/pgmq.sql`) untouched.

---

## 4. Migration Files, Application Workflow, and What Is Deleted

### How migration files are kept and applied
- **In git with the code:** Numbered `pgroll` migration files (JSON or YAML, e.g. `pool/migrations/0001_plan_init.json`, `0002_...json`) live in the repository alongside `pool/sql/`.
- **Order & ledger:** `pgroll` maintains its own `pgroll.migrations` table in Postgres (recording migration name, JSON/SQL body, status `started`/`completed`, parent, and timestamps).
- **One command per database:**
  - `pgroll start <file> --complete` (when additive/safe for immediate contract, or when no old binary is running) or two-step:
    1. `pgroll start <file>` before rolling binaries (creates new versioned view schema; old binaries stay on old view schema).
    2. Roll hosts to the new binary (new binary uses new `search_path`).
    3. `pgroll complete` once all hosts are on the new binary (drops old view schema & old columns).
  - If a roll fails mid-way, `pgroll rollback` drops the new versioned view schema and reverts the expand step cleanly without breaking old binaries.

### What is deleted when adopted (per decision `0081`: replace = delete)
1. **`lung.plan_migrations` table** in `pool/sql/plan.sql` (lines 33–38) and its `insert into lung.plan_migrations ...` block (lines 198–205).
2. **The `additive` boolean flag** on `lung.plan_migrations` (and the `additive` / `reversible` / `sql` / `checksum` fields sketched in `docs/studies/state-db/schema.md` §5.1 & §5.3 for `schema_migrations` and `LungSpec.Migrations`).
3. **The idempotent-reapply DDL boilerplate in `pool/sql/plan.sql`** (`do $$ if not exists ... end $$;` around constraints and `if not exists` workarounds) once `plan.sql` is converted into `pgroll` migrations.
4. **The manual apply + `plan_migrations` check in `pool/plan-conformance.sh`:**
   - Lines 50–52 (`adm < "$HERE/sql/plan.sql"` × 2 idempotence apply) are replaced by `pgroll init` + `pgroll migrate` (or `pgroll start --complete`) against the throwaway database.
   - Line 68 (`8 tables` including `plan_migrations`) becomes `7` plan tables, and line 69 (`read-back: 5 migration steps recorded` from `lung.plan_migrations`) is **deleted** (replaced by checking `pgroll status` / `pgroll.migrations`).
   - The **constraint negative tests (N1–N27)** in `pool/plan-conformance.sh` (lines 101–139) **stay**—they test the schema's `CHECK`, `FK`, `UNIQUE`, and append-only trigger invariants!

---

## 5. Operational Cost & Deployment

- **Where `pgroll` runs:** Only on **one** migration runner (the operator workstation or a designated migration job/host) per shared Postgres database—**never** on every worker host at startup. Worker hosts only need `psql` / `StatePort` with the binary's `search_path` version.
- **Fleet installation (`fleet-ops`):** `pgroll` is a single static Go binary (~15–20 MB). In `fleet-ops` data, it is added as a single pinned package/binary (only needed on hosts that run migrations or `pool/plan-conformance.sh`).
- **Managed cloud tenant (e.g. Supabase):** The migration runner connects over TLS (`sslmode=require`, direct connection port `5432`, **not** the transaction pooler port `6543`, because `pgroll` acquires DDL locks and runs multi-statement transactions) using the database owner/migration role.

---

## 6. Risks & Open Questions

1. **Non-superuser `pgroll init` on managed Postgres (UNVERIFIED HERE):** Must verify with the real `pgroll` binary whether `pgroll init` requires superuser (e.g. for event triggers) or works cleanly with a plain database owner role (`rolsuper = f`).
2. **Transaction pooler (`Supavisor` / `PgBouncer`) + `search_path`:** Session-level `SET search_path` does not stick across pooled transactions. `StatePort` must set `SELECT set_config('search_path', $1, true)` (transaction-local) inside the same transaction as `app.tenant_id`, or pass `search_path` per transaction.
3. **Trigger & `SECURITY DEFINER` interaction:** `lung.ask_answers` has `ask_answers_append_only` (`lung.prevent_mutation()`). `pgroll` updatable views forward `INSERT`/`UPDATE`/`DELETE` to the base table, so the trigger still fires—good—but `pgroll`'s own dual-write triggers during expand must be tested against `ask_answers` if `ask_answers` is ever altered.
4. **Raw SQL baseline vs structured operations:** An initial `sql` raw migration does not automatically generate `pgroll` versioned views for tables created inside raw SQL unless `pgroll` is given structured operations (`create_table`) or a subsequent structured migration touches them. Defining the `plan` tables as structured `pgroll` JSON operations avoids this gap.
5. **No `StatePort` in `impl/` yet:** `StatePort` is currently only a design spec (`docs/studies/state-db/schema.md`); adopting `pgroll` now for `pool/` only affects `pool/sql/plan.sql` and `pool/plan-conformance.sh`, while `StatePort` can be built `search_path`-aware from day one.

---

## 7. Recommendation, Smallest First Step, & Wiring Plan

**Recommendation:** **Adopt `pgroll`** for `state-db` / plan-layer migrations, conditioned on a 10-minute verification of `pgroll init` with a non-superuser role once `pgroll` is installed on a host with network access.

**Smallest first step:**
1. Install `pgroll` (pinned version) on one host via `fleet-ops` data.
2. Run a one-off check in `pool/plan-conformance.sh`'s throwaway container: `pgroll init` as non-superuser `lg_own`, convert `pool/sql/plan.sql` into `pool/migrations/0001_plan_init.json` (structured `create_table` + `sql` for `prevent_mutation` trigger), and run N1–N27 through the versioned view schema (`SET search_path = lung_0001_plan_init, public`).

**Wiring plan (per decision `0081`, spec first, one wiring change that deletes the old):**
1. **Spec first (`spec/`, unwired):** Update `docs/studies/state-db/schema.md` §5.3 (or add `LungSpec.SchemaVersion`) so `StatePort` carries `schemaVersion : String` and sets transaction-local `search_path` alongside `app.tenant_id`, removing `LungSpec.Migrations` SQL/checksum machinery.
2. **One wiring change (`pool/`):** Add `pool/migrations/0001_plan_init.json`, switch `pool/plan-conformance.sh` to `pgroll init` + `pgroll start --complete` + `search_path` verification, and **in the same commit delete** `lung.plan_migrations` (from `pool/sql/plan.sql` or `plan.sql` itself) and the old `plan_migrations` checks in `pool/plan-conformance.sh`.
