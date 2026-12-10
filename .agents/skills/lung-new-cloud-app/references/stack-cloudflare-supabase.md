# Preferred Cloud Stack Profile: Cloudflare + Supabase + ClickHouse + OpenRouter + GCP

This profile maps Lung's 9 cloud ports onto our preferred serverless/managed stack:
- **Edge, Containers, Object Storage & Secrets:** Cloudflare (Workers + Assets, Containers, R2, Secrets Store, DNS)
- **Control-Plane DB & Auth:** Supabase (dedicated Postgres + `pgmq` + `pgroll` + Supabase Auth)
- **Telemetry OLAP:** ClickHouse Cloud (`lung_telemetry`, co-located AWS region, idle scaling)
- **LLM Routing & Key Provisioning:** OpenRouter (Management API + per-task ephemeral keys)
- **Git Identity:** GitHub App installed on the app's repository
- **Google OAuth + Optional Voice/LiveKit:** **Google Cloud Platform (GCP)** — you already need GCP for Google OAuth, so hosting LiveKit WebRTC/SIP on the same GCP project eliminates a separate VPS vendor.

---

## 1. Subdomain & TLS Convention (Universal SSL)

Cloudflare Universal SSL covers **one subdomain level** (`*.<domain>`) for free (two-level subdomains like `broker.<app>.<domain>` require Advanced Certificate Manager). Always use flat 1-level subdomains:
- `https://<app>.<domain>` — Web app + `@lung/ui` gateway (`<app>-web`)
- `https://<app>-broker.<domain>` — Credential broker (`<app>-credential-broker`)
- `https://<app>-worker.<domain>` — Autonomous worker containers (`<app>-worker`)
- `https://lk-<app>.<domain>` *(optional)* — LiveKit WebRTC/SIP on GCP

---

## 2. Cloudflare Setup & Gotchas

### Required Account Prerequisites
1. **Workers Paid plan ($5/mo)** — required for Cloudflare Containers (`code: 1000 Unauthorized` on `/containers/me` otherwise).
2. **R2 enabled once** in Dashboard (**R2 Object Storage → Enable R2**; API returns `code: 10042` until clicked once).
3. **`workers.dev` subdomain registered** — can be created via API if missing:
   `PUT /client/v4/accounts/$CLOUDFLARE_ACCOUNT_ID/workers/subdomain` with `{"subdomain":"<org-slug>"}`.

### Required `CLOUDFLARE_API_TOKEN` Permissions
Create an **Account API Token** (or User API Token) with:
- Account → **Workers Scripts: Edit**
- Account → **Workers R2 Storage: Edit**
- Account → **Secrets Store: Edit**
- Account → **Containers: Edit** *(or Cloudchamber: Edit)*
- Account → **Workers Builds Configuration: Edit**
- Zone → **DNS: Edit** (on `<domain>`)

*(Legacy Global API Keys do **not** work for Cloudflare Containers.)*

### Secrets Store Naming Convention
Prefix every secret in the org's Secrets Store (`<org>_secrets`) with `<app>_` so multiple apps can share one org store cleanly:
- `<app>_supabase_db_password`, `<app>_supabase_publishable_key`, `<app>_supabase_secret_key`, `<app>_postgres_url`
- `<app>_clickhouse_insert_user`, `<app>_clickhouse_ingest_password`, `<app>_clickhouse_read_password`
- `<app>_openrouter_management_key`, `<app>_openrouter_api_key`
- `<app>_github_app_private_key`, `<app>_broker_token`

---

## 3. Supabase Setup & Gotchas

1. **Create dedicated project** via Management API (`POST /v1/projects`, region e.g. `us-west-2`) with an alphanumeric 32-char generated `db_pass` (avoids URL-encoding bugs in `postgresql://` URIs).
2. **Fetch API keys** (`GET /v1/projects/$REF/api-keys?reveal=true`) and **IPv4 Session Pooler** (`GET /v1/projects/$REF/config/database/pooler` → port `5432`, user `postgres.$REF`).
3. **Expose `lung` schema in PostgREST:**
   `PATCH /v1/projects/$REF/postgrest` with `{"db_schema": "public, graphql_public, lung"}`.
4. **Bootstrap DB:**
   - `CREATE EXTENSION IF NOT EXISTS pgmq; vector; pgcrypto;`
   - Apply `pool/sql/lung.sql` and generic `pool/migrations/0001..latest` (never another app's domain tables).
   - `SELECT pgmq.create('pool'); SELECT pgmq.create('inbox_owner');`
   - `GRANT USAGE ON SCHEMA lung TO service_role, authenticated, anon; GRANT ALL ON ALL TABLES/SEQUENCES/FUNCTIONS IN SCHEMA lung TO service_role;`
5. **Seed canonical identity:**
   - Insert `lung.projects` and `lung.scopes` with **`scope_id === project_id`**.
   - Insert initial `owner` humans into `lung.principals`, `lung.channel_links` (`channel_kind = 'email'`, `external_user_id = '<email>'`), and `lung.scope_memberships` (`role = 'owner'`).

---

## 4. ClickHouse Cloud Setup & Gotchas

1. **Create service** (`POST /v1/organizations/$CLICKHOUSE_ORG_ID/services`) in the **same AWS region** as Supabase (`us-west-2`) using modern sizing fields (not legacy `tier`):
   ```json
   {
     "name": "<app>",
     "provider": "aws",
     "region": "us-west-2",
     "minReplicaMemoryGb": 8,
     "maxReplicaMemoryGb": 16,
     "numReplicas": 1,
     "idleScaling": true,
     "idleTimeoutMinutes": 15,
     "ipAccessList": [{"source": "0.0.0.0/0", "description": "Cloudflare Workers and Containers TLS"}]
   }
   ```
2. **Password policy:** ClickHouse Cloud requires **at least 1 special character** (`!`, `#`, `-`) in `CREATE USER ... IDENTIFIED BY '...'` (plain alphanumeric fails with `DB::Exception: Code 36`).
3. **Least-privilege users:** Create `lung_telemetry`, `lung_ingest` (`INSERT, SELECT, CREATE TABLE ON lung_telemetry.*`), and `lung_read` (`SELECT ON lung_telemetry.*`).

---

## 5. GCP (Google OAuth + Optional LiveKit Voice) & GitHub OAuth

### OAuth Callback URL
Both Google (GCP) and GitHub OAuth Apps use the exact Supabase Auth callback:
```
https://<supabase-ref>.supabase.co/auth/v1/callback
```
Configure Supabase Auth via Management API (`PATCH /v1/projects/$REF/config/auth`):
- `site_url`: `https://<app>.<domain>`
- `uri_allow_list`: `https://<app>.<domain>/**,http://localhost:5173/**`
- `external_google_enabled: true` + `external_google_client_id` + `external_google_secret` (from GCP Console → APIs & Services → Credentials → Web OAuth Client)
- `external_github_enabled: true` + `external_github_client_id` + `external_github_secret` (from GitHub Org → Settings → Developer settings → OAuth Apps)

### Optional Voice / LiveKit on GCP (Replaces Separate VPS Provider)
Because the app already has a GCP project for Google OAuth, host LiveKit WebRTC/SIP (Decision `0087`) in the **same GCP project** (e.g., a Compute Engine VM with static IP + UDP `50000–60000`, TCP `443/7881`, or GKE Autopilot) rather than onboarding a separate VPS vendor like Hetzner. Store `LIVEKIT_API_KEY` / `LIVEKIT_API_SECRET` in Cloudflare Secrets Store (`<app>_livekit_*`).

---

## 6. Web, Broker & Worker Container Wiring

- **`web/src/routes/v1/[...path]/+server.ts`:** Pass `brokerUrl`, `brokerBearerToken` *(note exact field name in `EdgeGatewayConfig`)*, `openrouterApiKey`, `attachmentsBucket: env.FILES`, and export all 5 verbs (`GET`, `POST`, `PUT`, `PATCH`, `DELETE`).
- **`cloud/broker`:** Deploy as `<app>-credential-broker` on `https://<app>-broker.<domain>` bound to Secrets Store secrets (`BROKER_BEARER_TOKEN`, `OPENROUTER_MGMT_KEY`, `GITHUB_APP_PRIVATE_KEY_PEM`, `CLICKHOUSE_INSERT_USER`, `CLICKHOUSE_INSERT_PASSWORD`).
- **`cloud/worker`:** Deploy as `<app>-worker` on `https://<app>-worker.<domain>` with pinned `vX.Y.Z` `lung-*` binaries (`standard-4`, `max_instances: 4`), bound to `LUNG_POSTGRES_URL`, `LUNG_BROKER_TOKEN`, and `LUNG_CLICKHOUSE_PASSWORD` from Secrets Store.

---

## 7. Hard-Won Operational Checklist (Avoid These 5 Pitfalls)

1. **Portfolio → Two-Project Topology:** Seed `<app>` as a `kind = 'portfolio'` root scope (`project_id = NULL`) and create TWO `lung.projects` rows (`<app>-dev` with `repo_url` for the Software Factory; `<app>-prod` with `repo_url = ''` for the Operating Economy), each with a matching `kind = 'project'` scope where `scope_id === project_id`.
2. **Standard 7 Model Classes on `_default` Only:** Seed `openrouter-default` (`allowance_id = 'default'`) and all 7 standard Lung model classes (`fast`, `everyday`, `frontier`, `decision`, `embedding`, `stt`, `tts`) on `_default` (`00000000-0000-0000-0000-000000000000`) — do NOT add per-project overrides on `<app>-dev` or `<app>-prod`, so both inherit cleanly.
3. **Expose `pgmq` in PostgREST for Worker Cron Dispatch:** Set `db_schema = "public, graphql_public, lung, pgmq"` via Supabase Management API and run `GRANT USAGE ON SCHEMA pgmq TO service_role; GRANT SELECT ON ALL TABLES IN SCHEMA pgmq TO service_role;` — otherwise `dispatchReadyItems` cannot poll `pgmq.q_pool`.
4. **Exact `cloud/worker` Bindings & Cron Trigger:**
   - Include `"triggers": { "crons": ["* * * * *"] }` and `"workers_dev": false`.
   - Bind `SUPABASE_DB_PASSWORD` and `BROKER_BEARER_TOKEN` from Secrets Store alongside `LUNG_POSTGRES_HOST`, `LUNG_POSTGRES_USER`, and `LUNG_SUPABASE_URL` (`resolveSecretsStoreEnv` assembles `LUNG_POSTGRES_URL` automatically).
   - Set **`LUNG_SUPABASE_KEY`** via `wrangler secret put LUNG_SUPABASE_KEY` (read as a plain Worker secret by `dispatchReadyItems`).
   - Verify live dispatch with `POST https://<app>-worker.<domain>/v1/dispatch` (`Authorization: Bearer $BROKER_BEARER_TOKEN`) → `200 { "ok": true, "dispatched": 1 }`.
5. **OAuth Front-Door, Public Legal Routes & Stateful `/fleet`:**
   - `/v1/auth/me` returns **`approved: boolean`** (not `authenticated`) and `principal.memberships[0].role`.
   - Gate every app route behind Google/GitHub OAuth **except `/privacy` and `/terms`** (required for Google OAuth verification).
   - Wire `/fleet` to a stateful `GatewayClient('')` controller passing `client.setAccessToken(loadStoredSession()?.access_token)` into `UnfoldingCanvas` + `StewardDrawer`.
6. **Seed `lung.host_profiles` for the Cloud Worker:**
   - Insert `<app>-worker-1` into `lung.host_profiles` with **`repos = ARRAY['lung']`** (only local pre-cloned paths belong in `repos`; putting a remote HTTPS URL in `repos` breaks `git worktree`), **`repo_urls = {"lung": "/opt/lung", "<app>-dev": "https://github.com/<org>/<repo>.git"}`**, `repo_url_template = NULL` (not `''`), `credentials` pointing to `https://<app>-broker.<domain>`, and `telemetry_sink` pointing to the app's ClickHouse endpoint.
   - Set **`LUNG_HOST_ID = "<app>-worker-1"`** in `worker/wrangler.jsonc`.
7. **Worker Durable Object Secrets & GitHub App Env:**
   - Bind **`LUNG_POSTGRES_URL`**, **`LUNG_BROKER_TOKEN`**, and **`LUNG_SUPABASE_KEY`** via `wrangler secret put` on `<app>-worker` so the Durable Object (`buildContainerEnv`) receives plain strings directly.
   - Set **`LUNG_GITHUB_APP_ID`**, **`LUNG_GITHUB_INSTALLATION_ID`**, **`LUNG_GITHUB_REPO`** (repo name without org prefix), and the app's bot git identity (`<app-bot>[bot]`) in the worker container image so `/usr/local/bin/lung-git-cred` mints installation tokens via `<app>-broker.<domain>/v1/github/mint`.
   - Smoke-test before dispatching: `git ls-remote https://github.com/<org>/<repo>.git HEAD` inside the worker image with `LUNG_BROKER_URL` + `LUNG_BROKER_TOKEN` must return the live `HEAD` SHA.
8. **Strict String `adapter` Values & Default Model Class (`0052`):**
   - Every value inside `lung.project_providers.adapter` must be a JSON **string** (e.g. `"wall_seconds": "21600"`, never a JSON number).
   - Seed `_default` *before* creating `<app>-dev` / `<app>-prod` (so `trg_projects_inherit_default_routes` copies `_default` automatically on `INSERT`), keep `is_default = true` on `everyday` (`hop_order = 0`), and keep `stt`/`tts`/`embedding` on `_default` only (never marked `is_default = true` on coding projects).
   - Every `credential_ref` in `lung.host_profiles.credentials` must reference a project that is also listed in `lung.host_profiles.repo_urls`.
9. **ClickHouse Live Worker Tail & Broker Vars:**
   - Create `lung_telemetry.telemetry_events` in ClickHouse during Step 4 (not just the `lung_telemetry` database).
   - Set **`CLICKHOUSE_ENDPOINT`** (not `CLICKHOUSE_URL`), **`CLICKHOUSE_DATABASE = "lung_telemetry"`**, and **`CLICKHOUSE_TABLE = "telemetry_events"`** on `<app>-credential-broker`, and verify `POST /v1/clickhouse/mint` returns `{"ok": true}`.
   - Never reuse a tenant-specific worker entrypoint image with hardcoded tenant/ClickHouse URLs — worker entrypoints must read `LUNG_TENANT` and `telemetry_sink.url` from `lung.host_profiles` / env dynamically.
10. **Allow Cloud Bot in `.land/land.conf` (`LAND_AUTHORS`):**
    - Add `<github-app-id>+<bot-slug>[bot]@users.noreply.github.com` to `LAND_AUTHORS` in the app repo's `.land/land.conf` (landed with `LAND_OWNER=1 .land/land-direct`) before dispatching workers, or `.land/land-direct` will refuse cloud worker commits in 1 s.
11. **Non-Disruptive Container Rollouts (`rollout_active_grace_period`):**
    - Always set `"rollout_step_percentage": 25` **and** `"rollout_active_grace_period": 1800` (30 min) in `worker/wrangler.jsonc`. Without `rollout_active_grace_period`, Cloudflare defaults to `0` seconds and immediately sends `SIGTERM` to in-flight containers during every rollout step.
