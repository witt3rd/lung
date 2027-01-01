---
name: lung-new-cloud-app
description: Provision, seed, and deploy a new cloud-hosted Lung App Framework application end-to-end (control-plane Postgres + pgroll migrations, telemetry OLAP, private object storage, write-only runtime secrets store, OAuth identity, web gateway, credential broker, and autonomous worker containers). Port-first and cloud-agnostic with pluggable stack profiles (preferred Cloudflare + Supabase + ClickHouse + OpenRouter + GCP, plus Azure/AWS/full-GCP).
---

# Creating & Seeding a New Lung Cloud App

Lung is a **port-first application framework** (Decision `0007`, Decision `0083`): the framework defines the **runtime ports** an app requires, and the **application chooses its cloud stack** (Cloudflare + Supabase, Azure, AWS, or full GCP). Never hardcode a cloud vendor, domain, or tenant inside Lung core.

Use [product practice](../lung-product-practice/SKILL.md) to establish the application's own mission and acceptance criteria. After seeding the project and scope, follow [database publication](../lung-product-practice/references/database-publication.md) under separate authority. Provisioning alone does not authorize work.

## Core Invariants (Apply to Every Cloud Stack)
1. **Strict Tenant & Legal Isolation:** Never copy secret values from another project or LLC. Always start from empty secret slots in the operator's secret manager (e.g., Doppler) and generate fresh per-app credentials.
2. **Zero Secret-Manager Dependency in Production (Decision `0070`):** Doppler (or local secret tooling) is strictly for **operator bootstrap & admin**. Production runtime services read secrets exclusively from the cloud stack's native write-only **Secrets Store** (Cloudflare Secrets Store, Azure Key Vault, AWS Secrets Manager, or GCP Secret Manager).
3. **All Factory State in Postgres (Decision `0080`), Telemetry in OLAP:** Postgres holds `lung.*` control-plane state (`pgmq`, `vector`, `pgcrypto`, `pgroll` migrations `0001`–latest). ClickHouse (or equivalent OLAP) is append-only output telemetry (`lung_ingest` write-only, `lung_read` read-only).
4. **Canonical `project_id === scope_id`:** When seeding a top-level app project, use the same UUID for `lung.projects.project_id` and its root `lung.scopes.scope_id`.
5. **Ephemeral Credentials via Broker:** Workers and Steward Chat never hold long-lived GitHub PATs or static org LLM keys — they call the **Credential Broker** to mint short-lived GitHub App installation tokens and per-task LLM keys.
6. **Direct Landing Only:** Every repo config change (`wrangler.jsonc`, `+server.ts`, `Dockerfile`, `lung-app.json`) lands through `.land/land-direct` from a clean worktree.

---

## The 10 Cloud Ports (Vendor-Neutral Contract)

Every Lung cloud app maps these 10 ports onto its chosen cloud stack:

| # | Port | Contract / Requirement | Preferred Stack (`references/stack-cloudflare-supabase.md`) | Azure Stack (`references/stack-azure.md`) |
|---|---|---|---|---|
| 1 | **Control-Plane DB** | Postgres 16+ with `pgmq`, `vector`, `pgcrypto`; `pgroll` JSON migrations `0001..latest`; `pool` & `inbox_owner` queues | Supabase Postgres (dedicated project per top-level app) | Azure Database for PostgreSQL Flexible Server |
| 2 | **Telemetry OLAP** | HTTP SQL endpoint; `lung_telemetry` DB; least-privilege `lung_ingest` & `lung_read` users | ClickHouse Cloud (co-located region, idle scaling) | ClickHouse Cloud or Azure Data Explorer (ADX) |
| 3 | **Object Storage** | Private S3-compatible bucket for operator/ask attachments (`FILES`) + fleet snapshots | Cloudflare R2 (`<app>-files`, `<app>-snapshots`) | Azure Blob Storage (private containers) |
| 4 | **Runtime Secrets** | Write-only secrets store bound directly into runtime services (zero Doppler in prod) | Cloudflare Secrets Store | Azure Key Vault (Managed Identity) |
| 5 | **Identity / OAuth** | OIDC/OAuth2 login (Google via GCP + GitHub) mapped to `lung.principals` + `lung.scope_memberships` | Supabase Auth + GCP OAuth + GitHub OAuth | Microsoft Entra ID / Supabase Auth + GCP OAuth |
| 6 | **Edge Web + Gateway** | Hosts `@lung/ui` + `handleLungGateway` (`/v1/*`) + app's own domain routes | Cloudflare Workers + Assets (`<app>.<domain>`) | Azure Container Apps (`<app>.<domain>`) |
| 7 | **Credential Broker** | Mints short-lived GitHub App installation tokens + per-task LLM keys + OLAP creds | Cloudflare Worker (`<app>-broker.<domain>`) | Azure Container Apps (`<app>-broker.<domain>`) |
| 8 | **Autonomous Workers** | `linux/amd64` container running pinned `lung-*` binaries (`vX.Y.Z`), polling `pgmq` | Cloudflare Containers (`<app>-worker.<domain>`) | Azure Container Apps Jobs / Replica (`JailMode.container`) |
| 9 | **Voice / Realtime** *(optional)* | LiveKit WebRTC/SIP media + voice agent (Decision `0087`) | **GCP** Compute Engine / GKE *(reuses the GCP account already needed for Google OAuth — eliminates a separate VPS vendor)* | Azure Container Apps / AKS |
| 10 | **Shared Memory** *(Prospecta v2.0+)* | Shared agent memory & Queryable Memory (`/ghost-probe`, `/retain`, `/docs/*`) backed by the app's Postgres (`prospecta` schema, migrations `0001`–`0026`) | Cloudflare Container (`<app>-memory.<domain>`, `basic` instance, `ubuntu:24.04` + `prospecta-serve`) | Azure Container Apps (`prospecta-serve`) |

---

## 7-Step Bootstrap Procedure

Load the stack reference file for the target cloud before running commands:
- Preferred stack: `references/stack-cloudflare-supabase.md`
- Azure stack: `references/stack-azure.md`

### Step 1 — Bootstrap Secret Slots (Management Keys Only)
Create a dedicated, isolated secret project (e.g., `doppler / <org>-<app> / dev`) with **empty** placeholders. Ask the operator to supply **only the management/admin credentials** (never copy values from another app):
- Cloud platform management token + account/subscription ID
- Control-plane DB management token + org ID
- Telemetry OLAP management API key + secret + org ID
- LLM provider provisioning/management key (e.g., `OPENROUTER_MANAGEMENT_KEY`)
- GitHub App (`GITHUB_APP_ID` + private key `.pem`, installed on `<org>/<repo>` with `Contents: Read & Write` + `Metadata: Read`)
- OAuth credentials (GCP Google OAuth Client ID/Secret + GitHub OAuth Client ID/Secret)

Everything else (DB passwords, OLAP user passwords, broker bearer token, installation ID, app slug) is **generated or discovered automatically** via API.

### Step 2 — Provision Storage & Runtime Secrets Store
1. Create private attachment bucket (`<app>-files`) and snapshot bucket (`<app>-snapshots`).
2. Create the cloud runtime Secrets Store (e.g., `<org>_secrets`).
3. Verify API access before moving on.

### Step 3 — Provision & Bootstrap Control-Plane Postgres
1. Create a dedicated Postgres database/project in the chosen region; generate a strong random DB password and store it in both the operator secret manager and the cloud Secrets Store.
2. Enable extensions: `pgmq`, `vector`, `pgcrypto`.
3. Apply `pool/sql/lung.sql` and all generic framework migrations `pool/migrations/0001..latest` (via `pgroll` / SQL `up` operations) — **never** include another app's domain schema.
4. Open `pgmq` queues: `pgmq.create('pool')`, `pgmq.create('inbox_owner')`.
5. Expose the `lung` schema to the API/gateway role and grant `service_role` privileges on `lung.*`.
6. Seed the canonical project (`lung.projects`), root scope (`lung.scopes` with `scope_id === project_id`), and initial `owner` principals (`lung.principals`, `lung.channel_links`, `lung.scope_memberships`).

### Step 4 — Provision & Bootstrap Telemetry OLAP
1. Create the OLAP service in the **same region** as Postgres (with idle scaling enabled for cost efficiency).
2. Create database `lung_telemetry` and least-privilege users `lung_ingest` (`INSERT, SELECT, CREATE TABLE`) and `lung_read` (`SELECT`) with strong random passwords meeting provider password rules.
3. Mirror both passwords into the cloud Secrets Store.

### Step 5 — Configure Identity (GCP Google OAuth + GitHub OAuth)
1. Configure auth `site_url` (`https://<app>.<domain>`) and `uri_allow_list` (`https://<app>.<domain>/**,http://localhost:5173/**`).
2. Register the auth callback URL in GCP Console (Google OAuth Web Client) and GitHub Org OAuth Apps.
3. Push Client IDs & Secrets into the auth provider via Management API and verify both providers return `enabled: true`.

### Step 6 — Verify GitHub App & LLM Provisioning, Deploy Broker + Web + Workers
1. Sign an RS256 JWT with `GITHUB_APP_ID` + `.pem` to auto-discover `GITHUB_APP_SLUG` and `GITHUB_APP_INSTALLATION_ID`, and verify installation token minting against `<org>/<repo>`.
2. Verify `OPENROUTER_MANAGEMENT_KEY` (or chosen LLM provisioning key) and mirror into the cloud Secrets Store.
3. Generate a 32-byte hex `BROKER_BEARER_TOKEN` and mirror into the cloud Secrets Store.
4. Deploy **Credential Broker** (`https://<app>-broker.<domain>`).
5. Wire **Web + Gateway** (`web/wrangler.jsonc` or container manifest + `web/src/routes/v1/[...path]/+server.ts` passing `brokerUrl`, `brokerBearerToken`, `attachmentsBucket`, `GET/POST/PUT/PATCH/DELETE`), deploy to `https://<app>.<domain>`, and land the repo config via `.land/land-direct`.
6. Build/push the pinned `lung-*` (`vX.Y.Z`) worker container image and deploy **Autonomous Workers** (`https://<app>-worker.<domain>`).

### Step 7 — Smoke-Test & Zero-Doppler Audit
- `GET https://<app>.<domain>/` → `HTTP 200` with valid TLS.
- Sign in via Google or GitHub OAuth → lands as `owner` with Steward Chat live.
- Verify `https://<app>-broker.<domain>` is reachable with TLS and authenticates `BROKER_BEARER_TOKEN`.
- Confirm **zero** Doppler tokens or static secrets exist in any deployed service's environment variables (all sensitive bindings point to the cloud Secrets Store).
- If Voice/LiveKit is needed later, deploy LiveKit on the **same GCP project** already created for Google OAuth (see `references/stack-cloudflare-supabase.md` §6).
