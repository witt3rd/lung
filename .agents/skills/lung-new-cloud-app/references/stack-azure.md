# Azure Cloud Stack Profile (Blueprint)

This profile maps the exact same 9 Lung App Framework cloud ports onto **Microsoft Azure**, keeping `lung` core 100% vendor-neutral.

## Port Mapping

| # | Lung Cloud Port | Azure Service | Notes |
|---|---|---|---|
| 1 | **Control-Plane DB** | Azure Database for PostgreSQL Flexible Server (PG 16+) | Enable `pgmq`, `vector`, `pgcrypto`; apply `pool/sql/lung.sql` + `pgroll` `0001..latest`; open `pool` & `inbox_owner`. |
| 2 | **Telemetry OLAP** | ClickHouse Cloud (Azure region) or Azure Data Explorer (ADX) | ClickHouse Cloud on Azure preserves 100% HTTP SQL wire compatibility with `lung-telemetry` and `handleLungGateway`. |
| 3 | **Object Storage** | Azure Blob Storage (private containers `<app>-files`, `<app>-snapshots`) | Bound via Managed Identity or S3-compatible gateway adapter on the `attachmentsBucket` port. |
| 4 | **Runtime Secrets** | Azure Key Vault | Accessed via **User-Assigned Managed Identity** (zero Doppler and zero static secrets in production, Decision `0070`). |
| 5 | **Identity / OAuth** | Microsoft Entra ID (OIDC) + optional GCP Google OAuth / GitHub OAuth | Map verified OIDC `email` / `oid` claims onto `lung.principals` + `lung.scope_memberships`. |
| 6 | **Edge Web + Gateway** | Azure Container Apps (`<app>.<domain>`) + Azure Front Door / Managed TLS | Runs SvelteKit Node adapter hosting `@lung/ui` + `handleLungGateway` (`/v1/*`). |
| 7 | **Credential Broker** | Azure Container Apps (`<app>-broker.<domain>`, internal ingress or mTLS) | Mints ephemeral GitHub App installation tokens + LLM keys (Azure AI Foundry / OpenRouter). |
| 8 | **Autonomous Workers** | Azure Container Apps Jobs / Replicas (KEDA Postgres `pgmq` scaler) | Uses **`JailMode.container`** (`LUNG_JAIL_MODE=container`, no `bwrap` inside unprivileged containers; `CAP_SYS_ADMIN` not required). |
| 9 | **Voice / Realtime** *(optional)* | LiveKit on Azure Container Apps / AKS | Co-located in the same Azure VNet/region. |

## Key Azure-Specific Notes
- **Container Jail Mode:** Azure Container Apps runs unprivileged Linux containers without nested user namespaces (`bwrap`). Set `LUNG_JAIL_MODE=container` so the container boundary itself is the sandbox (supported in `lung v0.1.3+`).
- **Bootstrap Secret Slots:** Use `AZURE_SUBSCRIPTION_ID`, `AZURE_TENANT_ID`, `AZURE_CLIENT_ID`, `AZURE_CLIENT_SECRET` (or `az login` OIDC) in the operator's bootstrap secret project, then store all runtime secrets in Azure Key Vault.
- **Zero Vendor Coupling in App Code:** Keep all Azure SDK / Key Vault / Blob bindings inside the app's thin route adapter (`web/src/routes/v1/[...path]/+server.ts` and deployment manifests) so the app can move between Azure, Cloudflare, AWS, or GCP without touching `spec/` or `@lung/ui`.
