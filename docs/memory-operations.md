# Memory operations: what lung needs from a memory deployment

Requirements for whoever sets up the memory service (the fleet now, a cloud later). Lung's side is decision `docs/decisions/0073-lung-memory-via-prospecta.md` and its specs (`spec/LungSpec/Memory*.lean`). The provider is Prospecta's HTTP service (its own docs: `source-contract.md`, `deployment.md`, `backup-restore.md`). Names only here: no value, address or hostname belongs in this repository (the address is the host profile's `memory_url`; the token is in the secret store).

Words: **proved** = a theorem in `spec/`; **tested** = Tier 1 against a stand-in; **observed** = seen once against a real deployment (`docs/decisions/0073` live runs, 2026-11-21/22); **claimed** = the provider's word, which lung cannot check (`docs/trust-ledger.md` T51).

## 1. What lung needs

| Need | Requirement |
|---|---|
| The wire | `POST` to the memory service URL, JSON, `lung-memory/1` (`MemoryWire`: decoder proved, fails closed). HTTP 200 for every well-formed request. Ops: `recall` (task, banks), `search` (query, banks), `retain` (bank, text, source), `delete_bank` (exact name, ONLY `lung-scratch-*`; the service refuses any other). Lung itself sends `recall`, `search` and `retain`; `delete_bank` is for test cleanup. |
| Replies | Every reply carries `retention: attested\|unattested` (absent or another word = malformed, proved). A record carries `bank, id, text, source, date`. A failure is `{"status":"unavailable","reason":<word>,"detail":...}`; reasons: `transport timeout malformed scope cost provider retention`. |
| Idempotent retain | `source` is the key (`lung:<run id>:<part>`); a resend returns the same id (observed). The service refuses the same text under another key (HTTP 409 in the service log, `provider` to lung); lung's texts name the run, so this does not collide. |
| Unknown bank | The whole request is `unavailable`, reason `scope`, detail `unknown bank: <name>` (observed). A bank is created by its first `retain`, so a profile whose bank was never written to starts as `scope` until then. |
| Auth | `Authorization: Bearer <token>`; no or a wrong token is HTTP 401 with a body that is not the wire's shape, so lung reports it as `transport` (observed). |
| Database | Postgres with pgvector (HNSW indexes per bank; a new bank builds them on creation). |
| Model access | An OpenRouter key for the service's embedder, reranker and query writer (the writer is `deepseek/deepseek-v4.1-flash`, decision 0073 item 5). Lung's own model calls are separate (the build host's key). |
| Zero data retention | A typed per-deployment parameter, not a constant: the profile's `memory_zdr`. Where `true`, lung treats an `unattested` reply as `unavailable retention` (proved) and a retain as not stored. The service attests only when its operator asserts it for a zero-retention OpenRouter key; that is a **claim** (lung cannot check it, nor the model providers behind it). A deployment that needs ZDR (work for an employer or an org) must set both. |
| Time | A recall takes about 5 s (the query-writer call; observed), a search 0.6-1.4 s, the first retain of a bank ~3 s. Lung's silence deadline is `memory_timeout_ms`, **default 30000 ms** when absent (`docs/limits.md`). A shorter one turns a healthy recall into `unavailable timeout`. |

Failure never stops a run: a failed recall is one fixed line and the run goes on; a failed retain is `memory.unretained` plus a stderr line (tested; observed for bad token and closed port).

## 2. Configuration (names only)

- `LUNG_MEMORY`: unset, empty or `0` is off (today's request bytes and journal: proved, tested), `1` on; any other value is refused. **Default off.**
- `LUNG_MEMORY_PROFILE`: a JSON object with `memory_url`, `memory_token_env`, `memory_timeout_ms` (optional), `memory_banks` (the attached banks), `memory_zdr`, `memory_write_bank` (optional; must be one of `memory_banks`; absent means no retain and no `memory_retain` tool).
- The token: the profile's `memory_token_env` NAMES a variable; the convention is `PROSPECTA_LUNG_MEMORY_TOKEN`, held in the secret store (Doppler). The value is never in the profile, a body, a journal or this repository.
- Three bank scopes, attached per run (one lookup per attached bank, merged by the provider's score; no compound bank): `lung-class-<profile>`, `lung-domain-<project>`, and the identity's own bank. A record from a bank that is not attached makes the whole call `unavailable scope` (proved). The service must report a record's bank truthfully (claimed).
- Service side, by name: the bind address and port, the service token (the same value the lung side reads), `DATABASE_URL`, `OPENROUTER_API_KEY`, the embedder model and its dimension, the query-writer model, `PROSPECTA_ZDR_ATTESTED`, and the Postgres session options that bound a parallel index build (`PGOPTIONS`: required where shared memory is small, or a new bank's index build fails and leaves an invalid index). Bind to the private network, never to all interfaces.

## 3. Where lung runs

Lung builds and runs on a build host that reaches the memory service over the private network (the profile's URL). A workstation that is a no-build host never builds lung, and Tier 1 runs on the build host (`land-direct`). A run needs only the profile, the token variable in its environment and a route to the service. Egress: what leaves the host is the brief, the outcome and the report, and recall/search queries, to the service and onward to its model providers (the owner's decision, 0073).

## 4. Testing: the scratch bank

Never write test text into a real bank. Use `lung-scratch-<date or tag>`: `retain` an invented note (this creates the bank), `search`/`recall` it, run a lung turn with the scratch bank as `memory_banks` and `memory_write_bank`, then `delete_bank` it (the service answers `deleted` with the document count; afterwards the name is `unknown bank`). A capped lung turn: `LUNG_MAX_TASKS=1`, `LUNG_CALLS_PER_HOUR` small, `timeout`.

## 5. What a deployment must pass (health and boot checks)

1. `GET` health answers `{"status":"ok"}` without auth within 10 s.
2. A request without the token is 401.
3. Scratch round trip with the token: `retain` returns `retained` (repeat: same id), `search` finds it with all five record fields, a mistyped bank returns `unavailable`/`scope`/`unknown bank`, `delete_bank` returns `deleted` with the right count, `delete_bank` on a non-scratch name is refused.
4. Afterwards no invalid index exists (`pg_index` with `indisvalid` false: none) and no index of the scratch bank remains.
5. `retention` is `attested` exactly when the deployment means it (when `memory_zdr` is true in any profile, `unattested` makes lung refuse).
6. The newest database dump is less than 26 h old with a matching checksum, and the off-box copy's checksum equals it (read the small checksum file only; bound it with `timeout`; a down copy target warns and does not fail).
7. Per-bank document counts only grow.

## 6. Backup and restore

One shared database holds every bank, so one nightly `pg_dump -Fc` of the whole database is the backup; verify it each night (checksum, `pg_restore --list`, a restore into a scratch database with per-bank document counts compared), keep a short history, and copy the latest verified dump off the host (one file overwritten each night; a failed copy logs and does not fail the dump). Restore: `pg_restore --no-owner` into an empty database, with the same session options as the service for the index builds. The dump script belongs in the fleet's managed configuration, not in another project's checkout.

## 7. Reboot order

Storage mounted, then the database (healthy: `pg_isready`), then the private network up (the service binds to its address), then the memory service (it migrates on start), then the gateways or any other client of the same database. The off-box copy target must be mounted before the nightly dump (the dump tolerates its absence, the copy then fails with one log line). The memory service and the gateways do not depend on each other. Lung itself is not ordered: with the service down a run goes on without memory.

## 8. Cloud mapping

| Part | Today (the fleet) | In the cloud | What changes |
|---|---|---|---|
| Postgres + pgvector | a container on the host | Supabase (pgvector is an extension there) | `DATABASE_URL` only. Build each bank's HNSW indexes where there is enough shared and maintenance memory (the `PGOPTIONS` equivalent) or from a host that has it; nothing else in lung or the service changes. Backups: the provider's, plus the same nightly dump if the owner wants a copy outside it. |
| HTTP service | a user unit in a venv | a container host (any that runs a long-lived Python process with outbound HTTPS) | the image or venv, the bind (all interfaces inside the container, the edge in front), the health check. **It does not fit a Cloudflare Worker**: it is a Python service with compiled dependencies (a Postgres driver, an LLM-routing library, the Prospecta library), long-ish requests (~5 s) and a database pool. Cloudflare can sit in front of it (a tunnel to the container host, or a Worker that only proxies and checks the token), not replace it. |
| Secrets | the secret store, rendered into a 0600 env file | the cloud's own secret store | the same NAMES (`PROSPECTA_LUNG_MEMORY_TOKEN` for lung; the service token, `DATABASE_URL`, `OPENROUTER_API_KEY`, `PROSPECTA_ZDR_ATTESTED` for the service), injected at deploy; never in an image, a repository or a Worker script. |
| Auth and exposure | private network only, bearer token | a public edge needs TLS and the bearer (rotate it; consider a per-client token and a rate limit at the edge), or a private network/tunnel so nothing is public | lung's profile `memory_url` (https), the token; the wire, the specs and the journal are unchanged. Lung's C client verifies TLS (trust boundary H1-H5). |
| ZDR | the operator asserts it for the key | the same: a zero-retention OpenRouter key, and the cloud's own logging must not keep request bodies | the attestation is still a claim; a cloud edge that logs bodies would break a ZDR deployment, so check it before setting `PROSPECTA_ZDR_ATTESTED`. |
| Where lung runs | the build host | unchanged, or a cloud runner that can reach the URL | the URL and the token in its environment. |

Nothing in `spec/` or `impl/` changes for the cloud: the profile is data.

## 9. Purge, egress, and bank inventory

### Purge (removing retained records or banks)
- **Scratch banks over HTTP:** `delete_bank` removes an entire `lung-scratch-*` bank and its HNSW indexes; the service refuses any non-scratch bank name over HTTP (section 1).
- **Non-scratch bank or single-record purge:** deleting a real (`lung-class-*`, `lung-domain-*`, or identity) bank or purging a specific retained source (`lung:<run_id>:<part>`) is an operator action on the Postgres database (followed by checking `pg_index` for `indisvalid = false` as in section 5). There is no HTTP purge endpoint for production banks.
- **Idempotency after a purge:** because `lung:<run_id>:<part>` is the idempotent `source` key, re-running `lung-agent --recover` on a journal whose `memory.retain` / `memory.note` intents have no terminal record would re-retain them; purge after runs have reached terminal journal records (`memory.retained` / `memory.unretained`), or clear the pending intent before replaying.

### Egress (what leaves the host)
- **To the memory service:** recall tasks (`recall`), search queries (`search`), and retained notes (`retain`: the brief, the typed outcome, the report, and any `memory_retain(text)` tool notes—never raw tool output or model reasoning). Redaction (`Redactor`) runs on stored texts before `memory_retain` sends them.
- **Onward to model providers:** the memory service forwards queries and retained texts to its OpenRouter endpoints (embedder, reranker, and query writer). Where `memory_zdr` is `true`, the operator must attest zero data retention (`PROSPECTA_ZDR_ATTESTED`) and ensure no intermediate proxy or edge logs request bodies (sections 1 and 8).
- **Secrets:** the bearer token is read from the environment variable named by `memory_token_env` and sent only in the `Authorization: Bearer` header; it never enters a request body, journal record, or profile.

### Bank inventory
- **Naming convention (`spec/LungSpec/MemoryBanks.lean`):** `lung-class-<profile>` (class scope), `lung-domain-<project>` (domain scope), identity bank verbatim (e.g. an agent identity name), and `lung-scratch-*` (disposable test banks).
- **Audit:** list active banks and per-bank document counts directly from Postgres (verifying section 5.7: counts only grow outside intentional purges, and no `lung-scratch-*` bank or invalid HNSW index lingers after tests).

## 10. Not verified

That the provider reports banks and retention truthfully (claimed); behaviour under load, with a large bank, or with many clients; a real refusal of `unattested` under `memory_zdr` (tested against the stand-in only); that every deployment's token rotation and the edge limits work (nothing here has been run in a cloud).
