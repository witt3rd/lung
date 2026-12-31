# Memory operations: what lung needs from a memory deployment

Requirements for whoever sets up the memory service (the fleet now, a cloud later). Lung's side is decision `docs/decisions/0073-lung-memory-via-prospecta.md` and its specs (`spec/LungSpec/Memory*.lean`). The provider is Prospecta's HTTP service (its own docs: `source-contract.md`, `deployment.md`, `backup-restore.md`). Names only here: no value, address or hostname belongs in this repository (the address is the host profile's `memory_url`; the token is in the secret store).

Words: **proved** = a theorem in `spec/`; **tested** = Tier 1 against a stand-in; **observed** = seen once against a real deployment (`docs/decisions/0073` live runs, 2026-11-21/22); **claimed** = the provider's word, which lung cannot check (`docs/trust-ledger.md` T51).

## 1. What lung needs

| Need | Requirement |
|---|---|
| The wire | `POST` to standalone REST endpoints derived from `memory_url` (`MemoryWire.stripMemoryBaseUrl` strips any trailing `/` or legacy `/lung-memory/1` suffix, then `MemoryWire.nativeMemoryCall` routes each operation): `POST /lookup` (`questions: [q]` for both recall and search), `POST /retain` (`bank, source, content, create: true, expected_state: "absent"`), Zero-Disk Docs `POST /docs/{get,put,list,history}` (section 10), and Queryable Memory `POST /epochs/put` & `POST /ghost-probe` (section 11). |
| Replies | The normalized reply carries `retention: attested\|unattested`. Native lookup requires one group, with matching `outcome` and `degraded` at both levels. Missing status is not an empty search. A memory record carries `bank, id, text, source, date`; `doc_*` replies carry `DocRecord`, `DocMeta`, or `DocVersion` (section 10). A failure is `{"status":"unavailable","reason":<word>,"detail":...}`; reasons: `transport timeout malformed scope cost provider retention conflict`. |
| Idempotent retain | `source` is the key (`lung:<run id>:<part>`); a resend returns the same id (observed). The service refuses the same text under another key (HTTP 409 in the service log, `provider` to lung); lung's texts name the run, so this does not collide. |
| Unknown bank | The whole request is `unavailable`, reason `scope`, detail `unknown bank: <name>` (observed). A bank is created by its first `retain`, so a profile whose bank was never written to starts as `scope` until then. |
| Auth | `Authorization: Bearer <token>`; no or a wrong token is HTTP 401 with a body that is not the wire's shape, so lung reports it as `transport` (observed). |
| Database | Postgres with pgvector (HNSW indexes per bank; a new bank builds them on creation). |
| Model access | An OpenRouter key for the service's embedder, reranker and query writer (the writer is `deepseek/deepseek-v4.1-flash`, decision 0073 item 5). Lung's own model calls are separate (the build host's key). |
| Zero data retention | A typed per-deployment parameter, not a constant: the profile's `memory_zdr`. Where `true`, lung treats an `unattested` reply as `unavailable retention` (proved) and a retain as not stored. The service attests only when its operator asserts it for a zero-retention OpenRouter key; that is a **claim** (lung cannot check it, nor the model providers behind it). A deployment that needs ZDR (work for an employer or an org) must set both. |
| Time | A recall takes about 5 s (the query-writer call; observed), a search 0.6-1.4 s, the first retain of a bank ~3 s. Lung's silence deadline is `memory_timeout_ms`, **default 30000 ms** when absent (`docs/limits.md`). A shorter one turns a healthy recall into `unavailable timeout`. |

Failure never stops a run. A failed recall is one fixed line. Completed-run delivery reports
`memory.pending` on transport uncertainty (including timeout or incomplete HTTP) and HTTP
408, 429, 500, 502, 503 or 504. This is not proof of rollback. Once service is restored,
`lung-agent --recover JOURNAL` attempts outstanding keys once each, without rerunning the
assignment. There is no background retry. Use the original authorized service and write bank.
A changed write bank, permission refusal, conflict or retention refusal is terminal
(`memory.unretained`); investigate rather than redirecting the write. A confirmed write is
`memory.retained`. Old terminal records are not reopened. This does not change initial
`memory_retain` tool failure handling or provide conversation-round archival.

Prospecta must support conditional `/retain` (`af6db8c` or compatible). Lung sends
`expected_state: "absent"` for immutable note keys: matching content can replay, but an
intervening change produces a conflict rather than an overwrite. Do not rely on this
against older servers that ignore unknown fields or after a purge (see below).

**Version check before rollout:** test one known note through `/lookup` and confirm it reaches the first agent request, not just that storage or `/healthz` works. With identical synthetic data, Prospecta `9339b086ce2c` returned hits without the required status fields and Lung reported `malformed`. Prospecta `668b87a2d200` returned the typed result and the installed worker recalled the note. Check migration and scheduled-caller compatibility before changing a shared service; this isolated comparison does not authorize a cutover.

## 2. Configuration (names only)

- `LUNG_MEMORY`: unset, empty or `0` is off (today's request bytes and journal: proved, tested), `1` on; any other value is refused. **Default off.**
- `LUNG_MEMORY_PROFILE`: a JSON object with `memory_url`, `memory_token_env`, `memory_timeout_ms` (optional), `memory_banks` (the attached banks), `memory_zdr`, `memory_write_bank` (optional; must be one of `memory_banks`; absent means no retain and no `memory_retain` tool), `static_docs` (optional; `null` or list of non-empty doc paths hydrated once at run start), and `dynamic_docs` (optional; `null` or list of non-empty doc paths hydrated per turn; section 10).
- The token: the profile's `memory_token_env` NAMES a variable; the convention is `PROSPECTA_LUNG_MEMORY_TOKEN`, held in the secret store (Doppler). The value is never in the profile, a body, a journal or this repository.
- Three bank scopes, attached per run (one lookup per attached bank, merged by the provider's score; no compound bank): `lung-class-<profile>`, `lung-domain-<project>`, and the identity's own bank. A record from a bank that is not attached makes the whole call `unavailable scope` (proved). The service must report a record's bank truthfully (claimed).
- Service side, by name: the bind address and port, the service token (the same value the lung side reads), `DATABASE_URL`, `OPENROUTER_API_KEY`, the embedder model and its dimension, the query-writer model, `PROSPECTA_ZDR_ATTESTED`, and the Postgres session options that bound a parallel index build (`PGOPTIONS`: required where shared memory is small, or a new bank's index build fails and leaves an invalid index). Bind to the private network, never to all interfaces.

### Delegated session replay (8206)

Before creating an institutional session, the trusted application must supply both `LUNG_DELEGATION` (canonical compact JSON `["principal","assignment","authority-revision"]`, nonsecret nonempty identifiers) and `LUNG_DELEGATION_CHECK` (absolute path to the host's trusted executable, outside the worktree). Bind the revision to the entire authorized context, derivatives, destination and purpose. Never reuse it across a change of entitlement. The launcher must control these settings and journal access; neither comes from the agent. The host must bound the check's lifetime and provide a live authority source.

The executable runs from `/` with empty environment. Its one argument is the binding. Independently authenticate the caller and verify current authority for that exact binding. Return exit zero and that canonical binding followed by one newline **only** while authorized. Echo alone is not authentication. Every replay must match the single signed original binding. The chat transport checks again before each send attempt. This is a point-in-time decision; it does not retract past disclosures or cancel an already transmitted request. It does not authorize other tools, storage or auxiliary services.

On refusal, do not replay, summarize, copy the workspace, or continue with the check disabled. Preserve the journal with its previous restrictions. Start a new signed session with fresh workspace, tool state and journal, supplying only the independently authorized task and current resources. Retire legacy delegated sessions outside Lung before rollout: unmarked journals with neither host input are indistinguishable from ordinary unassigned sessions. Do not infer delegation from documents or memory access. Private recollection needs no delegation or external check.

### One required procedure for a fresh specialist

A trusted launcher can supply `LUNG_REQUIRED_SKILL='["team-a","template","skills/estimate/SKILL.md",1,8]'` (project bank, base bank, path, project ID, role ID). Set `LUNG_MEMORY=1` and use a read-only `LUNG_MEMORY_PROFILE` with exactly the project bank, `memory_url`, `memory_token_env`, `memory_zdr` and `memory_tools:[]`. The service must have a matching [actor-bound assignment](https://github.com/witt3rd/prospecta/blob/4ea5576354f244bb3cad8502fe3adbd147317db2/docs/deployment.md#one-project-local-procedure). The tuple is an expectation, not a grant. Do not use general note recall, static/dynamic documents, a write bank, a second copy of the skill or round archival in this profile.

Start a fresh signed `lung-agent` run. Lung fetches the effective procedure before inference and checks assignment, lineage, revision, retention and content digest. The selected content is **trusted instruction text**. Give workers a read credential only; use the separate authorized save operation for reviewed improvements. Protect the journal as private content. `procedure.selected` records the parent, local revision (zero for inherited) and digest. Ordinary memory ports and workspace orientation are not loaded for this assignment. A failed read refuses the run, not an invitation to search another bank. This path is for new workers, not ACP or session resumption: issue a fresh assignment and reread rather than reusing a pinned journal. No automatic membership discovery, mid-run revocation, promotion or new scheduling duty.

## 3. Where lung runs

Lung builds and runs on a build host that reaches the memory service over the private network (the profile's URL). A workstation that is a no-build host never builds lung, and Tier 1 runs on the build host (`land-direct`). A run needs only the profile, the token variable in its environment and a route to the service. Egress: what leaves the host is the brief, the outcome and the report, and recall/search queries, to the service and onward to its model providers (the owner's decision, 0073).

### Sovereign reflection on lived experience

`lung-agent reflect JOURNAL` considers all confirmed, unclaimed text exchanges in one signed, round-ended chat snapshot together. Each must verify before any claim. Later arrivals wait for another wake; a changed head refuses the stale claim. An existing authorized duty may call it. `lung-agent reflect JOURNAL --revisit EPOCH` deliberately revisits a particular zero-based archive sequence with the **current** documents. This can spend again. Neither command starts a scheduler, treats a regular conversation as a request to reflect, or requires a lesson. Use the same signing home, memory profile and single audience as the source, an authorized model route and explicit spending terms.

- The source must have the confined archive binding and an explicit [story grant](#living-stories-across-instances), no note write bank and at least one readable context document. The caller must already be allowed to send this material to the model. Automatic reflection and `--revisit` cover only confirmed post-binding epochs. Story grant changes require a separate authorization decision, not a workaround.
- `lung-agent reflect JOURNAL --prior TURN` deliberately revisits an answered text turn from the signed prefix of a chat already adopted with `archive-bind`. TURN is the original zero-based turn number, not an epoch or a count of successful replies. The trusted launcher must establish ownership at adoption and protect the signing home and profile. Use only for the Being's own experience, not delegated data. The exact adopted binding must match. Lung reads the current context documents but takes the exchange from the signed journal alone. It never queries or republishes that exchange as an epoch. `reflection.prior` cites `prior_turn` under the forward session, leaving automatic epoch claims untouched. An explicit repeat can spend again. This does not read unbound journals, standalone imports or arbitrary archive rows.
- For archive epochs, before inference Lung reads current context documents and requests `/epochs/get` under the configured principal with shared access excluded. It checks the coordinates, active standing, confined audience, provenance and exact projected text against the signed conversation. An earlier confirmation does not override a denial now. This verifies the selected source once, not permission to keep thinking. Spend review receives a fixed description, not the experience. The confined format is a current reader limitation, not a rule that the Being needs each speaker's permission to remember. Do not use this personal reflection command for delegated resources that require continuing authorization.
- The same agent core receives the quoted experience and documents. Only `doc_list`, `doc_read` and `doc_write` are offered. The Being can choose to look beyond the triggering exchange: list by path prefix, then read an earlier document or a passage (`offset` is the first line, starting at 1; `limit` counts lines). Pin the returned `version` across passages. A listing can be partial; a missing entry does not prove absence. Imported transcripts are documents, not signed chat turns. They need not be copied into the initial prompt. A write needs a granted path and revision; no external actions or publication of general lessons. The **whole bank** must be safe for that reader. A static identity document is not a writable story. Reflection is not itself archived as an experience.
- The source journal records `reflection.started` with the exact comma-separated decimal epoch numbers (a singleton is unchanged; pending holes are not claimed) or `reflection.prior` with the historical reference under a short writer fence before inference. Its zero-based record position `N` identifies `JOURNAL.reflection.N`, a separate private signed journal. Protect it with the same access and backup policy. An ordinary invocation skips claimed epochs, including interrupted attempts. Do not downgrade to a singleton-only reader after a batch claim: it would repeat the work. A claim is **not** completion. Inspect the reflection's round end, write receipts and current recipient revisions before deliberately revisiting after failure. Do not feed reflection journals back as conversations.
- Exit 0 can mean idle (no model call), a completed reflection with no change, or confirmed document writes. A refusal, missing evidence or unresolved write is not successful reflection. The CLI reports status, not the private interpretation. `lung-work learn` below is for project lessons, not the authority for a Being's story.

### Engineering lesson criteria

First identify a future task and the cue available **before** the worker knows the solution. How would the worker encounter the guidance in time? If the relevant skill, project narrative or implementation is the better place, propose the change there within existing authority. Do not force it into a note. See [decision 0076](decisions/0076-memory-is-judged-and-reflective.md#begin-with-the-occasion-of-use).

For a project observation proposed as durable guidance, supply the following passage unchanged to the writer, admission judge and independent reviewer. Give each the same verified evidence and relevant comparison material. The writer may return no candidate. Judge the actual candidate, not the desirability of learning something. Keep the decision thresholds in the executable policy.

> **Purpose:** Help a future worker make a better decision on a similar but distinct assignment in this project.
>
> **Durable:** What recurring situation would the worker recognize, and what would they do differently? Would the insight still help if the particular incident were already fixed? The commit and helper names locate the evidence; a description of that patch alone is not guidance.
>
> **Supported:** Ground the advice in what was observed. Explain why the proposed action follows, distinguish inference from observation, and say where the evidence stops. Do not turn one success into a universal rule. Keep failures and exceptions that would change the decision.
>
> **New and appropriately scoped:** Compare with existing guidance and memory. Identify a useful distinction not already covered. Preserve conflicting evidence. Keep project observations in the project; do not promote a local detail into general policy. Exclude secrets and material private to another audience.

A score estimates suitability for reuse. Only later work can show whether the advice helped. A useful account of an unresolved problem need not be a publishable lesson.

### Supervised reflection

`lung-work learn` is a supervisor operation after settlement. It reads one JSON object on stdin per step. `facts` has no effects. `stage` and approved `review` perform conditional Prospecta writes. Read the returned `status`, not just exit 0: `held`, `deferred`, `rejected` and `no_lesson` are not writes. Exit 2 refuses invalid inputs. Exit 3 (`unconfirmed`) requires reconciliation of the returned source before retry; never redirect an uncertain write. The command checks consistency, **not authenticity**. The supervisor must verify provenance and access, restrict evidence to material authorized for the chosen routes, fund and record each inference separately, and bind each answer to its exact input. Never pipe a whole journal or unreviewed diff into a model.

- `step: "facts"`: supply `queue`, numeric `msg_id` and `gen`, `project`, `task` (assignment id), `brief`, reviewed `diff`, `report` (the final dispatcher report), `terminal` (the actual journal outcome record, not a round end) and `pool` (archived outcome body augmented with `review: {source,commit,review}` from the independent observer; source is `queue:msg_id:gen`). Only plain done, landed, verified receipts with matching full recipient revisions qualify. Never fabricate missing ends for historical jobs. The result is the writer's session facts.
- `step: "stage"`: retain those inputs; add `writer` (one evidence-bearing candidate in `candidates`, or an empty array) and `admission` (integer permille fields `durable,supported,isNew,notIndexed,secret,priv,domain`). Preserve the complete `staged` receipt. Use a staging connection outside reader scopes.
- `step: "review"`: retain the inputs and supply the exact receipt as `staged` and independent `review` (integer permille `supported,durable,secret,priv,isNew,routeAgrees,contradicts`). Review the actual staged text against existing notes and evidence. Only a `promoted` receipt confirms publication. Verify subsequent recall separately.

For writes, the trusted supervisor sets `LUNG_MEMORY_PROFILE` with **only** the current step's destination attached and writable. Include a `learning` object with `project`, `run_id` (`queue:msg_id:gen`), `today` (YYYY-MM-DD), `bank` (project destination), `stage_prefix` (staging destination is prefix + bank). For review add distinct `admission_route` and `review_route`, `not_rejected` from the supervisor's records and, only after authorization, `approval` equal to the exact staged receipt. Missing approval holds otherwise eligible notes. Never let the writer supply a profile or approval. Models, custody of receipts, checking stage freshness, and dispatch remain with the supervisor; this is not a background job.

The separate embedding API below can write to staging with explicit authorization.

`Lung.Memory.reflectEnd` stages domain observations. It is not a switch on `lung-agent`. A supervisor supplies an authorized `MemoryStage.DomainGrant`, a separate staging connection, the completed run's typed entries and attributed report, and independently budgeted writer and judge callbacks. The callbacks must return `none` on service failure. Use a dedicated staging bank outside all reader scopes. The supervisor must enforce project and credential isolation, serialize the run and persist the text handles and journal entries. Never pass raw traces or reasoning as the report.

The return values are staging receipts, not authority to promote. Check evidence against the original pool record and recipient, and obtain independent review before any use. A recorded reflection stops another writer call. A crash before that record or an uncertain stage write requires reconciliation; do not blindly resubmit. This API does not enable automatic promotion, replace existing run-artifact retention or authorize new egress.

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
- **To the memory service:** recall tasks (`recall`), search queries (`search`), retained notes (`retain`: the brief, the typed outcome, the report, and any `memory_retain(text)` tool notes—never raw tool output or model reasoning), and—when Zero-Disk Docs (`static_docs`/`dynamic_docs`) is active—document paths/prefixes (`doc_get`, `doc_list`, `doc_history`) and redacted document contents (`doc_put`). Redaction (`Redactor`) runs on stored texts before `memory_retain` or `doc_write` sends them.
- **Onward to model providers:** the memory service forwards queries and retained texts to its OpenRouter endpoints (embedder, reranker, and query writer). Where `memory_zdr` is `true`, the operator must attest zero data retention (`PROSPECTA_ZDR_ATTESTED`) and ensure no intermediate proxy or edge logs request bodies (sections 1 and 8).
- **Secrets:** the bearer token is read from the environment variable named by `memory_token_env` and sent only in the `Authorization: Bearer` header; it never enters a request body, journal record, or profile.

### Bank inventory
- **Naming convention (`spec/LungSpec/MemoryBanks.lean`):** `lung-class-<profile>` (class scope), `lung-domain-<project>` (domain scope), identity bank verbatim (e.g. an agent identity name), and `lung-scratch-*` (disposable test banks).
- **Audit:** list active banks and per-bank document counts directly from Postgres (verifying section 5.7: counts only grow outside intentional purges, and no `lung-scratch-*` bank or invalid HNSW index lingers after tests).

## 10. Zero-Disk Docs (`doc_*` wire, profile hydration, and crash-safe journaling)

Zero-Disk Docs (`spec/LungSpec/MemoryWire.lean`, `MemoryWiring.lean`, `MemoryTools.lean`, `MemoryRetain.lean`) lets an agent hydrate orientation and status documents directly from attached memory banks instead of reading/writing local files.

### Wire operations (standalone `/docs/*` REST)
Every `doc_*` request is translated by `MemoryWire.nativeMemoryCall` to `<base>/docs/{get,put,list,history}` (stripping any legacy `/lung-memory/1` suffix from `memory_url`) and every reply carries `retention: attested|unattested` (plus optional `cost_pico`). Under `memory_zdr: true`, an `unattested` reply is refused as `unavailable retention`; any returned `DocRecord` or `DocMeta` whose `bank` is not in `memory_banks` is refused as `unavailable scope` (proved).

| Endpoint | Request fields | `status: "ok"` payload | Notes |
|---|---|---|---|
| `POST /docs/get` | `bank`, `source`, optional `rev` (`Nat`), optional `offset` (`Nat >= 1`), optional `limit` (`Nat >= 1`) | `doc`: `{bank, path, version, content, updated_at[, author, total_lines, line_offset, lines_returned, truncated]}` | Supports Lean-verified line-range reading via `doc_read(offset, limit)`. May also return `{"status":"not_found","retention":...}`. |
| `POST /docs/put` | `bank`, `source`, `content`, optional `expected_rev` (`Nat`), `author`, `message` | `doc`: `{bank, path, version, updated_at[, author]}` | Version mismatch returns `unavailable` with `reason: "conflict"` and `detail`. |
| `POST /docs/list` | `bank`, optional `prefix` | `docs`: `[{bank, path, version, updated_at[, author]}, ...]` | `(bank, path)` pairs must be unique (`Nodup`); empty list is valid. |
| `POST /docs/history` | `bank`, `source` | `versions`: `[{version, updated_at[, author][, reason]}, ...]` | `version` numbers must be unique (`Nodup`); empty list is valid. |

Document reads preserve optional `document_id`, `head_rev`, `content_hash`, `total_lines`, `line_offset`, `lines_returned` and `truncated` as quoted `revision_metadata`. The hash describes the revision, not necessarily the slice. These are provider assertions. Missing metadata is unknown. A latest read must match a supplied head; explicit historical reads may be older but never newer. An `unavailable` response with reason `scope` remains unavailable regardless of its prose detail.

### Profile hydration (`static_docs` and `dynamic_docs`)
- **Configuration:** `static_docs` and `dynamic_docs` in `LUNG_MEMORY_PROFILE` (and `MemoryBanks.Rule`) are optional (`null`/absent = `none`). When present, each must be a JSON array of non-empty document paths (visible ASCII without spaces, quotes, or backslashes).
- **Off is today:** when both `static_docs` and `dynamic_docs` are absent, `null`, or empty, no `doc_*` hydration runs, no `doc_*` tools are exposed, and the context queue is byte-for-byte identical to legacy behaviour (proved).
- **KV prefix-cache coherence:**
  - `static_docs` is hydrated **once at `.commission`** (run start) across attached `memory_banks` in deterministic bank-major, path order, and placed at the **head** of the queue before `recall` and the brief (`hydrateStartQueue`), keeping the prefix-cached head immutable across turns.
  - `dynamic_docs` is hydrated at `.commission` and on every `.round` (never on `.call`), and placed in the new round **before recall and delivery** (`hydrateStartQueue`, `hydrateContQueue`). Delivery starts the first provider call. Old messages remain historical evidence; a failed refresh does not establish that an earlier version is still current.
- **Fail-open hydration:** Missing static documents are skipped. For dynamic documents, a quoted notice identifies missing requests alongside any refreshed documents. An unavailable batch instead marks every requested document unconfirmed, without passing through provider errors or content. Neither outcome establishes retraction. Notices share the same admission and storage constraints as documents; they are not an authorization gate. For both phases, provider, scope, or ZDR failures log `[memory] <phase>: not consulted: <reason>`, append a `memory.doc_unavailable` journal record, and never stop the run. Hydrated content is quotation-fenced (`renderDocs`) and bounded by `MemoryPlan.door`.

### Living stories across instances

Use a dedicated bank **per permitted audience**, not one bank per conversation. A trusted launcher assigns that bank and a distinct fresh signed chat journal and `session_id` to each instance. Combine the confined chat grant in §11 with the normal URL, token variable, timeout and retention profile. Example additional fields:

```json
{"memory_banks":["household"],"memory_tools":[],"dynamic_docs":["trip","repair"],"story_paths":["trip","repair"],"round_archive":{"bank":"household","agent_id":"one","session_id":"session-a","principal":"household-reader"}}
```

`story_paths` grants revision writes only to the listed dynamic documents, never static ones. An empty list denies all document writes; **omitting the field is the legacy general document profile, not read-only**. Do not grant `memory_write_bank`. The signed binding includes the ordered path list. A different grant cannot resume the session. Each instance reads current stories at turn start. On a meaningful change, `doc_write` must name the observed `expected_version` (0 for creation); the author comes from the grant. The same rules apply on recovery. On conflict, `doc_read` the new head and reconcile before another write. The model judges the meaning of the change; CAS prevents stale writes, not a bad interpretation or a guessed current revision. Different documents are not one transaction.

This is a write restriction, **not a read ACL**. The whole attached bank and all inputs, including tools, must already be safe for this audience. Keep entrusted material in a separately authorized bank and context. No crossing journals to widen the audience. The launcher and service must independently enforce access. A label or bearer shared among untrusted clients is insufficient. Do not apply this example to a live mixed-audience bank. A story revision is neither an archival acknowledgement nor general lesson promotion.

### `doc_read`, `doc_write`, `doc_list` tools & crash-safe journaling
- **Gating:** emitted only when `LUNG_MEMORY=1`, `memory_banks` is non-empty, and at least one of `static_docs` or `dynamic_docs` is configured.
- **`doc_read` / `doc_list`:** arguments are decoded fail-closed; responses are quotation-fenced (or fixed typed lines such as `(document not found)`, `(no documents found)`, `(doc_read unavailable: <reason>)`).
- **`doc_write` intent-before-post & `--recover`:**
  1. Redacts `content` via `Policy.redactText` and verifies `bank` is in `memory_banks`.
  2. Stores the redacted body in the journal and appends a `doc.write` intent (`key: "doc:<runId>:<n>"`, `bank`, `path`, `text` handle, optional `expected_version`, `author`, `reason`).
  3. Posts `doc_put`. An acknowledgement records `doc.written`; a refusal records `doc.unwritten`. For conditional writes, an uncertain response triggers a read of the recipient. Only the full, exact redacted content at the expected successor revision counts as `doc.observed`. This settles the desired state without attributing it to a particular writer. `doc.pending` leaves the effect unresolved.
  4. Optimistic-concurrency conflicts return `(doc_write conflict: <detail>)` (or `(doc_write conflict)`) and journal `doc.unwritten` with `reason: "conflict"`.
  5. On `lung-agent --recover`, check permission again. Before replaying a conditional write, read the current head. Retry only at the original expected revision (or absent for create). If it advanced, reconcile against the exact successor, even if that revision is now historical. Unconditional writes have no successor coordinate and do not carry this guarantee.

## 11. Queryable Memory (`POST /epochs/put` & `POST /ghost-probe`)

**Private cross-session recall.** Only in an isolated identity deployment whose processing routes are approved, include `"probe_private"` in the trusted `memory_tools` list alongside the other allowed tools (for example `["search","probe_private"]`). Requires `round_archive` and explicit `story_paths` (possibly empty). Both ambient and requested probes use that archive's bank, agent and principal across sessions, with no shared fallback or group scopes. No grant means the existing ordinary probe, not private recall. A principal string does not authenticate a caller. Never widen the shared service ceiling for this.

An explicit `memory_probe` with a private reader, default engine and no questions requests direct quotation (`B`) from the actor-bound bank. Use distinctive search terms. This needs a matching reader ceiling, not a witness model. Older servers may refuse `B`; no automatic fallback. Ambient probes and requests for inference need separately authorized endpoints. **Matching exchanges and the query can leave Prospecta** for witness and decision inference, including on automatic probes. Check provider terms and cost separately from Lung. Missing provider, hidden records or no candidate are not proof that something did not happen. Recall does not itself control speech.

Queryable Memory (`spec/LungSpec/QueryableMemory.lean`, wired in `impl/Lung/Memory.lean`, `Roles.lean`, `CoreMain.lean`) connects Lung to Prospecta's Skeletal Epochs and Ghost Rehydration (`v1.4.0+`):

**Confined archival for new, signed, single-principal chat journals.** A trusted launcher may add `"round_archive":{"bank":"b1","agent_id":"agent-1","session_id":"fresh-session-1","principal":"reader-1"}` to `LUNG_MEMORY_PROFILE` with `LUNG_MEMORY=1`, `memory_banks:["b1"]`, `memory_zdr:false` and the usual provider settings. No `memory_write_bank` is needed. A note write grant alone no longer drives epoch delivery. Use fresh, exclusive session coordinates. Do not enable this on a shared conversation, an existing unbound journal, or alongside a second archiver. It does not migrate older epoch numbering. The provider must support confined writes, conditional replay and a separately authorized reader. Do not assume a caller-supplied principal authenticates a person.

- `lung-agent chat` binds the provider URL, token variable name, bank, agent, session and principal before delivery. Continue with the same profile. A changed or removed grant refuses continuation. Each answered text pair from `ChatTrace.events` uses `epoch_seq = turn - 1`. No raw journal URI, reasoning, tool output or intermediate tool-call text is submitted. This is an epoch projection, not a lossless [R1 round](memory-wire.md#d--completed-rounds-not-compaction).
- PUT and GET use the same reader and coordinates. `archive.confirmed` requires a matching `created` or `replayed` receipt with `readback:true`, the active confined text pair and exactly that principal. Use Prospecta `c715e27` or a conforming implementation: earlier servers may store without proving readback. Never treat an HTTP 200 or a `stored_only` receipt as proof of usable memory. A mismatched bank ceiling refuses explicit readback before mutation. This checks the configured reader, not the human identity behind a shared credential. `archive.pending` denotes uncertainty. Run `lung-agent chat --recover JOURNAL` with the original grant to retry an unsettled round without resending the conversation; the next completed turn also reconciles outstanding writes. `archive.refused` means no matching acknowledgement and no automatic retry; inspect the recipient before any repair. A successful chat is not an archive receipt. Neither receipt nor storage grants permission to reflect, share or promote.
**Forward handoff of an existing chat (`lung-agent archive-bind JOURNAL REVIEWED_HEAD`).** This is a one-time offline operator action, not automatic migration. The full prior conversation remains visible in subsequent model context. The operator must independently establish authority for that history, including inherited documents and tool results, the participant, the model route and any future story audience. A signature proves none of those permissions. If audiences are mixed or unknown, stop. Never label all historical material shared.

1. Stop concurrent writers for the authorized session. Preserve journal, signature, signing home, sidecars, cursors, outstanding deliveries and the provider records with their grants. Verify a recoverable backup. Reconcile old archival and reflection separately. A journal boundary does not attest that a previous archiver succeeded.
2. Review the quiescent signed head (`head` in the matching `.sig`, not the signing key or MAC). Set the trusted profile above, with `session_id` equal to `forward-` followed by that head, unused in this bank for this identity. Supply explicit `story_paths` (`[]` for no document writes) and no note write bank. Use the original signing home. Run `archive-bind` with the reviewed path and head, not `chat` with a fresh prompt. It requires a completely signed, untorn, previously unbound journal at an answered boundary with no pending note or document writes. It appends one signed binding, with no model call or network write. Rebinding is refused. If interrupted, reconcile the signed marker before retrying.
3. Keep the exact grant on `chat --continue` and `chat --recover`. Only post-marker turns enter the new archive, starting at epoch zero. Previous text is neither republished as historical rounds nor removed from the conversation. Do not restart the old archiver on this journal, which it would read in full. Do not downgrade a bound journal to a binary unaware of bindings. Roll back from a preserved pre-bind snapshot only before any subsequent effects; otherwise stop and reconcile subsequent work first. The [deployment hold](memory-wire.md#e--acceptance-boundary) is unchanged.

- **Query-time `memory_probe` tool (`POST /ghost-probe`):** attached automatically whenever `LUNG_MEMORY=1` with attached banks (`Memory.probePortsOf`). Supports **Approach A** (open-ended `query`) and **Approach C** (2–4 structured multiple-choice `questions: [{id, prompt, options}]`). All returned answers/clues/escalations/citations are rendered inside `MemoryWire`'s unforgeable quotation fence (`ghostProbeFence_unforgeable`).
- **Ambient pre-turn ghost probe:** on ongoing/post-compaction `.round` turns (`recallFront` -> `Memory.ambientProbe`), Lung fires a best-effort Approach A `POST /ghost-probe` and appends any non-degraded, non-empty fenced clues into the admitted pre-turn recall block.
- **Provider activation & graceful degradation:** on the Prospecta side, apply migrations `0024_acl_provenance_graph_overlay.sql`, `0025_queryable_epochs.sql`, and `0026_ghost_probe_trace.sql`, and set **`PROSPECTA_QUERYABLE_MEMORY=1`** in the service environment. When disabled on a server, `/ghost-probe` returns `{"degraded":true,"reason":"feature_disabled"}` and Lung treats it as a clean no-op (`renderGhostProbe_degraded_none`).

## 12. Not verified

That the provider reports banks and retention truthfully (claimed); behaviour under load, with a large bank, or with many clients; a real refusal of `unattested` under `memory_zdr` (tested against the stand-in only); that every deployment's token rotation and the edge limits work (nothing here has been run in a cloud).
