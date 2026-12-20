# lung

[Product roadmap: current priorities, evidence and completion criteria](ROADMAP.md)

**A formally verified autonomous software factory — powered by a verified bare-metal (VBM) agent harness and application framework.**

`lung` turns a repository into a self-building software factory: Scope DAGs → OKR Ladders → Initiatives → Work Units → Cases, planned by autonomous stewards, executed across elastic cloud or LAN worker fleets, self-healed on mechanical failures, and landed straight to `main` with zero human code review.

Underneath the factory is a **Lean 4 → C23/WASM verified bare-metal (VBM) agent harness**: the agent loop, context economy, tool dispatch, hash-chained journals, capacity algebra, scheduling, and multi-agent coordination are all **machine-checked in Lean 4** and compiled to standalone native binaries.

As an **opinionated application framework** (`docs/decisions/0083-lung-app-framework.md`), every application built on `lung` inherits the entire factory — elastic cloud workers, zero-secret credential brokerage, a shared Svelte 5 oversight & product UI (`@lung/ui`), unified interactive chat, Postgres + ClickHouse observability, and native Telegram gateways — out of the box.

Licensed under **Apache License 2.0** (`LICENSE`, `NOTICE`). Built and maintained by autonomous agents under high-velocity trunk-based development.

---

## Why lung

- **Verified by construction, not by hope.** Every executable decision is a pure Lean 4 function with machine-checked theorems (`spec/LungSpec/`), bound to thin I/O ports (`impl/Lung/`) and a minimal, audited C23 HTTP/TLS substrate (`substrate/http.c`). No `sorry`, no `admit`, no unproved axioms, zero heuristics on prose.
- **Code decides; models judge.** Deterministic policy (budget gates, file-key disjointness, finish-first + breadth-first round-robin scheduling, circuit breakers, capacity caps, authz) lives in proved Lean code. Judgment (planning, coding, semantic review, natural-language answers) belongs to LLMs and decision models behind typed ports, failing closed.
- **One agent core.** Every agent is an ephemeral instance with the full capability set (context economy, parallel tools, durable HMAC-signed journals, crash recovery, steering, quotas). Roles are data profiles, never special-cased code paths (`docs/decisions/0028-agent-identity-and-memory.md`).
- **Context is golden.** Prompt-cache-coherent append-only requests, bounded tool-result admission with out-of-line pointer storage (`recall`), and zero arbitrary token/round/truncation caps (`docs/limits.md`).
- **Self-building applications.** Applications built on `lung` share one verified control plane: Scope DAGs → OKR Ladders → Initiatives → Work Units → Cases, with autonomous stewards that plan waves, self-heal mechanical blocks, escalate only true owner decisions (7-part Asks), and land verified commits straight to `main`.

---

## Composable agent teams (in development)

> “Here’s the roadmap. Have two specialists investigate the first item independently and bring me their findings. Stay on the LAN. Don’t change any files.”

We're building Lung so you can make that request in an ordinary conversation without first translating it into OKRs and work units. The agent coordinating the work — the **Captain** — will select specialist profiles, assign work, reconcile conflicting evidence and bring decisions back to you. You'll be able to keep chatting, inspect progress or redirect a specialist while the work proceeds.

The software factory is one way to organize the team. The same agent core should also support a single second opinion, parallel investigations, a review pipeline or a sustained project. **What counts as success depends on what you asked for:** an investigation can return a finding with sources and uncertainties; a code change still needs a candidate and independent acceptance.

Multiple Captains in Pi, Agy or Lung should share LAN compute and elastic cloud capacity. **Specialists must use the bound project's budget, models, providers and credentials.** A shared fleet ceiling can restrict a project, never fund it by default. Lung governs project work, not your personal Pi or Agy bill. Opening another conversation must not multiply the owner's budget or turn a LAN-only request into paid cloud work. See the [project execution contract](docs/composable-engagements/ROADMAP.md#project-execution-contract) for the enforcement work still required.

**Demonstrated so far:** native chat can [delegate a preauthorized investigation](pool/README.md#delegate-a-preauthorized-investigation-0064) to the existing PostgreSQL pool and [read its finding](pool/README.md#attach-a-finding-to-a-lung-conversation). In an isolated test with scripted model replies, a second turn saw pending work and a third retrieved the reviewer's evidence. A [native one-shot supervisor](pool/README.md#supervise-one-finding-0065) claimed the work, launched the reviewer and returned its finding. The test provisioned the assignment, launch grant and model adapter. A separate [project isolation test](pool/README.md#project-bound-finding-routes-0067) runs two reviewers on one host with distinct models, mock endpoints, synthetic credentials and project balances under a shared ceiling. OpenRouter findings now require a [dedicated project broker](pool/README.md#dedicated-finding-broker). Its tests use synthetic accounts, not live credentials. Uncertain attempts retain their reservation until an independent meter confirms the final charge. Native chat rechecks findings before replay. A trusted supervisor can [list candidate reviewer profiles](pool/README.md#discover-project-reviewers-0068) for an explicitly enrolled Lung chat. The roster grants no authority to start work. The supervisor can [prepare selected source from a pinned commit](pool/README.md#prepare-selected-source-for-a-finding) without giving a reviewer the checkout. It can [request a finding](pool/README.md#request-a-finding-from-an-enrolled-chat-0074) and, after independent approval, create and submit the assignment in one transaction. This does not authorize a launch. The Captain can [list investigations and cancel a submitted request](pool/README.md#monitor-and-cancel-investigations-0076) without general queue access. An [offline rehearsal](pool/README.md#offline-investigation-rehearsal-l36) combines these steps using committed Lung sources, a loopback TLS broker and scripted reviewer replies. Fleet scheduling of reviewers, background delivery and shared resource admission across concurrent Captains are still in progress. See the [Composable Engagements roadmap](docs/composable-engagements/ROADMAP.md) for the implementation order and acceptance tests.

---

## Independent task acceptance

**Implemented on `main`; not included in `v0.2.0`.** A worker can propose a change, but it cannot certify its own success. For example, an importer might produce the right number of rows but attach them to the wrong IDs. The owner’s evaluator can check those associations against private examples.

For tasks that require acceptance, the existing orchestrator runs the evaluator after validation and before push. Rejection sends the work back for repair. A missing or invalid verdict stops the run. A pass authorizes one push of the checked commit against its validated base. If the base moves, validation and acceptance must run again.

The operator supplies the evaluator and sandbox. No separate publication service is needed. See [setup and trust boundaries](pool/README.md#independent-task-acceptance) and [what the framework tests demonstrated](ROADMAP.md#a-independent-task-acceptance-and-publication).

## What ships in the box

### 1. Verified Bare-Metal Binaries (`spec/` + `impl/` + `substrate/`)
Built from Lean 4.37.0 + C23 static OpenSSL into standalone native executables:
- **`lung-agent`** — the verified single-core agent runtime (OpenRouter & GitHub Copilot providers with `LUNG_PI_AUTH` import, streaming, parallel tool calling, **multimodal image input** via `--image <path>`, ACP `ContentBlock.image`, and mid-turn `guest.py` `read_image()` with out-of-line `<journal>.media/` sidecars and byte-identical text-only turns, safe `--message-file <path|->` prompt delivery, `LUNG_MODALITIES`, hash-chained journal + redacted reasoning log, crash recovery, steering, provider failover, Direct-ACP v1 stdio server `--acp [--continue JOURNAL]` with declarative `ToolPermissions` & `WorkArtifact`, MCP client `McpPort` over stdio/Streamable HTTP with `allowedTools` pinning & `Policy.redact`, NDJSON streaming `--output-format ndjson`, `bwrap | container` jail mode, `cmd_timeout <= remaining_round_ms` clamp, host-gw relay, zero-disk DB context hydration `static_docs`/`dynamic_docs` + `doc_read` (with `offset`/`limit` line-range reading)/`doc_write`/`doc_list` over standalone REST (`/docs/*`, `/lookup`, `/retain`), **Queryable Memory** (`LungSpec.QueryableMemory`: write-time Skeletal Epoch archival to `POST /epochs/put`, `memory_probe` tool for Approach A/C `POST /ghost-probe`, and ambient pre-turn `.round` ghost rehydration), continuous presence tools, judged memory recall via `vbm-memory`, and cache-coherent per-turn `[meter]`).
- **`lung-steward`** — autonomous project steward: ingests outcomes, records git deliverables and runtime-stamped deliverable marks (`0046`), auto-heals mechanical blocks (pair-scoped `dep_deadlock` 1-pass frontier rewire with automatic blocked-dep cancellation, multi-file `noProgress` & single-file lease-lapse auto-decompose, `planBadItem` 2-strike circuit breaker, and any-non-zero-exit host `setupStep` auto-drain breaker), dispatches finish-first + breadth-first work (`LungSpec.ScheduleScore`), and runs lookahead + wide 6–10 item multi-deliverable frontier DAG planning (`PlanningOntology`, `FeatureDagPlan`, `WaveProgressGate`, direct-DB `lung_steward_submit_plan`).
- **`lung-serve` / `lung-dispatch` / `lung-work` / `lung-orchestrate`** — claim-loop host daemon, sandboxed worktree launcher (`bwrap` / container isolation), and task-cycle orchestrator.
- **`lung-queue`** — Postgres + `pgmq` durable queue, lease, hold, and projection CLI.
- **`lung-telemetry` / `lung-protected` / `lung-judge-report` / `lung-onboard` / `lung-check` / `lung-sim`** — ClickHouse telemetry shipper, protected-path verifier, decision-model reporter, project onboarder, proof/boundary checker, and 20,000-agent simulator.

### 2. Elastic Cloud & LAN Fleets (`cloud/` + `pool/`)
- **Unified Capacity Model (`docs/decisions/0084-capacity-model.md`, `LungSpec.Capacity`):** One proved algebra over **fixed LAN build hosts** (heartbeat + drain gated) and **elastic cloud containers** (Cloudflare Containers with `min`/`max`/`enabled` autoscaling, zero-interruption rolling updates, and R2 artifact/build caching), monotonically bounded by Scope DAG `slot_cap`.
- **Zero-secret workers (`cloud/broker/`):** Ephemeral credential broker minting scoped GitHub App and LLM keys per run; private R2 object proxy for build caches, run evidence, and encrypted attachments; zero static secrets in worker containers (`docs/decisions/0070-the-cloud-factory-loamis-built-by-lung-in-the-cloud.md`).
- **State vs. Output (`docs/decisions/0080-state-in-postgres-output-in-clickhouse.md`):** Operational state in Postgres (`pool/migrations/`, `pgroll`-managed, `FORCE ROW LEVEL SECURITY` fail-closed for non-owner roles); high-volume telemetry and worker traces in ClickHouse.

### 3. Shared Oversight & Product UI (`@lung/ui` + `@lung/ui/server` in `ui/`)
- **Drop-in Svelte 5 + Tailwind component library (`@lung/ui`):** Unfolding Canvas (Goals & OKRs, Initiatives, Work Units, Live Worker Tail with hydrated reasoning folds, Decisions / 7-part Asks, Incidents, Files, Providers, Users & Roles, Spend & Health), scoped cleanly under `.lung-ui-host` so product apps keep their own typography and design system.
- **Shared Edge Gateway (`@lung/ui/server`):** One `handleLungGateway` catch-all handler (`0086`) backed by PostgREST RPCs (`0018`–`0054`), unifying LAN and Cloudflare Workers deployments.
- **Unified Interactive Chat (`LungSpec.ChatSession`):** One conversational engine powering both operator **Steward Chat** (with harness-mediated read-only `db_query`) and product-facing **User Ask** drawers, with fast-model live status lines and zero invented caps.
- **Private Files & Write-Only Secret Deposit:** Operator/user uploads live in private R2 (`lung.attachments`, never Git); credentials go straight to Cloudflare Secrets Store / Supabase Vault write-only.

### 4. Multi-Channel Gateways (`cloud/channels/telegram/`, `cloud/channels/voice/`)
- **Native Telegram Bot API 10.1+ adapters:** One bot per product or fleet, role-gated via `lung.channel_links` and `LungSpec.Authz`, with live SSE streaming via `/v1/commands/send_chat`, inline Ask resolution buttons, and multi-project steward switching (`/project`, `/steward`).
- **LiveKit Voice & SIP Channel (`0087`, `0050`):** Full-duplex voice agent (`cloud/channels/voice/`) with E.164 phone linking, SIP DTMF PIN step-up verification, and live transcripts synced into the shared Postgres chat session.

### 5. Zero-Human Trunk-Based Landing (`.land/` + `scripts/lung-upgrade`)
- **Direct to `main` via `vbm-land` (`.land/land-direct`):** No PRs, no locks — git fast-forward is the arbiter, with area-scoped Tier 1 validation (`.land/areas.json`), cross-area reuse (`LAND_REUSE=1`), and **dual-kernel release-candidate verification** (`leanchecker --fresh` + independent Rust `nano-lean` `nl-fast` on `LAND_RC=1`).
- **One-command framework upgrades (`scripts/lung-upgrade`):** Product repositories pin a signed `witt3rd/lung` release tag and sync `@lung/ui`, `@lung/ui/server`, framework skills (`lung-engineer-practice`, `lung-steward-practice`, `lung-new-cloud-app`, `lean4-vbm`), worker base image tags, and `lung-app.json` in one command.

---

## Architecture & Composition (the `vbm-*` family)

`lung` composes the public Apache-2.0 `vbm-*` verified Lean libraries (`docs/decisions/0036-lung-takes-the-family.md`), vendored flat under `vendor/` at signed releases and verified by `.land/pins.lock`:

| Layer | Libraries |
|---|---|
| **Data & Wire** | `vbm-simd` (`VbmSimd`), `vbm-json` (`LeanJson` — verified JSON), `vbm-llm` (`VbmLlm` — LLM wire contract) |
| **Agent Substrates** | `vbm-journal` (`VbmJournal` — hash-chained journal + C shim), `vbm-context` (`VbmContext` — pointers & elision), `vbm-memory` (`VbmMemory` — scoped ZDR memory contract) |
| **Coordination** | `vbm-work` (`VbmWork`), `vbm-orchestrator` (`VbmOrchestrator`), `vbm-dispatcher` (`VbmDispatcher`) |
| **Landing & Ledger** | `vbm-land` (`.land/` — `land-direct`, `land-pin`, `land-release`, `land-ledger`) |

### Repository Layout
```text
spec/        Lean 4 specifications, state machines & proofs (LungSpec)
impl/        Lean 4 port bindings & executable entrypoints (Lung)
substrate/   Minimal C23 HTTP/TLS execution substrate (docs/trust-boundary.md)
vendor/      Signed, pinned vbm-* Lean libraries (.land/pins.lock)
ui/          @lung/ui Svelte 5 components & @lung/ui/server edge gateway
cloud/       Cloudflare Worker container, credential broker, Telegram & LiveKit Voice adapters
pool/        Postgres + pgmq schema, pgroll migrations (0001..0054) & host loop
gateway/     Local Node/TS gateway for LAN fleets
scripts/     Tier 1 gates, scoreboard, lung-upgrade & boundary tests
docs/        Architecture decisions (0001..0087), trust boundary & framework guides
```

---

## Quick Start

### Prerequisites
- [mise](https://mise.jdx.dev/) (installs pinned **Lean 4.37.0** from `mise.toml` — no `elan` needed)
- C23 compiler (`cc` / `clang`), `git`, `node` (for UI/gateway), `psql` (for pool DB)

### Prebuilt Linux x86_64 Binaries ([GitHub Releases](https://github.com/witt3rd/lung/releases))
```bash
gh release download v0.1.6 -R witt3rd/lung -p 'lung-v0.1.6-linux-x86_64.tar.gz' -p 'SHA256SUMS.txt'
sha256sum -c SHA256SUMS.txt && tar -xzf lung-v0.1.6-linux-x86_64.tar.gz
```

### Build & Verify
```bash
# Build all verified binaries (zero warnings)
mise exec -- scripts/build-all.sh

# Run the verified offline checks & proof/boundary gate
mise exec -- .lake/build/bin/lung-check

# Run a single agent turn
OPENROUTER_API_KEY=... LUNG_MODEL='deepseek/deepseek-v4-flash-latest' \
  mise exec -- .lake/build/bin/lung-agent "summarize this repository"
```

### Upgrade a Lung App Framework Product
```bash
# Sync @lung/ui, @lung/ui/server, worker image tag & lung-app.json from a signed release
scripts/lung-upgrade /path/to/your-app --ref v0.1.6
```

---

## Key Architecture Decisions
- [`0001-direction.md`](docs/decisions/0001-direction.md) — Verified bare-metal agent harness direction
- [`0007-system-proof-architecture.md`](docs/decisions/0007-system-proof-architecture.md) — System proof architecture & ports
- [`0012-land-direct.md`](docs/decisions/0012-land-direct.md) — Trunk-based direct landing without PRs
- [`0028-agent-identity-and-memory.md`](docs/decisions/0028-agent-identity-and-memory.md) — Ephemeral instances, identity as memory
- [`0068-lean-first-ui.md`](docs/decisions/0068-lean-first-ui.md) — Lean-first UI architecture
- [`0070-the-cloud-factory-loamis-built-by-lung-in-the-cloud.md`](docs/decisions/0070-the-cloud-factory-loamis-built-by-lung-in-the-cloud.md) — Cloud-only autonomous factory
- [`0080-state-in-postgres-output-in-clickhouse.md`](docs/decisions/0080-state-in-postgres-output-in-clickhouse.md) — Operational state vs. telemetry output
- [`0083-lung-app-framework.md`](docs/decisions/0083-lung-app-framework.md) — Lung as an Application Framework
- [`0084-capacity-model.md`](docs/decisions/0084-capacity-model.md) — Unified fixed + elastic capacity algebra
- [`0085-wave-progress-gate.md`](docs/decisions/0085-wave-progress-gate.md) — Anti-spin & spec-to-wire progress gate
- [`0086-single-gateway-core.md`](docs/decisions/0086-single-gateway-core.md) — Single gateway core across LAN and edge
- [`0087-livekit-voice-channel.md`](docs/decisions/0087-livekit-voice-channel.md) — LiveKit Voice & SIP channel
