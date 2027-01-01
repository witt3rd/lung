# lung

**Product work starts with the [user stories and acceptance scorecard](USER_STORIES.md).**

[Product roadmap: current priorities, evidence and completion criteria](ROADMAP.md)

**Lung is an agent runtime, software factory and application framework built around executable Lean specifications.**

You can delegate a repository question or a code change to a shared worker pool. A question returns a finding without publication. A code change goes through the project's configured checks. Longer-running projects can use a steward to plan work and handle selected failures.

Applications can also [use Lung at runtime](docs/decisions/0083-lung-is-an-application-framework.md), for example by integrating the shared UI and gateway. See the [mission reconciliation](docs/mission-reconciliation.md) for the distinction between working integrations, isolated demonstrations and design goals.

Licensed under **Apache License 2.0** (`LICENSE`, `NOTICE`). Built and maintained by autonomous agents under high-velocity trunk-based development.

---

## Why lung

- **Executable specifications.** `spec/LungSpec/` contains Lean functions and machine-checked theorems. For example, the interpreter uses `InterpStep` for tool calls and batches. See the [trust boundary](docs/trust-boundary.md) for what these proofs do not cover.
- **Code decides; models judge.** The design separates deterministic policy from judgment. For example, a model can propose a plan while code selects file-disjoint submissions.
- **One agent core is the design goal.** The native agent supports profiles, durable journals, steering and recovery. The [gateway chat loop](ui/src/lib/server/chat-runtime.ts) is currently a separate implementation.
- **Context continuity.** The agent keeps large results out of line and supports retrieval through `recall`. See [limits](docs/limits.md) for the intended policy.

---

## Composable agent teams (in development)

> “Here’s the roadmap. Have two specialists investigate the first item independently and bring me their findings. Stay on the LAN. Don’t change any files.”

We're building Lung so you can make that request in an ordinary conversation without first translating it into OKRs and work units. The agent coordinating the work — the **Captain** — will select specialist profiles, assign work, reconcile conflicting evidence and bring decisions back to you. You'll be able to keep chatting, inspect progress or redirect a specialist while the work proceeds.

The software factory is one way to organize the team. The same agent core should also support a single second opinion, parallel investigations, a review pipeline or a sustained project. **What counts as success depends on what you asked for:** an investigation can return a finding with sources and uncertainties; a code change still needs a candidate and independent acceptance.

Multiple Captains in Pi, Agy or Lung should share LAN compute and elastic cloud capacity. **Specialists must use the bound project's budget, models, providers and credentials.** A shared fleet ceiling can restrict a project, never fund it by default. Lung governs project work, not your personal Pi or Agy bill. Opening another conversation must not multiply the owner's budget or turn a LAN-only request into paid cloud work. See the [project execution contract](docs/composable-engagements/ROADMAP.md#project-execution-contract) for the enforcement work still required.

**Try it from an authorized shell:** [request a text reply](pool/README.md#ask-a-worker-for-a-text-reply) with `pool/task --report`. The ordinary worker returns an answer and checkout revision without a commit. `pool/task --result` retrieves it by ID. The [Pi extension](.pi/extensions/lung-delegate.ts) uses that ID to deliver a follow-up in the active conversation without a private inbox. See the [Composable Engagements roadmap](docs/composable-engagements/ROADMAP.md) for the implementation order and acceptance tests.

---

## Independent task acceptance

**Implemented on `main`; not included in `v0.2.0`.** A worker can propose a change, but it cannot certify its own success. For example, an importer might produce the right number of rows but attach them to the wrong IDs. The owner’s evaluator can check those associations against private examples.

For tasks that require acceptance, the existing orchestrator runs the evaluator after validation and before push. Rejection sends the work back for repair. A missing or invalid verdict stops the run. A pass authorizes one push of the checked commit against its validated base. If the base moves, validation and acceptance must run again.

The operator supplies the evaluator and sandbox. No separate publication service is needed. See [setup and trust boundaries](pool/README.md#independent-task-acceptance) and [what the framework tests demonstrated](ROADMAP.md#a-independent-task-acceptance-and-publication).

## What ships in the box

### 1. Native binaries (`spec/` + `impl/` + `substrate/`)
Built from Lean 4.37.0 + C23 static OpenSSL into standalone native executables:
- **`lung-agent`** — the native agent runtime (OpenRouter & GitHub Copilot providers with `LUNG_PI_AUTH` import, streaming, parallel tool calling, **multimodal image input** via `--image <path>`, ACP `ContentBlock.image`, and mid-turn `guest.py` `read_image()` with out-of-line `<journal>.media/` sidecars and byte-identical text-only turns, safe `--message-file <path|->` prompt delivery, `LUNG_MODALITIES`, hash-chained journal + redacted reasoning log, crash recovery, steering, provider failover, Direct-ACP v1 stdio server `--acp [--continue JOURNAL]` with declarative `ToolPermissions` & `WorkArtifact`, MCP client `McpPort` over stdio/Streamable HTTP with `allowedTools` pinning & `Policy.redact`, NDJSON streaming `--output-format ndjson`, `bwrap | container` jail mode, `cmd_timeout <= remaining_round_ms` clamp, host-gw relay, zero-disk DB context hydration `static_docs`/`dynamic_docs` + `doc_read` (with `offset`/`limit` line-range reading)/`doc_write`/`doc_list` over standalone REST (`/docs/*`, `/lookup`, `/retain`), **Queryable Memory** (`LungSpec.QueryableMemory`: write-time Skeletal Epoch archival to `POST /epochs/put`, `memory_probe` tool for Approach A/C `POST /ghost-probe`, and ambient pre-turn `.round` ghost rehydration), continuous presence tools, judged memory recall via `vbm-memory`, and cache-coherent per-turn `[meter]`).
- **`lung-steward`** — autonomous project steward: ingests outcomes, records Git deliveries without treating them as acceptance marks (`0046`), auto-heals mechanical blocks (pair-scoped `dep_deadlock` 1-pass frontier rewire with automatic blocked-dep cancellation, multi-file `noProgress` & single-file lease-lapse auto-decompose, `planBadItem` 2-strike circuit breaker, and any-non-zero-exit host `setupStep` auto-drain breaker), dispatches finish-first + breadth-first work (`LungSpec.ScheduleScore`), and requests dependency plans from a planning worker. The worker submits through `lung_steward_submit_plan`. `StewardPlan` selects file-disjoint submissions; that is not the same as validating the entire proposed graph with `FeatureDagPlan`. See the [planning trace](docs/mission-reconciliation.md#planning-learning-and-memory).
- **`lung-serve` / `lung-dispatch` / `lung-work` / `lung-orchestrate`** — claim-loop host daemon, sandboxed worktree launcher (`bwrap` / container isolation), and task-cycle orchestrator.
- **`lung-queue`** — Postgres + `pgmq` durable queue, lease, hold, and projection CLI.
- **`lung-telemetry` / `lung-protected` / `lung-judge-report` / `lung-onboard` / `lung-check` / `lung-sim`** — ClickHouse telemetry shipper, protected-path verifier, decision-model reporter, project onboarder, proof/boundary checker, and 20,000-agent simulator.

### 2. Elastic Cloud & LAN Fleets (`cloud/` + `pool/`)
- **Capacity:** [The capacity model](docs/decisions/0084-capacity-model.md) describes fixed and elastic resources. The queue has its own claim checks. The `LungSpec.Capacity` proofs alone do not establish combined LAN and cloud enforcement.
- **Credential broker (`cloud/broker/`):** Supports scoped credentials and a private object proxy. Check actual credential lifetimes and worker configuration for each deployment.
- **[State vs. output](docs/decisions/0080-state-lives-in-the-database.md):** Postgres holds shared factory state. ClickHouse is for telemetry and worker traces.

### 3. Shared Oversight & Product UI (`@lung/ui` + `@lung/ui/server` in `ui/`)
- **Drop-in Svelte 5 + Tailwind component library (`@lung/ui`):** Unfolding Canvas (Goals & OKRs, Initiatives, Work Units, Live Worker Tail with hydrated reasoning folds, Decisions / 7-part Asks, Incidents, Files, Providers, Users & Roles, Spend & Health), scoped cleanly under `.lung-ui-host` so product apps keep their own typography and design system.
- **Shared Edge Gateway (`@lung/ui/server`):** `handleLungGateway` binds application routes to database RPCs. The LAN gateway has its own server.
- **Interactive chat:** LAN and edge steward chat share TypeScript `runChatTurn`. Depending on the supplied ports, tools include read-only queries, work submission and initiative status changes.
- **Private Files & Write-Only Secret Deposit:** Operator/user uploads live in private R2 (`lung.attachments`, never Git); credentials go straight to Cloudflare Secrets Store / Supabase Vault write-only.

### 4. Multi-Channel Gateways (`cloud/channels/telegram/`, `cloud/channels/voice/`)
- **Native Telegram Bot API 10.1+ adapters:** One bot per product or fleet, with principal resolution via `lung_channel_resolve_principal`, with live SSE streaming via `/v1/commands/send_chat`, inline Ask resolution buttons, and multi-project steward switching (`/project`, `/steward`).
- **LiveKit Voice & SIP Channel (`0087`, `0050`):** Full-duplex voice agent (`cloud/channels/voice/`) with E.164 phone linking, SIP DTMF PIN step-up verification, and live transcripts synced into the shared Postgres chat session.

### 5. Zero-Human Trunk-Based Landing (`.land/` + `scripts/lung-upgrade`)
- **Direct to `main` via `vbm-land` (`.land/land-direct`):** No PRs, no locks — git fast-forward is the arbiter, with area-scoped Tier 1 validation (`.land/areas.json`), cross-area reuse (`LAND_REUSE=1`), and **dual-kernel release-candidate verification** (`leanchecker --fresh` + independent Rust `nano-lean` `nl-fast` on `LAND_RC=1`).
- **One-command framework upgrades (`scripts/lung-upgrade`):** Product repositories pin a signed `witt3rd/lung` release tag and sync `@lung/ui`, `@lung/ui/server`, framework skills ([`lung-product-practice`](.agents/skills/lung-product-practice/SKILL.md), `lung-engineer-practice`, `lung-steward-practice`, `lung-new-cloud-app`, `lean4-vbm`), worker base image tags, and `lung-app.json` in one command.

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

### Run a prebuilt agent on Linux x86_64

For a standalone chat turn, use a fresh writable directory on a glibc system. No checkout, Lean, mise, database or worker pool is needed. Download both assets from [v0.3.0](https://github.com/witt3rd/lung/releases/tag/v0.3.0) or use the GitHub CLI:

```bash
gh release download v0.3.0 -R witt3rd/lung -p 'lung-v0.3.0-linux-x86_64.tar.gz' -p 'SHA256SUMS.txt'
```

Verify the archive and extract the binaries into the current directory:

```bash
sha256sum -c SHA256SUMS.txt && tar -xzf lung-v0.3.0-linux-x86_64.tar.gz
```

Use a streaming OpenAI-compatible Chat Completions endpoint. Set `LUNG_BASE_URL` to its API root (including `/v1`, not `/chat/completions`), `LUNG_MODEL` to the served model ID and `LUNG_WINDOW` to that model's context window in tokens. Supply `LUNG_API_KEY` through your secret manager. A paid endpoint may charge for this request.

```bash
LUNG_NO_PYTHON=1 ./lung-agent chat --output-format ndjson \
  'What is the total number of seats requested? Reply with the total only: [7, 12, 4]'
```

Check the `assistant` text for 23 and the final `turn_end` for `outcome: "answered"`. This example disables the Python tool. The default session journal is `lung-agent.journal` in the current directory; keep it private.

### Build & Verify from a source checkout instead

- [mise](https://mise.jdx.dev/) (installs pinned **Lean 4.37.0** from `mise.toml` — no `elan` needed)
- C23 compiler (`cc` / `clang`), `git`, `node` (for UI/gateway), `psql` (for pool DB)

```bash
# Build the native binaries (zero warnings)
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
