# Changelog

**Unreleased worker compatibility:** Database-backed profile reads now require [migration 0069 and explicit login enrollment](pool/README.md#database-profile-cutover-0069-required-before-binary-upgrade). Database-backed workers also need [0070 for scoped routing](pool/README.md#database-backed-worker-routing-0070-after-0069). Apply [0071 for counted USD funding preflight](pool/README.md#worker-funding-preflight-0071-after-0011-and-0070) too. Database workers use the requested class or configured default without a paid routing call. There is no fallback to unrestricted profile reads. Do not roll to unprepared or shared multi-project hosts.

## Unreleased

- Database workers require an absolute `LUNG_TOOL_ROOT` pointing to a trusted installation with `scripts/task` and `pool/repo-cache`. Install `lung-agent` and `lung-protected` beside `lung-work`. Project `repo_urls` are clone sources, not local tool or checkout directories. File profiles are unchanged.

- `lung-serve @db` requires [0075 scoped fixed-host queue access](pool/README.md#scoped-fixed-host-queue-0075). Verify project coordinates, capacity and admission before upgrading. Do not grant the legacy global queue role.

- Database-backed workers need [0073 for lease-scoped acceptance lookup](pool/README.md#acceptance-lookup-for-restricted-workers-0073). Do not grant the global acceptance view to these workers.

- Database workers require [0072 reservation and meter enrollment](pool/README.md#worker-reservation-and-metering-0072-after-0071) after 0071. An unconfirmed hold blocks launch. Reconcile outstanding effects before retry or rollback.

- Independent task acceptance now runs inside `lung-orchestrate` before publication. Rejection returns the candidate for repair; an unavailable evaluator stops the run. This replaces the unreleased `lung-work coordinate` prototype.
- **Upgrade:** [enroll tasks before switching workers](pool/README.md#independent-task-acceptance). Missing or ambiguous policy blocks dispatch. Cloud publishers need a [separate broker credential](pool/README.md#cloud-credential-migration).

## 0.2.0

- Build with Lean 4.37.0 and the toolchain's OpenSSL 4.1. Generate the HTTP exchange loop from Lean and use `Std.Http` for endpoints, requests, framing and response headers. The full agent remains a hosted Linux executable, not a freestanding image.
- Use the shared SSE reader for provider and MCP streams. OpenResponses requires a dispatched terminal event before exposing streamed tool calls. Select it with `LUNG_API_STYLE=responses` or a `/responses` endpoint. Ordinary chat completions remain available.
- Replay multi-round journals during recovery and preserve interrupted-session wakes. Check external effects at the recipient before retrying interrupted work.
- Compatibility: endpoints must round-trip through the URI parser, without userinfo or fragments. `httpRequestWithHeaders` now returns typed headers. SSE progress follows dispatched events, not arbitrary wire bytes.

## 0.1.0

Initial lung framework release surface (`0.1.0`, pre-1.0 SemVer).

### Versioning & Compatibility Rules
- Before `1.0.0`, any consumer-visible change to the surface below is a minor bump (`0.X.0`) with a changelog entry; internal fixes that preserve the consumer-visible surface are patch bumps (`0.X.Y`).
- Queue schema compatibility uses `[min, max]` `schema_version` (`lung.meta`, `lung.schema_version()`) with two-release expand-and-contract overlap.

### Consumer-Visible Surface Baseline
- **Binaries (CLI verbs & exit codes):** `lung-agent`, `lung-serve`, `lung-work`, `lung-dispatch`, `lung-queue`, `lung-orchestrate`, `lung-protected`.
- **Host profile keys (`host.json`):** absent-means-off switch idiom for optional capabilities.
- **Environment variables:** `LUNG_*` configuration and control-plane knobs.
- **Pool SQL & item schema (`pool/sql/lung.sql`):** `lung.send`, `lung.claim`, `lung.renew`, `lung.finish`, `lung.snapshot`, `lung.outcomes`, `lung.meta` (`schema_version = 1`), `lung.schema_version()`, and queue item JSON keys.
- **Typed outcome alphabet (`vbm-work`):** `done`, `done_with_assumptions`, `blocked`, and `needs_clarification` with their closed `Kind` vocabulary.
