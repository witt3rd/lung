# 0083: Lung and the `vbm-*` family are an application framework

Status: **proposed** (2026-11-24; for the owner). Documents only: no `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this decision.

Builds on `0001` (direction), `0006` (one core; roles as profiles), `0007` §11 (ports), `0026` (code decides, a model judges), `0028`–`0029` (identity, one inbox), `0035`–`0038` (`vbm-*` family composition), `0053` (project steward), `0056` (one product, many deployments), `0062`–`0063` (core first, cohesive family, rule of two), `0065` & `0068` (shared UI & Lean-specified flows), `0070` (cloud factory), `0071`–`0072` (allowances & provider profiles), `0080` (all state in Postgres), `0081` (no feature flags & consequence-gated autonomy), and `0082` (`pgroll` migrations).

Design and roadmap: `docs/framework/01-inventory.md`, `02-contract.md`, `03-architecture.md`, and `04-roadmap.md`.

---

## 1. The Framing

What we are building is an **opinionated, verified bare-metal application framework** (`lung` + the `vbm-*` library family + `vbm-land`) for elastic, distributed, **fractal multi-agent coordination**. Most of the parts already exist or are designed across `spec/`, `impl/`, `vendor/`, and `docs/studies/`; this decision names the explicit goal that organises them.

### 1.1 One Fractal Coordination Shape
At every level—worker, project steward, portfolio steward, organisation steward, investigator, or conversational being—the coordination unit has the exact same shape (`0006`, `0028`, `0029`, `0053`, `0080`):
- **One core process:** An ephemeral instance of `LungSpec.AgentCore` (`lung-agent`) running a data `WorkProfile` on any host or container with capacity (`VbmDispatcher.Pool.ready`).
- **One inbox & outcome alphabet:** Triggered by a claimed `pgmq` inbox item (`Addressing`, `outcomeWake`, delayed `timerWake`, `askAnswered`, or `steer`), returning exactly one closed `VbmWork.Outcome` (`done`, `doneWithAssumptions`, `blocked(kind, reason)`, `needsClarification(question, default)`), a hash-chained signed journal (`VbmJournal`), and typed telemetry (`TelemetryEvent`).
- **Upward escalation & downward delegation:** Children are enqueued with `reply_to` and disjoint `files`/`deps`; actions hitting constitutive floors or exceeding learned `cut` escalate via typed `Ask` / 7-part `DecisionCard` (`vbm-card`).
- **Data-only differentiation:** Levels differ strictly in hierarchy rows (`organisation -> portfolio -> project -> initiative -> item`), orientation (`AGENTS.md`), memory scopes (`class`, `domain`, `identity`), `WorkProfile` toolsets, and `vbm-impact` `cap`/`cut` bounds—never in separate driver code paths.

### 1.2 Autonomous Loops Follow by Composition
Software factories and autonomous operational systems emerge by composing that single fractal unit over shared Postgres (`StatePort`), `Judge` truth tables (`0026`), and `vbm-impact`:
- **Self-building:** Project stewards wake on `outcomeWake`/`timerWake`, run `StewardPlan.plan` over `PlanState` and `Backlog.select`, and feed disjoint items through `lung-orchestrate` -> `land-direct`.
- **Self-healing (`0078`):** `blocked`/`reap` outcomes and `HealthReport` anomalies wake triage into `IncidentSignature`, 8-state `Incident`, `Triage.decide`, and `Verify`.
- **Self-optimizing (`0059`, `0072`):** `HealthReport`, `Failover.choose`, and Smith's-rule/critical-path scheduling tune routes and bottlenecks within charter budgets.
- **Self-improving (`0076`, `0081`):** Judged reflective memory (`MemoryRecallJudge`, `MemoryReflect`) and `vbm-impact` `Learn.step` adjust `cut <= cap <= 3` from independent `OutcomeFact`s (`harmful` drops `cut` immediately; only clean, non-rubber-stamped accountable-human frontier answers + `auditPass` raise it).

### 1.3 Proof by Real Applications
Applications built on the framework include `lung` itself (self-building), a first cloud-native product, and a second independent product—validating generality via the rule of two (`0062`) rather than speculative abstraction.

---

## 2. The Boundary of What the Framework Promises

### 2.1 What an Application Receives Out of the Box
An application supplies its domain specifications, typed `ServiceDecl`, agent profiles, skills, and port bindings as data, and inherits:
1. **Verified agent & coordination runtime:** Single-core `lung-agent`, `pgmq` queue/lease/heartbeat loop (`lung-serve`, `lung-dispatch`, `lung-work`, `lung-orchestrate`), disjoint backlog selection, and read-only review (`lung-agent review`).
2. **Trunk-based direct landing (`vbm-land`):** Lock-free optimistic concurrency (`land-direct`), content-addressed gate reuse (`LAND_REUSE`), inert paths (`LAND_INERT`), release-candidate verification (`land-release --rc`), and read-only jail protection (`lung-protected`).
3. **Shared database state & zero-downtime migrations:** Postgres + `pgmq` (`StatePort`) with RLS tenant isolation (`0080`) and `pgroll` expand-and-contract migrations (`0082`).
4. **Safety, money & autonomy governance:** Sandboxed execution (`bwrap` / container `JailPort`), fail-closed `Judge` truth tables (`0026`), exact picodollar/allowance accounting (`0032`, `0071`), per-project provider failover (`0072`), 7-floor `vbm-impact`, and 7-part `DecisionCard`s (`vbm-card`).
5. **Typed UI gateway & observability:** Canonical `*.v1` JSON views (`fleet.v1`..`chat.v1`) and 9 idempotent commands (`docs/studies/shared-ui/gateway.md`), `ChatTrace` SSE streaming, Telegram `Away` channel adapter, and ClickHouse/object-store `FlightRecord` reconstruction.

### 2.2 Closed Extension Points
An application extends the framework **only** through five closed mechanisms (`02-contract.md` §2):
1. **Ports** (queue, state, evidence, telemetry, model provider, tool executor, secrets, compute/jail, lander auth, gateway channels, memory) backed by conformance suites.
2. **Profiles & declarations** (`ServiceDecl`, `ProviderProfile`, `Charter`, `HostProfile`, `WorkProfile`) validated by fail-closed Lean decoders.
3. **Domain specs & views** written in pure Lean 4 (`Init` + `vbm-json`, zero `sorry`) or domain SQL/TS handlers with generated TS clients/vectors.
4. **Skills & instructions** (`AGENTS.md` path-chain stacking + `.agents/skills/*/SKILL.md`), strictly separated from `lung`'s own self-hosting `AGENTS.md`.
5. **Gates** (`LAND_TEST_CMD`, `LAND_RC_CMD`, `LAND_AFFECTS_CMD`) enforced by `land-direct` and protected from worker modification.

### 2.3 Non-Negotiable Rules & Deliberate Exclusions
- **Rules an app cannot switch off:** Every project is oriented by construction: `Problem Statement -> Goals -> Initiatives/Strategies -> Causal Chains` (`restsOn` / `unlocks`, `LungSpec.ProjectAdmission.admitProject` fails closed if any piece is missing or unlinked); one agent core (`0006`); code decides / model judges / no prose heuristics (`0026`); all operational state in Postgres, failing closed when unreachable (`0080`); no feature flags (`0081-no-feature-flags.md`); no arbitrary numeric caps or truncation (`docs/limits.md`); non-approval by silence and 7 constitutive floors (`0081-consequence-gated-autonomy.md`); builder/runtime credential separation (`0056`); core-first/family-then-product (`0062`); protected landing gates (`0019`).
- **Deliberately excluded:** Human PR review/merge queues, host-local state files or cron agent loops, feature flags, arbitrary truncation/turn caps, prose-parsing routers, direct-DB browser clients, inline secrets in git/DB, and non-Linux worker jails.
- **Repository & stability boundary:** App repositories remain separate from `lung` and `witt3rd/vbm`, pinning `.land/` and `.lung/` (`MANIFEST.sha256` + signed tags) in `.land/pins.lock`. Pre-`1.0.0`, consumer-visible changes are minor bumps (`0.X.0`) and Postgres tables evolve via `pgroll` expand-and-contract (`0082`).

---

### 2.4 Native engine, optional Python tool

**Binding ownership rule, not a claim of current coverage.** Could an independent operator offer a Being without the Beings repository and without implementing intelligence? If not, the missing engine behavior belongs upstream.

- **Lung** owns the single agent core: identity and relationship context, authority, conversation and recovery, narrative continuity, reflection and learning, initiative, recurring duties, mail and channel behavior. Evidence and permitted actions vary by profile and experience. A delivery receipt is not proof of a belief; a conversation does not need a Git commit to be worth remembering.
- **Prospecta** owns durable memory, provenance, scoped retrieval, correction, withdrawal and consolidation. Lung must carry the audience and authorship through every derived use; the store must enforce them independently. A summary does not make entrusted material public.
- **Beings** owns the commercial service: deployment, provisioning experience, tenancy, metering, billing, customer interfaces, configuration and product integrations. Particular identities, relationship data, persona document names and channel bindings are data, not branches in Lung. Neither the service nor a reflection reviewer may impersonate the Being to write its diary.

Specify behavior in executable Lean, prove it and use that implementation in the compiled product. Reuse Core/Std and the verified family before adding anything. Keep handwritten C23 and other adapters to irreducible effects. A model can judge through a typed port; a script must not independently decide policy. No Python dependency in the engine, including scheduling, archival, reflection and recovery. Python may remain in the communications daemon (Telegram, local chat/TUI, streams, kitchen observations and MCP adapters), Kin Mail transport and the optional working tool. Inbound adapters deliver attributed events; outbound adapters perform authorized calls and report actual results. A notification, a decision to reply and a confirmed delivery are distinct. Lung decides whether to act and what to remember. Do not port a working transport just to change its language, or hide engine behavior in a transport.

**Cutover test:** With no interpreter in the engine environment, provision a synthetic identity, converse through the retained adapters, interrupt and resume, recover a completed turn once, reflect and apply a correction, and fulfill a due duty once. Check another actor cannot see entrusted material and automation cannot overwrite the diary. Verify the same contracts with the existing journal, bank, pending deliveries and permissions preserved before switching a live identity. One writer per effect, one scheduler per duty, rollback available; retire the old caller and its activation path together. See the [dependency audit](../mission-reconciliation.md#native-being-dependency-audit).

## 3. What This Decision Does NOT Decide

Accepting this framing establishes the target architecture and contract, **without** pre-deciding the following open items (each remains gated by its own study/slice and explicit owner decision):

1. **Priority order & timing of remaining gaps:** Whether local-fleet stabilisation (`flags-retirement`, `state-db`, `shared-ui` Slice 1, `binary-diet`), first-product cloud parity (`cloud-parity` `S0`–`S5`), or second-product onboarding (`S6`–`S7`) shifts order as operational needs change (`04-roadmap.md` §1–§2).
2. **External release & distribution mechanics:** Whether `lung`'s distribution tree (`.lung/` + `MANIFEST.sha256`, `vendoring-lung` §5.1) lives on a release branch or dedicated distribution repo, which artifact mirror stores stripped binaries, `vbm-land` destination-directory support for `.lung/`, and when `v0.1.0` is cut (`04-roadmap.md` Gap 11).
3. **Open owner-gated technical choices (`O1`–`O3`, `rf-o1`–`rf-o11`, `D-*`):**
   - Authoritative home for `scripts/scoreboard/*.txt` floors (`O1`).
   - Initial hierarchy & `goals.target` (`O2`, `D-ORD1`) and managed Postgres tier/provider (`O3`).
   - Promotion or deletion of the 11 `[OWNER]` flagged subsystems (`JudgeShadow`, `CallProgress`, `LUNG_MEMORY` / `0076`, `telemetry`, `addressed`, `identities`, `oauth_dir`, `scope_slice`, `steward`, `Tenant`).
   - Cloud provisioning accounts (`D-CH1`, `D-CF1`, `D-SB1`, `D-OR1`, `D-GH1`), compute provider confirmation after spike (`D-COMP1`), journal read permissions (`D-UI1`), retention (`D-RET1`), initial `autonomy_cap` (`D-IMP1`), channel/card budget (`D-CHAN1`), shadow soak criteria (`D-SOAK1`), and second-product `ServiceDecl` answers (`D-PROD2`).
4. **Public open-source release timing & licensing:** When the repository opens externally and which open-source license applies to `lung` and `witt3rd/vbm`.
