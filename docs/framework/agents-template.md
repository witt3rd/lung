# Framework `AGENTS.md` Template and Rule Separation

Status: design specification and template (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or root `AGENTS.md` files are modified by this document.

Depends on `docs/framework/02-contract.md` (§3), `docs/framework/04-roadmap.md` (§3.3), `docs/decisions/0083-lung-is-an-application-framework.md`, and `docs/studies/vendoring-lung/README.md` (§4).

---

## 1. Why Separate Framework Rules from `lung`-Internal Rules

Today's root `AGENTS.md` serves two roles at once: it states the invariants of the application framework (`lung` + `vbm-*` + `vbm-land`), and it documents `lung`'s own self-hosting build, toolchain, and verification machinery (`mise.toml` Lean 4.35.0, `substrate/http.c`, `vendor/` 9 libraries, `scripts/scoreboard.sh`, `ClosureGate`, `docs/verified-map.md`).

As `docs/studies/vendoring-lung/README.md` (§4) and `docs/framework/02-contract.md` (§3.2) note, an application built on the framework must **never** inherit `lung`'s internal self-hosting rules by accident:
- A TypeScript/SQL app vendoring `.lung/` and `.land/` has no Lean toolchain, no `substrate/`, and no `ClosureGate`.
- Even a Lean-extended app has its own `LAND_TEST_CMD` and `LAND_RC_CMD` in `.land/land.conf` rather than `lung`'s `scripts/scoreboard.sh` or `0.28` handler-ratio metrics.
- An app's agents must never attempt to patch `.land/*` or `.lung/*` locally; framework fixes go upstream and return as signed pin bumps.

This document defines the exact boundary between **framework rules** and **`lung`-internal rules**, and provides a copy-ready `AGENTS.md` template for framework applications (used by `lung-onboard init` or manual repo setup).

---

## 2. Classification of Rules in `AGENTS.md`

Every rule in `lung`'s root `AGENTS.md` falls into one of four categories:

| Rule / Section in `lung`'s `AGENTS.md` | Scope | Disposition in App `AGENTS.md` | Source / Decision |
|---|---|---|---|
| **One agent core; roles are data** | **Framework (all apps)** | **Include (mandatory).** Never add role-specific driver branches. | `0006`, `0028` |
| **Code decides; a model judges; no heuristics over prose** | **Framework (all apps)** | **Include (mandatory).** Applies across all languages (TS, SQL, Lean, shell, Python). | `0026`, `02-contract.md` §3.1 |
| **All operational state in shared Postgres; inbox-driven** | **Framework (all apps)** | **Include (mandatory).** No local state files, spools, or cron loops; ClickHouse is write-only analytical output. | `0029`, `0080` |
| **No feature flags; branch by abstraction & expand-contract** | **Framework (all apps)** | **Include (mandatory).** Unwired spec/contract first, then one wiring commit deleting what it replaces; `pgroll` for DB schemas. | `0081-no-feature-flags.md`, `0082` |
| **No arbitrary caps or truncation** | **Framework (all apps)** | **Include (mandatory).** Use pointers + `recall` for large results; only named machine/money protections supplied as data. | `docs/limits.md` |
| **Consequence-gated autonomy & non-approval by silence** | **Framework (all apps)** | **Include (mandatory).** The 7 constitutive floors and `unassessed` actions route to `human`; silence never approves. | `0081-consequence-gated-autonomy.md` |
| **Builder/runtime credential separation & tenant isolation** | **Framework (all apps)** | **Include (mandatory).** Builders hold no runtime/customer secrets; runtime agents never edit code; no inline secrets. | `0056`, `02-contract.md` §3.1 |
| **Project orientation by construction** | **Framework (all apps)** | **Include (mandatory).** `Problem Statement -> Goals -> Initiatives -> Causal Chains`. | `LungSpec.ProjectAdmission` |
| **Live model call safety & process hygiene** | **Framework (all apps)** | **Include (mandatory).** Signal only pids you started; cap live-model orchestration tests. | `02-contract.md` §3.1 |
| **Context economy (prefix stability, pointers)** | **Framework (all apps)** | **Include (mandatory).** Append-only prefix; out-of-line pointers for large tool results. | `0002` |
| **Generic & open source (no machine/person/product names)** | **Framework (adapted)** | **Adapt.** Apps must still omit machine names, host IPs, and secrets from code, but domain specs *may* name the app's own domain concepts. | `02-contract.md` §3.2 |
| **Worktree + `.land/land-direct` + `LAND_INERT` + `land-release --rc`** | **Framework (`software_forge`)** | **Include for `software_forge` repos using `vbm-land`.** Omit for `operational_no_repo` apps. | `0012`, `0020`, `0048` |
| **Protected `.land/*` & `.lung/*`; upstream-only framework fixes** | **Framework (`software_forge`)** | **Include for `software_forge` repos.** `.land/*` and `.lung/*` are read-only in worker jails and protected by `.land/land.conf`. | `0019`, `vendoring-lung` §3.2 |
| **Core first, then `vbm-*` family, then product; Lean 4 rules** | **Framework (Lean-extended apps)** | **Include only if the app authors domain `spec/` modules in Lean 4.** Omit for non-Lean (TS/SQL) apps. | `0062`, `04-roadmap.md` §3.4 |
| **Lean 4.35.0 toolchain (`mise.toml`), `substrate/http.c`, `vendor/` 9 libs** | **`lung`-internal** | **Exclude.** Specific to building `lung` itself. | `02-contract.md` §3.2 |
| **`scripts/scoreboard.sh`, `ClosureGate`, `docs/verified-map.md`, `0.28` ratio** | **`lung`-internal** | **Exclude.** `lung`'s self-verification metrics; apps use their own `LAND_TEST_CMD` / `LAND_RC_CMD`. | `02-contract.md` §3.2, `04-roadmap.md` §3.1 |
| **`scripts/tier1.sh`, `scripts/regen-maps.sh`, `docs/proof-ledger.md`, `docs/trust-ledger.md`, `docs/worker-brief.md`** | **`lung`-internal** | **Exclude.** `lung`-internal gate scripts and ledgers. | `vendoring-lung` §1.1, §4 |
| **`scripts/land-direct` migration notes & `scripts/protected-paths.txt`** | **`lung`-internal** | **Exclude.** Legacy `lung` Stage 1->2 migration notes; new apps start directly on `.land/`. | `AGENTS.md` ("Topology", "Landing") |

---

## 3. Copy-Ready Template: `AGENTS.md` for a Framework Application

Copy the template below into the root `AGENTS.md` of a new application repository and replace `<placeholders>` with project-specific values. Remove the optional **Lean-Extended Apps** section if the repository does not author Lean 4 specifications, and remove the **Trunk-Based Landing** section if the project is `operational_no_repo`.

```markdown
# AGENTS.md — <project_name>

<One-line description of the application and its domain.>

Built on the `lung` + `vbm-*` + `vbm-land` application framework (`service.json` / `ServiceDecl`).
Framework contracts: `.lung/` (pinned, read-only) and `.land/` (pinned, read-only).

## Domain Orientation
- **Problem Statement:** <Why this application exists and what problem it solves.>
- **Goals:** <Primary measurable goals declared in `service.json` / Postgres `goals`.>
- **Disposition:** <How agents in this repository should approach domain work, e.g., priorities, domain terminology, and key invariants.>
- **Extension Surface:** This repository extends the framework only through its declared Ports, Profiles (`service.json`, `charters`, `identities`), Domain Specs/Views, Skills (`.agents/skills/`), and Gates (`.land/land.conf`). Never add custom agent loops or role-specific driver branches.

## Framework Invariants (Non-Negotiable)
These rules are inherited from the framework and apply to every change:

1. **One agent core; roles are data.** Every agent runs the same verified loop. Role differences live in typed profiles and `AGENTS.md` orientation, never in separate driver code paths.
2. **Code decides; a model judges; no heuristics over prose.** Deterministic transitions belong in typed code/specs. Ambiguous semantic judgments go to the `Judge` port returning typed enums/permille values—never regexes, keyword lists, or prose log parsing in any language (TypeScript, SQL, Lean, Python, or shell).
3. **All operational state lives in shared Postgres; every trigger is an inbox message.** Never store operational state in host-local files, spools, or cron-driven loops. Fail closed if Postgres is unreachable. ClickHouse is write-only analytical output.
4. **No feature flags.** Never add boolean switches (in env vars, profiles, DB tables, or code) that select between two implementations of the same behaviour. Land unwired contracts/specs first, then one wiring commit that deletes what it replaces; rollback is `git revert`. Database schema changes use `pgroll` expand-and-contract (`pool/migrations/`), with the contract step planned in the same initiative.
5. **No arbitrary caps or truncation.** Never add arbitrary limits, page sizes, turn caps, or byte truncations on what a model reads, produces, or does. Large tool results become out-of-line pointers read back with `recall`. Only named machine/money protections (`fuse_pico`, `wall_seconds`, `calls_per_hour`, `claim_reserve_gb`) exist, supplied as typed configuration data.
6. **Consequence-gated autonomy & non-approval by silence.** Actions hitting the 7 constitutive floors (`floor-protected-path`, `floor-credential`, `floor-unrecoverable`, `floor-outside-project`, `floor-cap`, `floor-rule-meaning`, `floor-commitment`) or rated `unassessed` always route to `human`. Silence never approves (`wait` or `decline_and_park`).
7. **Builder/runtime separation & secrets.** Builders never hold runtime/customer credentials; runtime agents never edit code. Never write keys, tokens, or passwords into files, commits, DB rows, or logs—reference secrets only by safe `Ref` names. Never hardcode machine names or host IPs in code.
8. **Project orientation by construction.** Every project maintains `Problem Statement -> Goals -> Initiatives -> Causal Chains`.

## Trunk-Based Landing (`software_forge` repos using `.land/`)
<!-- Omit this section for `operational_no_repo` projects. -->
There is no human PR review; the gates in `.land/land.conf` are the reviewer.
- **Worktrees:** Make every change in a dedicated worktree (`<worktree_cmd>`). Never edit on `main` directly; start from `git fetch origin && git rebase origin/main`.
- **One lander:** Commit locally and land with `.land/land-direct`. Never open a PR, never push a branch, and never force-push `main`.
  - Exit `11`: rebase conflict—resolve in your worktree and run `.land/land-direct` again.
  - Exit `17`: `main` moved while validating—nothing landed; run `.land/land-direct` again.
  - Exit `12`: protected path refusal.
  - Exit `13`: a gate failed.
- **Gates:** `<LAND_TEST_CMD>` runs on the rebased commit before push. Releases run `.land/tool/bin/land-release --rc` (`<LAND_RC_CMD>`).
- **Protected paths (`.land/*`, `.lung/*`):** Read-only in worker jails. Never patch `.land/` or `.lung/` locally; file upstream issues for framework bugs and consume fixes via signed pin bumps in `.land/pins.lock`.
- **Red `main`:** Never hotfix directly on `main`. Revert the offending commit (`git revert`), reproduce in a new worktree, and land the fix.
- **Escalation:** Decide everything reversible yourself and log it. Escalate only irreversible or high-consequence actions (constitutive floors, deleting data/history, spending past caps, secrets, or actions outside this repo) in one line and stop.

## Live Model Calls & Process Hygiene
- Signal only processes you started yourself in the same command; never `pkill -f` or `killall` with a pattern.
- Never test components that spawn agents against a live paid model without hard caps (`LUNG_MAX_TASKS`, `LUNG_CALLS_PER_HOUR`, and a `timeout`).
- Check build/command success (`&&`, not `;`) before running outputs.

## Context Economy
- Keep prompts prefix-stable; store large outputs out of line as pointers and read back with `recall`.

## Lean-Extended Domain Specs (Optional)
<!-- Include this section ONLY if this repository authors domain `spec/` modules in Lean 4. Remove for TypeScript/SQL-only apps. -->
- **Core first, then family, then product:** Use Lean `Init`/`Std` first (`Rat`, `List.mergeSort`, `Std.Time`), then vendored `vbm-*` libraries under `vendor/`, keeping only domain-specific specs in this repo.
- **Pure Lean & `wasm32` compatibility:** Write domain `spec/` modules over `Init` + `vbm-json` (never `Lean.Data.Json`) so binaries and `wasm32` gateway handlers stay slim.
- **Zero forbidden constructs:** Never use `sorry`, `admit`, new `axiom`, `unsafe`, or `[implemented_by]`/`[csimp]` without an equivalence proof. Decompose hard proofs; never weaken statements or gates.
- **Non-vacuity witnesses:** Every conditional theorem must include a concrete `decide`/`simp` example showing its hypothesis can hold.

## Layout
`<repo_layout>`
<!-- Example:
`service.json` (ServiceDecl) · `.land/` (vbm-land, protected) · `.lung/` (pinned framework runtime, protected) · `pool/migrations/` (pgroll) · `ui/` (Svelte 5 / ui-sdk) · `.agents/skills/` (domain skills)
-->
```

---

## 4. Exclusion Checklist (What Never Goes into an App `AGENTS.md`)

When auditing or generating an app's `AGENTS.md`, verify that **none** of the following `lung`-internal items appear:

1. **Toolchain & C substrate:** `mise.toml` Lean 4.35.0 tarball instructions, `substrate/http.c` OpenSSL details, `scripts/build-all.sh`, or `vendor/`'s 9 internal `lung` libraries (`vbm-simd`, `vbm-json`, `vbm-llm`, `vbm-journal`, `vbm-context`, `vbm-work`, `vbm-orchestrator`, `vbm-dispatcher`, `land-ledger`) unless the app explicitly vendors them as a Lean-extended app.
2. **Self-hosting verification metrics:** `scripts/scoreboard.sh`, `ClosureGate`, `docs/verified-map.md`, `0.28` handler-ratio / unspecified-mass targets, `scripts/cgate.py`, or `lung-check` suite registry rules.
3. **`lung`-internal scripts & ledgers:** `scripts/tier1.sh`, `scripts/tier1-clean`, `scripts/regen-maps.sh`, `scripts/lean-affects.sh`, `docs/proof-ledger.md`, `docs/trust-ledger.md`, `docs/temporary.md`, `docs/worker-brief.md`, or `scripts/protected-paths.txt`.
4. **Legacy `lung` migration notes:** References to `scripts/land-direct` retiring in stage 2, `protected-set.sh`, or retired `chief`/`steward` code paths.
5. **Blanket ban on naming the product:** `lung` itself is generic and cannot name a product or forge in `spec/`/`impl/`/`scripts/`; an app's own domain specs and `AGENTS.md` *do* name the app's domain concepts (while still forbidding machine names, host IPs, and secrets).

---

## 5. Instruction Stacking & Non-Repo Apps

- **Path-chain stacking (`Lung.Instructions`):** In a repository, agents read every `AGENTS.md` along the path from the repo root down to the working directory, and resolve skills from `.agents/skills/*/SKILL.md` (closest skill of a given name wins). Keep the root `AGENTS.md` concise and place subdirectory-specific rules (e.g., `ui/AGENTS.md` or `pool/migrations/AGENTS.md`) in nested `AGENTS.md` files.
- **Apps without a repository (`operational_no_repo`):** Projects with `repository = null` in `ServiceDecl` omit the **Trunk-Based Landing** section entirely; their orientation lives in the project's `charters` row, memory banks, and `.agents/skills/` bundle.
