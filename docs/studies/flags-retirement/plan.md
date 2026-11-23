# Flag Retirement Plan (Decision 0081)

Status: execution plan (2026-11-22; updated 2026-11-23 for evidence-gated shadow exits per `docs/studies/shadow-gates.md`), implementing `docs/decisions/0081-no-feature-flags.md` ("No feature flags").
Source inventory: `docs/studies/flags-audit/` (`flags-env.md`, `flags-profile.md`, `shadow-unwired.md`, `README.md`, `slices.md`), `docs/temporary.md`, `docs/limits.md`.

**The owner's ruling:** feature flags are banned; a feature is used or it is not; a change that replaces something removes it. No verdict in this plan may be "leave it". Every switch in the audit (`LUNG_*` environment switches, host-profile switches, shadow modes) and every unwired spec module receives exactly one of five verdicts:
- **(a) KEEP AS DATA**: configuration value or operator policy data, not a switch between two implementations (names the table or profile holding it).
- **(b) TURN ON AND DELETE THE OFF PATH**: wanted behaviour; names the code/docs/tests deleted.
- **(c) DELETE THE FEATURE**: not wanted or never adopted; names the code, spec, and tests deleted.
- **(d) HARNESS SEAM**: test substitution of a boundary or explicit CLI opt-out/subcommand; stays, named.
- **(e) WIRE THE UNWIRED MODULE AND DELETE WHAT IT REPLACES** (or **DELETE THE UNWIRED MODULE**).

---

## 1. Owner Decisions Required Before Flipping Off-in-Fleet Switches

Where a switch is **OFF** in the running fleet (or unknown because `~/.lung/host.json` / `fleet-ops` profiles are external to this repo) and turning it on changes live runtime behaviour (memory, telemetry, call progress, OAuth/Copilot route, judge promotion, steward, mesh), the slice is **separated and marked `[OWNER]`** in `slices.md`. Each requires the following measured comparison or explicit owner word before it is turned on:

1. **Judge Progress Shadow (`judge_shadow_model`, `judge_shadow_timeout_ms`, `judge_thresholds`)** — *Slice R-O1 / R-O2*
   - **What is compared & typed function:** `{"round": ...}` + `{"end": ...}` records in `judgments.jsonl` (post-`JudgeRound` format), computed by `LungSpec.JudgeReport.reportOf` (`lung-judge-report`).
   - **Decisive / futile criterion:** Shadow runs continuously until the owner-configured sample floor of judged tasks is reached AND band dominance is resolved (`JudgeShadow.sampleAnswer` = 0.33 falls inside `300/700`). **Promote** (`decisionOf`) iff shadow wrong-stops (`would_decide = stuck` that `landed`) <= Judge wrong-stops AND shadow right-stops (`would_decide = stuck` that `blocked`) >= Judge right-stops. **Delete / futile** if zero disagreements/information after the sample floor, worse wrong/right stops, or zero shadow records emitted across active rounds while enabled.
   - **Raised to owner & when:** The system posts a self-addressed message raising a `DecisionCard` (showing sample count, wrong-stops, right-stops, and recommended action) the moment the criterion is decisive or futile; silence is never approval. Missed-rescue live arm is an explicit owner decision.
2. **Latency-Adaptive Call Progress (`LUNG_CALL_PROGRESS`)** — *Slice R-O3*
   - **What is compared & typed function:** `{"call_progress": ...}` (`CallProgress.Record.toJson`) joined with `{"end": ...}` outcomes in `judgments.jsonl`, computed by a typed join (`CallProgressReport`) comparing `providerStall` blocks and false-stuck retries against baseline.
   - **Decisive / futile criterion:** Runs continuously once enabled on 1+ pool hosts until the owner-configured watched-call sample floor is met. **TURN ON AND DELETE THE OFF PATH** (delete `LUNG_CALL_PROGRESS` and fixed-timeout `providerStall` path) iff `providerStall` blocks drop AND false-stuck retries stay within the owner-configured budget (`< 5%` of watched calls); **DELETE** (`CallProgress`) if `providerStall` does not drop, false-stuck exceeds budget, or zero `call_progress` records are emitted while enabled.
   - **Raised to owner & when:** System posts a self-addressed message raising a `DecisionCard` with the comparison metrics and recommended action the moment the criterion is decisive or futile; silence is never approval.
3. **Memory Integration (`LUNG_MEMORY`, `memory`, `MemoryBlock`)** — *Slice R-O4*
   - **What is compared & typed function:** `memory.recall_judged`, `memory.helped`, `memory.cost`, and `{"end": ...}` records, computed by `MemoryMeasure.Tally` (planned in `docs/decisions/0076-memory-is-judged-and-reflective.md`).
   - **Decisive / futile criterion:** Blocked by `0076` until judged recall (`MemoryNote`, `MemoryRecallJudge`, `MemoryMeasure`) and reflective retain with staging (`MemoryRoute`, `MemoryReflect`, `MemoryStage`, `MemoryPromote`) land and wire in shadow mode. Runs continuously until the owner-configured sample floor is met; **enable** iff `injectedHelped` precision meets owner threshold, `skippedHelped` is bounded, land rate and latency do not regress, and `memory.cost` stays within allowance; **delete** if precision/cost/latency fails or zero `helped` signal appears after sample floor.
   - **Raised to owner & when:** System posts a self-addressed message raising a `DecisionCard` with the `MemoryMeasure` tally and recommended action the moment evidence is decisive or futile; silence is never approval. Once enabled by the owner, `LUNG_MEMORY` env switch is deleted (`LUNG_MEMORY_PROFILE` data presence suffices, or `memory` host-profile data is required/absent per host).
4. **Telemetry Spool & ClickHouse Sink (`telemetry`, `telemetry.sink`, `TickEvent`, `ScoreboardFormat`)** — *Slice R-O5*
   - **Precondition to require:** `fleet-ops` provisions writable non-tmpfs `spool_dir`, `tenant`, ClickHouse store, `lung-telemetry migrate`, and `lung-telemetry ship` systemd units on all pool hosts. Once live, **TURN ON AND DELETE THE OFF PATH** (`telemetry` required in `host.json`; `telemetry.sink` required with exit 2 on `lung-telemetry ship` instead of silent exit 0).
5. **Mesh Addressing & Identities (`addressed`, `identities`, `LUNG_IDENTITY`, `LUNG_AGENT_PROFILE`, `Gateway`, `Lanes`, `SendId`, `SendTool`, `MeshMigration`, `MemoryPort`, `Delivery`)** — *Slices R-O6, R-O7*
   - **Precondition for `addressed`:** Confirm all 5 pool hosts run current `lung-dispatch` (cross-host protocol hazard if an older host claims an addressed item as nameless); then **TURN ON AND DELETE THE OFF PATH** (`addressed` flag removed, `AddressedRows.filter` unconditional).
   - **Precondition for `identities`:** `addressed` is on everywhere, `$LUNG_MESH` with `identities` is rolled in `fleet-ops`, and a canary `to` item succeeds on all 5 pool hosts; then wire `Gateway`, `Lanes`, `SendId`, `SendTool`, `Delivery`, contract `MeshMigration`/`MemoryPort`, and delete `identities`, `LUNG_IDENTITY`, `LUNG_AGENT_PROFILE`.
6. **Copilot OAuth Route (`oauth_dir`)** — *Slice R-O8*
   - **Precondition:** Owner confirms whether Copilot OAuth login stays supported on hosts without API keys. If yes: **KEEP AS DATA** (host credential-store port in `host.json`, never a rollout flag). If retired: **DELETE THE FEATURE** (`oauth_dir`, `LUNG_OAUTH_DIR`, `CopilotLogin`, `Copilot.lean`).
7. **Systemd Scope Companion Tightening (`scope_bind_unit`, `orphan_scope_grace_s`)** — *Slice R-O9*
   - **Precondition:** `fleet-ops` declares `lung-pool-loop.service` and `orphan_scope_grace_s` on all pool hosts. Once live, require both keys whenever `scope_slice` is set (deleting the silent unbound/no-sweep off-branches).
8. **Project Steward Shadow (`Backlog`, `StewardPlan`, `Health`, `Metrics`)** — *Slice R-O10*
   - **What is compared & typed function:** `steward_shadow_proposals` joined against oversight actions, `lung.outcome`, and `lung.snapshot`, computed by the typed `0053` comparison function (`StewardMeasure`, landing with `mt-steward-shadow`).
   - **Decisive / futile criterion:** Runs continuously read-only until the owner-configured rated-wake sample floor is met; **promote to assisted** iff idle-capacity-with-ready-backlog hours = 0, file-key conflicts = 0, over-budget submissions = 0, missed must-asks = 0, and agreement rate >= owner threshold; **delete** if repeated conflicts/must-ask violations occur or zero agreement improvement appears after sample floor.
   - **Raised to owner & when:** System posts a self-addressed message raising a `DecisionCard` with the `0053` measures and recommended action the moment evidence is decisive or futile; silence is never approval.
9. **Cloud Tenanted Deployment (`Deployment`, `Tenant`)** — *Slice R-O11*
   - **Precondition:** Owner schedules first tenanted cloud deployment (`docs/studies/cloud-schema`) or explicitly defers it via `DecisionCard`; if deferred/cancelled, **DELETE THE UNWIRED MODULE** (`Deployment`, `Tenant`).

---

## 2. Summary Counts & Expected Deletions

| Surface | Total Audited | (a) KEEP AS DATA | (b) TURN ON & DELETE OFF PATH | (c) DELETE FEATURE | (d) HARNESS SEAM / CLI MODE | (e) WIRE OR DELETE UNWIRED |
|---|---:|---:|---:|---:|---:|---:|
| Environment switches (`LUNG_*`) | **32** | 1 (`LUNG_CACHE` -> `Route`) | 6 (`LUNG_OUTCOMES`, `LUNG_TASK_OUTCOME`, `LUNG_SESSION`, `LUNG_SPEND`, `LUNG_REASONING_LOG`, `LUNG_REQUIRE_SIG`) | 16 (5 live + 11 dead/retired incl. `LUNG_TASK_SESSION`, `LUNG_CALL_PROGRESS` if unpromoted) | 8 (`LUNG_REPLY_ENDS_ROUND`, `LUNG_REVIEWER`, `LUNG_ORIENT`, `LUNG_SKILLS`, `LUNG_GATE_CACHE`, `LUNG_SELECT`, `LUNG_ALLOW_MAIN_COMMIT`, `LUNG_CRASH_AFTER`) | 1 (`LUNG_MEMORY` -> `0076` owner gate) |
| Host-profile keys (`host.json`) | **21** | 6 (`claim_reserve_gb`, `scope_slice`, `oauth_dir`, `fleet_auto_retry_kinds`, `fleet_alert_window_seconds`, `judge_thresholds` if kept) | 7 (`addressed`, `stage_timing`, `telemetry`, `telemetry.sink`, `scope_bind_unit`, `orphan_scope_grace_s`, `identities`) | 7 (6 dead keys + `judge_shadow_model`/`judge_shadow_timeout_ms` if unpromoted) | 0 | 1 (`memory` -> `0076` owner gate) |
| Shadow modes (with code) | **2** | 0 | 0 | 1 (`LUNG_WAKE_SHADOW` docs) | 0 | 1 (`judge_shadow_model` -> promote or delete) |
| Unwired `spec/` modules | **58** | 0 | 0 | 36 (9,020 spec lines + ~1,400 suite lines) | 0 | 22 (`Laws`, `Liveness`, `Ledger` kept as proofs/register; 19 awaiting wiring/deletion) |
| **Total** | **113** | **7** | **13** | **60** | **8** | **25** |

*(Note: `LUNG_CALL_PROGRESS` and `judge_shadow_model` appear in the counts above under their tentative resolution buckets; their exact outcome depends on the evidence-gated owner decision in Section 1 and `docs/studies/shadow-gates.md`.)*

**Expected lines and files removed across all retirement slices:**
- **Pure immediate deletions (Phases 1 & 3):**
  - **36 unwired spec modules:** **9,020 lines** of `spec/LungSpec/*.lean` across **36 files**, plus **11 test/check suites** (~**1,400 lines** in `impl/Lung/*Check.lean`: 9 chief suites + `SignCheck` + `LanderCheck`), plus `docs/queue.md` retired section and regenerated `docs/proof-ledger.md`.
  - **16 deleted env switches + 6 dead profile keys + `LUNG_BUDGET`:** ~**650–900 lines** across `spec/`, `impl/`, `scripts/`, `pool/`, and `docs/`.
- **Turn-on-and-delete-off-path promotions (Phase 2):**
  - `LUNG_OUTCOMES`, `LUNG_TASK_OUTCOME`, `LUNG_SESSION`, `LUNG_TASK_SESSION`, `LUNG_SPEND`, `LUNG_BUDGET`, `stage_timing`, `addressed`, `LUNG_REASONING_LOG`, `LUNG_REQUIRE_SIG`: ~**500–750 lines** of off-branch code, spec theorems for the off-path, and off-path test cases removed across ~**20 files**.
- **Harness-seam / CLI-mode conversions (Phase 4):**
  - ~**150–250 lines** of ambient `IO.getEnv` flag plumbing removed across ~**10 files**.
- **Conditional owner-gated deletions (if unpromoted/unwired):**
  - Up to **21 additional unwired spec modules** (~**8,121 lines** in `spec/LungSpec/*.lean`) if their wiring/measurements fail or miss deadlines.
- **Total expected guaranteed reduction (excluding conditional owner-gated items):** ~**67–75 files deleted** (36 spec + 11 check suites + obsolete docs/scripts) and ~**11,700–12,300 lines deleted** across `spec/`, `impl/`, `scripts/`, `pool/`, and `docs/`.

---

## 3. Complete Verdict Table

### 3.1 Environment Switches (`LUNG_*`, 32 audited in `flags-env.md`)

| # | Switch | Verdict | Evidence (Code & Decisions) | What Changes / Deletes |
|---|---|---|---|---|
| 1 | `LUNG_OUTCOMES` | **(b) TURN ON AND DELETE THE OFF PATH** | `impl/Lung/Roles.lean:74,121`, `LungSpec.Outcome.enabled`, `WorkLaunch.seams`; `0020`, `0081`. Already on in all pool runs. | Make typed-outcome (`finish`) default ON in `lung-agent` (off only for `lung-agent review`); delete `LUNG_OUTCOMES`, `Outcome.enabled`, `RolesRead.outcomesOf` off-branch, and off-path cases in `scripts/test_outcome.sh`. |
| 2 | `LUNG_TASK_OUTCOME` | **(b) TURN ON AND DELETE THE OFF PATH** | `scripts/task:100,120,127`, `WorkLaunch.seams`; `issue #143`, `0081`. Already hardcoded `"1"` in pool. | Make typed-outcome commit gating unconditional in `scripts/task`; delete `LUNG_TASK_OUTCOME` from `scripts/task`, `WorkLaunch.seams`, `WorkEnv`, `WorkPlanCheck`, `WorkEnvCheck`. |
| 3 | `LUNG_SESSION` | **(b) TURN ON AND DELETE THE OFF PATH** | `impl/Lung/CoreMain.lean:216`, `Roles.lean:120`, `LungSpec.SessionRound.on`, `WorkEnv.agentEnv`; `0030`, `0081`. Already on in pool. | Make session mode unconditional for solo tasks in `lung-work` and `scripts/task` (or `--session` CLI flag for `lung-agent` if non-session CLI invocations remain); delete `LUNG_SESSION`, `SessionRound.on`/`enabled` off-path, `WorkEnv.sessionMembers`, `WorkLaunch.strip` session exception, and off-path tests in `scripts/test_session.sh`. |
| 4 | `LUNG_TASK_SESSION` | **(c) DELETE THE FEATURE** *(with #3)* | `scripts/task:123,127`, `WorkLaunch.lean:212`. Companion switch to `LUNG_SESSION`. | Delete `LUNG_TASK_SESSION` from `scripts/task`, `WorkLaunch.seams`, `WorkLaunchCheck`, `WorkEnvCheck`, `scripts/test_task.sh`, `scripts/test_work.sh`. |
| 5 | `LUNG_SPEND` | **(b) TURN ON AND DELETE THE OFF PATH** | `impl/Lung/Limits.lean:85`, `Spend.lean:112`, `LungSpec.SpendRun`, `WorkEnv.lean:275`; `0032`, `docs/temporary.md`, `0081`. Already on in pool; `LUNG_BUDGET` is marked temporary. | Enable exact-dollar accounting unconditionally when fuse/prices are supplied; delete `LUNG_SPEND`, `LUNG_BUDGET`, `SpendRun.on`, `settingsOf_off`, `budget` cost-unit fallback in `RoleGuard`/`RunLimits`, `docs/temporary.md` `LUNG_BUDGET` row, `scripts/test_spend.sh` off-path, and `scripts/golden/cli.txt` off-line. |
| 6 | `LUNG_REASONING_LOG` | **(b) TURN ON AND DELETE THE OFF PATH** | `impl/Lung/Store.lean:103`; `0021`, `0081`. On everywhere by default (`!= "0"`). | Make reasoning log unconditional in `Store.lean`; delete `Store.enabled` env check and any `=0` test branch. |
| 7 | `LUNG_REQUIRE_SIG` | **(b) TURN ON AND DELETE THE OFF PATH** | `impl/Lung/Jnl.lean:113`, `Sign.lean`, `LungSpec.JnlRead.requireSig`. | Require signed journals by default in `lung-agent` (with `--no-sig` CLI seam for unsigned test fixtures per `0081`); delete `LUNG_REQUIRE_SIG` and `JnlRead.requireSig`. |
| 8 | `LUNG_EDIT_STEER` | **(c) DELETE THE FEATURE** | `impl/Lung/Roles.lean:144`, `RolesRead.editSteerOn`, `spec/LungSpec/EditSteer.lean` (81L), `scripts/test_edit_steer.sh`. 16 days old, zero recorded measurements, no owner. | Delete `LUNG_EDIT_STEER`, `RolesRead.editSteerOn`, `Env.editSteer`, `EditSteer.lean`, and `scripts/test_edit_steer.sh`. |
| 9 | `LUNG_FINISH_JAIL_TESTS` | **(c) DELETE THE FEATURE** | `scripts/gate-finish.py:105`. Legacy rollback toggle from 2026-11-06; `git revert` is the rollback (`0081`). | Delete `LUNG_FINISH_JAIL_TESTS` branch and `scripts/gate-finish-outside.txt` if unused. |
| 10 | `LUNG_LIMITS_DEBUG` | **(c) DELETE THE FEATURE** | `impl/Lung/Limits.lean:76`. Ad-hoc debug stderr printf from 2026-11-02, no spec. | Delete the `if (← IO.getEnv "LUNG_LIMITS_DEBUG").isSome` line in `Limits.lean`. |
| 11 | `LUNG_PY_RESUME` | **(c) DELETE THE FEATURE** | `impl/Lung/CoreMain.lean:132`, `RoleSetup.staleNamespace`, `scripts/test_core.sh:38-41`. Resume is via `--recover` / `--continue`. | Always clear stale python namespace on fresh run; delete `LUNG_PY_RESUME`, `RoleSetup.staleNamespace` env param, and `scripts/test_core.sh` resume-env test. |
| 12 | `LUNG_KEEP_RUN=off` | **(c) DELETE THE FEATURE** | `impl/Lung/WorkMain.lean:83`, `ServeMain.lean:202`, `ServePlan.lean:53`, `scripts/task:154`. | Delete `=off` special case in `ServePlan.keepDir`, `ServePlanCheck`, and `scripts/task` docs; keep `LUNG_KEEP_RUN` only as a directory path (data) or derive from `LUNG_HOME`. |
| 13 | `LUNG_BASE_PROBE` | **(c) DELETE THE FEATURE** | `spec/LungSpec/Feasibility.lean:82` only; zero `impl/`/`scripts/` readers. | Delete `LUNG_BASE_PROBE` / `probeCmd` from `Feasibility.lean`. |
| 14 | `LUNG_JAIL_NET` | **(c) DELETE THE FEATURE** | `spec/LungSpec/RoleSetup.lean:116` only; zero `impl/`/`scripts/` readers. | Delete `LUNG_JAIL_NET` from `RoleSetup.lean`. |
| 15 | `LUNG_LAND=mock` | **(c) DELETE THE FEATURE** | `spec/LungSpec/WorkOutcome.lean:74`, `impl/Lung/WorkOutcomeCheck.lean`. Mirrors deleted `pool/claim` bash script. | Delete `LUNG_LAND` parameter and mock branch from `WorkOutcome.lean` and `WorkOutcomeCheck.lean`. |
| 16 | `LUNG_LEDGER_WRITE` | **(c) DELETE THE FEATURE** | `spec/LungSpec/Asks.lean:11,95` only. Retired chief (`0049`). | Delete with `spec/LungSpec/Asks.lean`. |
| 17 | `LUNG_REVIEW_ENFORCE` | **(c) DELETE THE FEATURE** | `spec/LungSpec/WorkSteps.lean:261`, `pool/README.md:13`. Retired `pool/claim` switch. | Delete from `WorkSteps.lean`, `pool/README.md`, and `docs/pool-hosts.md`. |
| 18 | `LUNG_STEWARD_CMD` | **(c) DELETE THE FEATURE** | `spec/LungSpec/ChiefEntry.lean:96`. Retired chief (`0049`). | Delete with `spec/LungSpec/ChiefEntry.lean`. |
| 19 | `LUNG_QUEUE=off` | **(c) DELETE THE FEATURE** | `impl/Lung/Instances.lean:25`, `LungSpec.Off.isOff`, `ChiefSettle.lean`. Env var cannot toggle a running daemon; `queue.off`/`pool.off` file is used. | Delete `LUNG_QUEUE` env check from `Instances.lean` and `Off.lean` (keep `$LUNG_HOME/queue.off` file check). |
| 20 | `LUNG_AGENT_PROFILE` | **(e) WIRE OR DELETE** *(with `identities`)* | `spec/LungSpec/LaunchRoute.lean`, `scripts/test_work.sh`; nothing in `lung-agent` reads it. | Wire in `lung-agent` when `identities` is promoted in mesh slice, or delete with `identities` if mesh slice is cancelled. |
| 21 | `LUNG_IDENTITY` | **(e) WIRE OR DELETE** *(with `identities`)* | `spec/LungSpec/LaunchRoute.lean`, `scripts/test_work.sh`; nothing in `lung-agent` reads it. | Wire in `lung-agent` when `identities` is promoted in mesh slice, or delete with `identities` if mesh slice is cancelled. |
| 22 | `LUNG_CALL_PROGRESS` | **(b) or (c) [OWNER]** | `impl/Lung/Llm.lean:138`, `spec/LungSpec/CallProgress.lean` (427L). Added 2026-11-22. | `[OWNER]` Run continuous live shadow/watch until `CallProgressReport` is decisive (`DecisionCard` raised); **TURN ON AND DELETE OFF PATH** (delete fixed-timeout `providerStall` & `LUNG_CALL_PROGRESS`) if `providerStall` drops and false-stuck <5%, else **DELETE** `CallProgress.lean` & `Llm.lean` hook. |
| 23 | `LUNG_MEMORY` | **(e) [OWNER]** *(per `0076`)* | `impl/Lung/CoreMain.lean:36`, `spec/LungSpec/MemoryWiring.lean:42`, `scripts/test_core_recover.sh`. Off per `0076`. | `[OWNER]` Blocked by `0076` (judged recall + reflective retain + evidence-gated `MemoryMeasure` `DecisionCard`). Once live, delete `LUNG_MEMORY` switch and key off `LUNG_MEMORY_PROFILE` data presence (or delete memory feature if `0076` is cancelled). |
| 24 | `LUNG_CACHE` | **(a) KEEP AS DATA** | `CoreMain.lean:293`, `Limits.lean`, `Llm.lean`, `CacheMark`; `0002`, `docs/limits.md`. Route property (`breakpoint`), not a rollout flag. | Move from `WorkEnv` env var into `Lung.Models.Route` / route data; delete `LUNG_CACHE` env plumbing. |
| 25 | `LUNG_REPLY_ENDS_ROUND` | **(d) HARNESS SEAM / CLI MODE** | `Env.lean`, `Roles.lean:145`, `SessionRound.replyEndsIO`; `0081`. Distinct operational mode (chat vs coding). | Replace `LUNG_REPLY_ENDS_ROUND` env var with `lung-agent chat` subcommand / CLI flag (`0081`); delete env reader. |
| 26 | `LUNG_REVIEWER` | **(d) HARNESS SEAM / CLI MODE** | `CoreMain.lean:216`, `Roles.lean:71,137`, `ReviewTool.enabled`; `0031`, `0081`. Distinct operational mode (reviewer). | Replace `LUNG_REVIEWER` env var with `lung-agent review` subcommand (`0081`); delete env reader. |
| 27 | `LUNG_ORIENT` | **(d) HARNESS SEAM** | `impl/Lung/Instructions.lean:51`, `InstructionsCheck.lean:81`; `0081`. Test/golden minimal-prompt opt-out. | Replace `LUNG_ORIENT=0` env var with `--no-orient` CLI flag (`0081`). |
| 28 | `LUNG_SKILLS` | **(d) HARNESS SEAM** | `impl/Lung/Instructions.lean:32`, `InstructionsCheck.lean:53`; `0081`. Test/golden minimal-prompt opt-out. | Replace `LUNG_SKILLS=0` env var with `--no-skills` CLI flag (`0081`). |
| 29 | `LUNG_CRASH_AFTER` | **(d) HARNESS SEAM** | `impl/Lung/Roles.lean:100`, `CoreMain.lean:60`, `test_core_recover.sh`, `test_outcome.sh`; `0081`. Fault-injection test hook. | Replace `LUNG_CRASH_AFTER` env var with `--test-crash-after` CLI flag (`0081`). |
| 30 | `LUNG_GATE_CACHE` | **(d) HARNESS SEAM** | `impl/Lung/Check.lean:99`, `scripts/gate-cache.sh:79`. Test/RC cache bypass (`LAND_RC=1` / `--no-cache`). | Delete `LUNG_GATE_CACHE=off`; callers use `lung-check --no-cache` or `LAND_RC=1`. |
| 31 | `LUNG_SELECT` | **(d) HARNESS SEAM** | `scripts/tier1-clean:7,11`, `scripts/land-direct`. Lander-internal delta test selection seam. | Keep as lander seam (or rename to `LAND_SELECT` under `vbm-land`). |
| 32 | `LUNG_ALLOW_MAIN_COMMIT` | **(d) HARNESS SEAM** | `scripts/githooks/pre-commit:7`. Maintainer escape hatch (equivalent to `git commit --no-verify`). | Delete in favour of `git commit --no-verify` (or keep documented as hook seam). |

### 3.2 Host-Profile Keys (`host.json`, 21 audited in `flags-profile.md`)

| # | Key | Verdict | Evidence (Code & Decisions) | What Changes / Deletes |
|---|---|---|---|---|
| 1 | `addressed` | **(b) TURN ON AND DELETE THE OFF PATH [OWNER]** | `DispatchTickPlan.lean`, `AddressedRows.lean`, `DispatchTick.lean`; `today_item_decodes_unchanged`. | `[OWNER]` Confirm all 5 hosts run current `lung-dispatch`; make `AddressedRows.filter` unconditional and delete `addressed` switch from `DispatchTickPlan.readProfile`. |
| 2 | `stage_timing` | **(b) TURN ON AND DELETE THE OFF PATH** | `PoolEvent.lean:205` (`stageTimingOn`), `WorkMain.lean`. Purely additive 6 ints from clocks already read. | Emit `stagesS` unconditionally in `WorkMain`; delete `PoolEvent.stageTimingOn` and `stage_timing` key. |
| 3 | `claim_reserve_gb` | **(a) KEEP AS DATA** *(required)* | `DispatchTickPlan.lean`, `DispatchHostRead.lean` (`reserveOk`), `DispatchHost.lean`; `docs/limits.md`. Prevents `systemd-oomd` kills. | Require `claim_reserve_gb` in `DispatchTickPlan.readProfile` (`0` for explicit opt-out, `5` on current pool hosts) instead of silent `absent = off`. |
| 4 | `work` | **(c) DELETE THE FEATURE** | Zero code readers (`pool/claim` deleted); docs/docstrings only (`docs/pool-hosts.md`, `DispatchTickPlan.lean`). | Delete `work = 1` from `docs/pool-hosts.md` and `DispatchTickPlan.lean` docstring. |
| 5 | `serve` | **(c) DELETE THE FEATURE** | Zero code readers (`pool/loop` runs `lung-serve` unconditionally); docs/docstrings only. | Delete `serve = 1` from `docs/pool-hosts.md` and `DispatchTickPlan.lean` docstring. |
| 6 | `review_enforce` | **(c) DELETE THE FEATURE** | Zero code readers; `pool/README.md` and `WorkProfile.lean` docstring only. | Delete from `pool/README.md` and `WorkProfile.lean` docstring. |
| 7 | `dispatch` | **(c) DELETE THE FEATURE** | Zero code readers; `WorkProfile.lean` docstring only. | Delete from `WorkProfile.lean` docstring. |
| 8 | `supervise` | **(c) DELETE THE FEATURE** | Zero code readers; `WorkProfile.lean` docstring only. | Delete from `WorkProfile.lean` docstring. |
| 9 | `orchestrate` | **(c) DELETE THE FEATURE** | Zero code readers; `WorkProfile.lean` docstring and `docs/fleet-operations.md`. | Delete from `WorkProfile.lean` docstring and `docs/fleet-operations.md`. |
| 10 | `identities` | **(b) TURN ON AND DELETE THE OFF PATH [OWNER]** | `DispatchTickPlan.lean`, `LaunchRoute.lean`, `DispatchTick.lean`, `WorkMain.lean`. Mesh step 2. | `[OWNER]` After `addressed` is on everywhere and canary `to` succeeds on all 5 hosts, make identity routing unconditional and delete `identities` switch. |
| 11 | `judge_shadow_model` (+ `judge_shadow_timeout_ms`) | **(e) or (c) [OWNER]** | `JudgeShadow.lean`, `OrchestrateJudge.lean`, `JudgeRound.lean`, `JudgeReport.lean`. Zero live comparisons in repo. | `[OWNER]` Enable across pool hosts; run continuously until `lung-judge-report` raises a decisive/futile `DecisionCard`; promote `decisionOf` and delete keys, or delete `JudgeShadow` + keys. |
| 12 | `judge_thresholds` | **(a) KEEP AS DATA** *(or (c) if shadow deleted)* | `JudgeRound.lean`, `OrchestrateJudge.lean`. Calibrated thresholds for Judge/shadow reading. | Keep as pure `host.json` / Judge data if Judge thresholds are tuned, or delete with `JudgeShadow` if unused. |
| 13 | `memory` | **(e) [OWNER]** *(per `0076`)* | `WorkProfile.lean`, `WorkPlan.lean`, `WorkMain.lean`. Off per `0076`. | `[OWNER]` Blocked by `0076` (judged recall + reflective retain + `MemoryMeasure`). Once validated, roll `memory` config data to hosts (or delete `WorkProfile.memoryOf` / `WorkPlan.memoryMembersOf` if cancelled). |
| 14 | `telemetry` | **(b) TURN ON AND DELETE THE OFF PATH [OWNER]** | `TelemetryLifecycle.lean`, `ServeMain.lean`, `WorkMain.lean`. Needs `spool_dir` + `tenant` in `fleet-ops`. | `[OWNER]` Once `fleet-ops` provisions `spool_dir` and `tenant` on all pool hosts, require `telemetry` in `host.json` and delete the `false`/absent off-branch. |
| 15 | `telemetry.sink` | **(b) TURN ON AND DELETE THE OFF PATH [OWNER]** | `TelemetryShip.lean`. Needs ClickHouse + systemd unit in `fleet-ops`. | `[OWNER]` Once ClickHouse ingest is live, require `telemetry.sink` when `lung-telemetry ship` runs (exit 2 if missing, deleting silent exit 0). |
| 16 | `scope_slice` | **(a) KEEP AS DATA** | `ServeRun.lean`, `ServePlan.lean`, `ServeMain.lean`; `0051`. Host capability data (`null` only where no `systemd --user` bus exists). | Keep as host-profile data in `host.json` (`null` explicit in non-systemd tests/containers). |
| 17 | `scope_bind_unit` | **(b) TURN ON AND DELETE THE OFF PATH [OWNER]** | `ServeRun.lean`, `ServePlan.lean`, `ServeMain.lean`; `0051`. Prevents 4h orphan scopes. | `[OWNER]` Once `fleet-ops` declares `lung-pool-loop.service` on all pool hosts, require `scope_bind_unit` whenever `scope_slice` is set. |
| 18 | `orphan_scope_grace_s` | **(b) TURN ON AND DELETE THE OFF PATH [OWNER]** | `ServeRun.lean`, `ScopeSweep.lean`, `ServeMain.lean`; `0051`. | `[OWNER]` Once `fleet-ops` sets `orphan_scope_grace_s`, require it whenever `scope_slice` is set (delete silent sweep-off branch). |
| 19 | `oauth_dir` | **(a) KEEP AS DATA** *(or (c) [OWNER])* | `WorkProfile.lean`, `WorkEnv.lean`, `Jail.lean`, `WorkMain.lean`. Host credential-store port. | `[OWNER]` Confirm Copilot OAuth stays; if yes, keep as `host.json` credential path data; if retired, delete `oauth_dir` and `CopilotLogin`. |
| 20 | `fleet_auto_retry_kinds` | **(a) KEEP AS DATA** | `FleetViewRun.lean`, `FleetProject.lean`, `PoolQueue.lean`. Operator policy data. | Keep as operator policy data in `host.json` (require explicit list when `fleet-view` runs). |
| 21 | `fleet_alert_window_seconds` | **(a) KEEP AS DATA** | `FleetViewRun.lean`, `FleetProject.lean`, `PoolQueue.lean`. Operator policy data. | Keep as operator policy data in `host.json` (require explicit `null`/number like `fleet_bucket_seconds`). |

### 3.3 Shadow Modes (2 with code in tree, audited in `shadow-unwired.md`)

| # | Shadow Mode | Verdict | Evidence (Code & Decisions) | What Changes / Deletes |
|---|---|---|---|---|
| 1 | `judge_shadow_model` (`JudgeShadow`, `JudgeRound`, `JudgeReport`, `OrchestrateJudge`, `OrchestrateJudgeCheck`, `lung-judge-report`, `mock_llm.py`) | **(e) or (c) [OWNER]** | `shadow-unwired.md` §2.1. 1 live shadow mode in 7 files; 0 comparisons recorded. | `[OWNER]` Enable on all pool hosts; run continuously until `lung-judge-report` raises a decisive/futile `DecisionCard`; promote `decisionOf` and delete `judge_shadow_model`, or delete `JudgeShadow`, `shadowStep`, `OrchestrateJudge` shadow hook, and keys. |
| 2 | `LUNG_WAKE_SHADOW` | **(c) DELETE THE FEATURE** | `docs/queue.md` retired section only; chief/steward retired in `0049` (`1277054`). | Delete the `LUNG_WAKE_SHADOW` section and retired text from `docs/queue.md`. |

### 3.4 Unwired Spec Modules (58 audited in `shadow-unwired.md`)

#### A. Delete Unwired Modules — 36 modules (9,020 spec lines + 11 check suites ~1,400 lines)

| Group | Modules (Count, Lines) | Verdict | Evidence | What Deletes |
|---|---|---|---|---|
| Chief / Steward retired (`mt-mesh-delete-chief`) | `Asks` (430), `Away` (42), `ChiefCalls` (223), `ChiefEntry` (352), `ChiefLanded` (92), `ChiefPlan` (289), `ChiefSay` (149), `ChiefSettle` (352), `ChiefShow` (140), `Continuation` (91), `Ingress` (98), `OffGate` (14), `Projection` (201), `Reading` (185), `Records` (290), `Refusal` (320), `Say` (176), `Settle` (182), `Wake` (661) — **19 modules, 4,287 lines** | **(c) DELETE THE FEATURE** | Decision `0049` retired chief and steward; only `Preamble` (`chiefPreamble`/`stewardPreamble`) and their own `*Check` suites import them. | Edit `Preamble.lean` first; delete 19 spec files, 9 check suites (`AsksCheck`, `LandedCheck`, `ProjectionCheck`, `ReadingCheck`, `RecordsCheck`, `RefusalCheck`, `SayCheck`, `SettleCheck`, `ShowCheck`), `docs/queue.md` retired section; regenerate `docs/proof-ledger.md`. *(Keep live `LungSpec.Records` in `JsonRead` and `Refusal` in `CallGuard`/`PathGuard`.)* |
| First-week superseded designs | `Fence` (39), `Journal` (164), `Live` (428), `Mandate` (125), `ReasoningTier` (59), `Recovery` (186), `Speculation` (69), `Validator` (49), `Watchdog` (86) — **9 modules, 1,205 lines** | **(c) DELETE THE FEATURE** | Added 2026-11-01..06; superseded by `vbm-journal`, fenced SQL claim, and `lung-orchestrate`. `Validator`/`Watchdog` had "disposition pending" for 19 days. | Delete 9 spec files and regenerate `docs/proof-ledger.md` (removes `validator_attenuated`, `spawn_depth_bounded`, `settle_*`, `replay_*`, `deliver_*`, `one_writer`). |
| Superseded handler specs | `JournalSig` (155), `Lander` (257) — **2 modules, 412 lines** | **(c) DELETE THE FEATURE** | Superseded by `vbm-journal` (`driveSigned`) and `vbm-land` (`land-direct`); `scripts/land` is deleted. | Confirm Tier 1 does not call `lung-check --replay-land`, then delete `JournalSig.lean`, `Lander.lean`, `SignCheck.lean`, `LanderCheck.lean`. |
| Family library duplicates (`0062` rule of two) | `Parallel` (568), `RiskOrder` (340), `Schedule` (235), `Scoreboard` (529), `Strategy` (1,019) — **5 modules, 2,691 lines** | **(c) DELETE THE FEATURE** | General stewardship math (`0058`, `0059`); belongs in `vbm-scoreboard` (`0062`). Zero `impl/`/`pool/` callers. | Confirm `vbm-scoreboard` holds equal modules (or incubate there first), then delete all 5 spec files. |
| Unscheduled spawn-on-demand | `Spawn` (425) — **1 module, 425 lines** | **(c) DELETE THE FEATURE** | Decision `0057`; no wiring item or runtime needs spawning (`git log` preserves it). | Delete `spec/LungSpec/Spawn.lean`. |

#### B. Proofs / Register Modules — 3 modules (kept, not unwired code)

| Module (Lines) | Verdict | Evidence | What Changes |
|---|---|---|---|
| `Laws` (375), `Liveness` (336) | **(e) KEEP AS PROOFS OF WIRED `System`** | Theorem-only modules over wired `System` (`0007` §3); cost zero runtime code. | No code change; excluded from unwired-code check by theorem-only classification (no `def` of executable runtime code). |
| `Ledger` (generated) | **(e) KEEP AS GENERATED REGISTER** | Generated obligation register (`spec/LungSpec/Ledger.lean`). | Regenerated by `scripts/regen-maps.sh` as deleted modules are removed. |

#### C. Wire or Delete Unwired Modules — 19 modules (7,410 spec lines)

| Group | Modules (Count, Lines) | Verdict | Evidence | What Wires / Deletes |
|---|---|---|---|---|
| Script-replacement specs | `Affects` (439), `TaskVerify` (298) — **2 modules, 737 lines** | **(e) WIRE AND DELETE SHELL** | Pure specs of `scripts/lean-affects.sh` (`0048`) and `scripts/task` verify choice (`0043`). | Wire into `lung-check` verbs and delete the shell logic in `scripts/lean-affects.sh` / `scripts/task`, or delete both specs + suites. |
| Memory safety theorem | `MemoryBlock` (159) — **1 module, 159 lines** | **(e) WIRE INTO `MemoryWiring`** | `memory_cannot_prompt` theorem; only a comment in `MemoryWiring` names it. | Import `MemoryBlock` in `MemoryWiring`, or delete if unused. |
| Provider-reported cost | `ReportedUsage` (481) — **1 module, 481 lines** | **(e) WIRE OR DELETE** | Decision `0071` slices 7–10; no backlog item yet. | Wire into `Spend` (deleting unpriced/manual fallback where replaced), or delete. |
| Telemetry wiring | `ScoreboardFormat` (824), `TickEvent` (365) — **2 modules, 1,189 lines** | **(e) WIRE OR DELETE [OWNER]** | Queued `mt-tel-scoreboard-series`, `mt-tel-tick-event-wire`. | `[OWNER]` Land `mt-tel-scoreboard-series` (`scripts/scoreboard.sh` reads typed output) and `mt-tel-tick-event-wire` (dispatcher emits event), or delete. |
| Steward shadow & report | `Backlog` (796), `StewardPlan` (676), `Health` (557), `Metrics` (438) — **4 modules, 2,467 lines** | **(e) WIRE OR DELETE [OWNER]** | Queued `mt-steward-shadow` (`0053`), `mt-steward-report`. | `[OWNER]` Land `mt-steward-report` (`Health`, `Metrics`) and `mt-steward-shadow` + `0053` comparison (`Backlog`, `StewardPlan`); promote to assisted or delete all 4 when `DecisionCard` is raised. |
| Mesh wiring & migration | `Delivery` (119), `Gateway` (171), `Lanes` (259), `MemoryPort` (263), `MeshMigration` (159), `SendId` (129), `SendTool` (514) — **7 modules, 1,614 lines** | **(e) WIRE OR DELETE [OWNER]** | Mesh `0029`, `0057`; queued `mt-mesh-steer`, `mt-mesh-served-by`, `mt-lane-claim`, `mt-mesh-reply` (step 5b missing). | `[OWNER]` Wire behind `identities` rollout (`Delivery`, `Gateway`, `Lanes`, `SendId`, `SendTool`), contract `MeshMigration` + `MemoryPort` at step 10, or delete if mesh rollout is cancelled. |
| Cloud tenanted deployment | `Deployment` (563), `Tenant` (200) — **2 modules, 763 lines** | **(e) WIRE OR DELETE [OWNER]** | Cloud `0055`, `0056`, `0070`; no wiring item yet. | `[OWNER]` Bind in `impl/` for first tenanted deployment (`docs/studies/cloud-schema`), or delete if explicitly deferred/cancelled. |

*(Plus 39 wired modules carrying stale `UNWIRED` docstring tags: 37 imported + `MemoryWire` + `Provenance` — remove the stale `UNWIRED` docstring sentence only.)*

---

## 4. The Check That Refuses a New Flag (Final Slice)

Decision `0081` forbids **any heuristic or text match over prose** (including matching the word `"flag"` or `"exit:"` in comments). It also supersedes `0075`, so **all `exit:` / `wire-by:` exit-date machinery is removed** rather than built.

Instead, the Tier 1 check (in `lung-check` / `scripts/tier1.sh`) refuses a new behaviour-switching flag by **the typed shape the codebase gives a switch**—a structural, AST/module-graph/parser check over Lean definitions and `IO.getEnv` / JSON decoders:

1. **No boolean switch decoders in `spec/` or `impl/`** (structural signature/AST check on compiled `LungSpec` / `Lung` environment):
   - Refuse any new or unlisted Lean definition whose type is a **boolean switch decoder**:
     - `Option String → Bool` or `Option String → Option Bool` (env-var on/off switches like `enabledOf`, `switchOf`, `editSteerOn`, `requireSig`),
     - `Lean.Json → String → Except _ Bool` or `Lean.Json → Bool` (host-profile on/off decoders like `readSwitch`, `stageTimingOn`),
     - `String → IO Bool` / `IO.getEnv` boolean comparisons (`== some "1"`, `!= some "0"`, `.isSome` used as a `Bool` branch) outside an explicit, closed allowlist of **Data / Harness Seam** readers (e.g. `QueueCli.nonEmpty`, CLI flag parsers).
2. **Closed allowlist of `IO.getEnv` names** (derived from `impl/`):
   - Extract every string literal passed to `IO.getEnv` in `impl/` and `os.environ` / `${LUNG_...}` in `scripts/`.
   - Every name must appear in a single typed registry of **non-flag categories**:
     - `Data` (paths, credentials, endpoints, models, numeric limits in `docs/limits.md`, route/host config), or
     - `HarnessSeam` (explicit test boundary substitutions and CLI opt-outs).
   - Any new `LUNG_*` name or `Bool`-typed `host.json` key not in that typed registry fails Tier 1 at the compiler/check boundary.
3. **Unwired-module import-closure check** (module-graph check, replacing `UNWIRED` docstrings and `wire-by:` dates):
   - Compute the import closure of all shipped binary roots in `lakefile.lean` **excluding** the generated umbrella `LungSpec.lean`.
   - Any `spec/LungSpec/**` module outside that closure that contains executable `def`s (i.e. not a pure `theorem`/`Prop` module like `Laws`/`Liveness` and not `Ledger`) is allowed **only** if it is explicitly registered as the current **in-flight branch-by-abstraction spec** (0081 §1: spec lands first, wired and old deleted in the next commit), never accumulated indefinitely.
4. **Removal of exit-date machinery:**
   - Do **not** implement `0075`'s `exit:` / `wire-by:` date annotations or date-expiry parser.
   - Delete `docs/decisions/0075-flags-have-exits.md` references from `scripts/` / `docs/studies/flags-audit/` once the retirement slices land, and remove `LUNG_BUDGET` from `docs/temporary.md`.
