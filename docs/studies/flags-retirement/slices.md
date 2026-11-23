# Flag Retirement Slices (Decision 0081)

Ordered by dependency and risk: **pure deletions first**, then **turn-on-and-delete-off-path** promotions, then **harness-seam conversions**, then **owner-gated slices** (marked `[OWNER]`), and finally **the Tier 1 check** that refuses any new flag and removes exit-date machinery.

Every slice is at most ~150 lines of production code/spec change (pure file deletions of already-dead modules are grouped by dependency cluster), **deletes code**, and **adds no feature flag**.

---

## Phase 1: Pure Deletions (No Owner Decision Needed)

1. **id:** `rf-d1-dead-profile-docs`
   - **title:** Delete dead host-profile keys (`work`, `serve`, `review_enforce`, `dispatch`, `supervise`, `orchestrate`) from docs and docstrings
   - **files:** `docs/pool-hosts.md`, `pool/README.md`, `docs/fleet-operations.md`, `spec/LungSpec/DispatchTickPlan.lean`, `spec/LungSpec/WorkProfile.lean`
   - **done-when:** Zero references to the 6 dead keys remain in docs or docstrings; `lake build` passes.
   - **verdict:** (c) DELETE THE FEATURE

2. **id:** `rf-d2-stale-unwired-labels`
   - **title:** Delete stale `UNWIRED` docstring tags on 39 wired spec modules (37 imported + `MemoryWire`, `Provenance`)
   - **files:** 39 files under `spec/LungSpec/` (`Spend.lean`, `SpendRun.lean`, `Judge.lean`, `JudgeWire.lean`, `OrchJudge.lean`, `WorkPlan.lean`, `WorkSetup.lean`, `PoolEvent.lean`, `ServePlan.lean`, `HealthRun.lean`, `MemoryWire.lean`, `Provenance.lean`, etc.)
   - **done-when:** None of the 39 wired modules carries an `UNWIRED` docstring claim; `lake build` passes.
   - **verdict:** (e) KEEP WIRED (docstring cleanup, no runtime code change)

3. **id:** `rf-d3-chief-preamble-and-specs`
   - **title:** Delete retired chief/steward specs (`mt-mesh-delete-chief`: 19 modules, 9 check suites, `LUNG_LEDGER_WRITE`, `LUNG_STEWARD_CMD`, `LUNG_WAKE_SHADOW` docs)
   - **files:** `spec/LungSpec/Preamble.lean`, `spec/LungSpec/{Asks,Away,ChiefCalls,ChiefEntry,ChiefLanded,ChiefPlan,ChiefSay,ChiefSettle,ChiefShow,Continuation,Ingress,OffGate,Projection,Reading,Records,Refusal,Say,Settle,Wake}.lean`, `impl/Lung/{AsksCheck,LandedCheck,ProjectionCheck,ReadingCheck,RecordsCheck,RefusalCheck,SayCheck,SettleCheck,ShowCheck}.lean`, `docs/queue.md`, `docs/proof-ledger.md`
   - **done-when:** `Preamble` drops `chiefPreamble`/`stewardPreamble`; all 19 modules and 9 suites are deleted; `scripts/regen-maps.sh` updates `docs/proof-ledger.md`; Tier 1 passes. *(Preserve `LungSpec.Records` in `JsonRead` and `Refusal` in `CallGuard`/`PathGuard`.)*
   - **verdict:** (c) DELETE THE FEATURE (~4,287 spec lines + ~1,250 suite lines deleted)

4. **id:** `rf-d4-live-stale-env-switches`
   - **title:** Delete 5 live stale env switches (`LUNG_FINISH_JAIL_TESTS`, `LUNG_LIMITS_DEBUG`, `LUNG_PY_RESUME`, `LUNG_KEEP_RUN=off`, `LUNG_EDIT_STEER`)
   - **files:** `scripts/gate-finish.py`, `impl/Lung/Limits.lean`, `impl/Lung/CoreMain.lean`, `spec/LungSpec/RoleSetup.lean`, `scripts/test_core.sh`, `impl/Lung/WorkMain.lean`, `impl/Lung/ServeMain.lean`, `spec/LungSpec/ServePlan.lean`, `impl/Lung/ServePlanCheck.lean`, `scripts/task`, `impl/Lung/Roles.lean`, `impl/Lung/Env.lean`, `spec/LungSpec/RolesRead.lean`, `spec/LungSpec/EditSteer.lean`, `scripts/test_edit_steer.sh`
   - **done-when:** All 5 switches, `EditSteer.lean` (81L), and `scripts/test_edit_steer.sh` are deleted; fresh runs always clear stale Python namespace; `LUNG_KEEP_RUN` is path-only data; Tier 1 passes.
   - **verdict:** (c) DELETE THE FEATURE

5. **id:** `rf-d5-dead-spec-env-switches`
   - **title:** Delete 5 dead spec/harness env switches (`LUNG_BASE_PROBE`, `LUNG_JAIL_NET`, `LUNG_LAND=mock`, `LUNG_REVIEW_ENFORCE`, `LUNG_QUEUE=off`)
   - **files:** `spec/LungSpec/Feasibility.lean`, `spec/LungSpec/RoleSetup.lean`, `spec/LungSpec/WorkOutcome.lean`, `impl/Lung/WorkOutcomeCheck.lean`, `spec/LungSpec/WorkSteps.lean`, `pool/README.md`, `docs/pool-hosts.md`, `impl/Lung/Instances.lean`, `spec/LungSpec/Off.lean`
   - **done-when:** All 5 env switches and mock/dead branches are deleted (`$LUNG_HOME/queue.off` file check stays); Tier 1 passes.
   - **verdict:** (c) DELETE THE FEATURE

6. **id:** `rf-d6-first-week-designs`
   - **title:** Delete 9 superseded first-week unwired spec modules (`Fence`, `Journal`, `Live`, `Mandate`, `ReasoningTier`, `Recovery`, `Speculation`, `Validator`, `Watchdog`)
   - **files:** `spec/LungSpec/{Fence,Journal,Live,Mandate,ReasoningTier,Recovery,Speculation,Validator,Watchdog}.lean`, `docs/proof-ledger.md`
   - **done-when:** All 9 modules (1,205 spec lines) are deleted and `scripts/regen-maps.sh` regenerates `docs/proof-ledger.md` (intentional ledger ratchet drop noted); Tier 1 passes.
   - **verdict:** (c) DELETE THE FEATURE

7. **id:** `rf-d7-journalsig-lander`
   - **title:** Delete superseded handler specs `JournalSig` and `Lander` and their suites `SignCheck`, `LanderCheck`
   - **files:** `spec/LungSpec/{JournalSig,Lander}.lean`, `impl/Lung/{SignCheck,LanderCheck}.lean`, `docs/proof-ledger.md`
   - **done-when:** Confirmed Tier 1 does not call `lung-check --replay-land`; all 4 files (412 spec lines + suites) are deleted; Tier 1 passes.
   - **verdict:** (c) DELETE THE FEATURE

8. **id:** `rf-d8-scoreboard-duplicates`
   - **title:** Delete 5 `vbm-scoreboard` duplicate spec modules (`Parallel`, `RiskOrder`, `Schedule`, `Scoreboard`, `Strategy`)
   - **files:** `spec/LungSpec/{Parallel,RiskOrder,Schedule,Scoreboard,Strategy}.lean`, `docs/proof-ledger.md`
   - **done-when:** Confirmed `vbm-scoreboard` holds equal modules (or incubated there first per `0062`); all 5 modules (2,691 spec lines) are deleted; Tier 1 passes.
   - **verdict:** (c) DELETE THE FEATURE

9. **id:** `rf-d9-delete-spawn`
   - **title:** Delete unscheduled `Spawn` spec module
   - **files:** `spec/LungSpec/Spawn.lean`, `docs/proof-ledger.md`
   - **done-when:** `Spawn.lean` (425 lines) is deleted (`git log` preserves it); Tier 1 passes.
   - **verdict:** (c) DELETE THE FEATURE

---

## Phase 2: Turn On and Delete the Off Path (Already Proven in Pool)

10. **id:** `rf-p1-outcomes`
    - **title:** Turn on typed outcomes unconditionally and delete `LUNG_OUTCOMES` and `LUNG_TASK_OUTCOME`
    - **files:** `impl/Lung/Roles.lean`, `spec/LungSpec/{Outcome,RolesRead,WorkLaunch,WorkEnv}.lean`, `scripts/task`, `impl/Lung/{WorkPlanCheck,WorkEnvCheck}.lean`, `scripts/test_outcome.sh`, `scripts/test_work.sh`
    - **done-when:** `lung-agent` enables `finish` by default (disabled only in review mode); `scripts/task` enforces typed-outcome commit gating unconditionally; `LUNG_OUTCOMES` and `LUNG_TASK_OUTCOME` and their off-path tests are deleted; Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH

11. **id:** `rf-p2-session`
    - **title:** Turn on session mode for solo tasks and delete `LUNG_SESSION` and `LUNG_TASK_SESSION`
    - **files:** `impl/Lung/CoreMain.lean`, `impl/Lung/Roles.lean`, `spec/LungSpec/{SessionRound,RolesRead,CoreMainRead,WorkLaunch,WorkEnv}.lean`, `scripts/task`, `impl/Lung/{WorkLaunchCheck,WorkEnvCheck}.lean`, `scripts/test_session.sh`, `scripts/test_task.sh`, `scripts/test_work.sh`
    - **done-when:** Solo tasks run in session mode unconditionally; `LUNG_SESSION` and `LUNG_TASK_SESSION` and off-branch theorems/tests are deleted; Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH

12. **id:** `rf-p3-spend-delete-budget`
    - **title:** Turn on exact-dollar accounting unconditionally and delete `LUNG_SPEND` and `LUNG_BUDGET`
    - **files:** `impl/Lung/Limits.lean`, `impl/Lung/Spend.lean`, `impl/Lung/CoreMain.lean`, `spec/LungSpec/{SpendRun,RunLimits,RoleGuard,WorkEnv,MeshPlan}.lean`, `impl/Lung/{LimitsCheck,WorkEnvCheck}.lean`, `scripts/test_spend.sh`, `scripts/test_limits.sh`, `scripts/golden/cli.txt`, `docs/temporary.md`
    - **done-when:** Exact-dollar accounting is active whenever fuse/prices are supplied; `LUNG_SPEND`, `LUNG_BUDGET`, `settingsOf_off`, `docs/temporary.md` `LUNG_BUDGET` row, and off-path tests/goldens are deleted; Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH

13. **id:** `rf-p4-stage-timing`
    - **title:** Emit `stagesS` unconditionally in `WorkMain` and delete `stage_timing`
    - **files:** `impl/Lung/WorkMain.lean`, `spec/LungSpec/PoolEvent.lean`, `docs/pool-hosts.md`
    - **done-when:** `WorkMain` always emits `stagesS`; `PoolEvent.stageTimingOn` and `stage_timing` key are deleted; Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH

14. **id:** `rf-p5-claim-reserve-required`
    - **title:** Require `claim_reserve_gb` in `host.json` (`0` for explicit opt-out)
    - **files:** `spec/LungSpec/DispatchTickPlan.lean`, `impl/Lung/DispatchHost.lean`, `impl/Lung/DispatchHostCheck.lean`, `docs/pool-hosts.md`
    - **done-when:** `DispatchTickPlan.readProfile` requires `claim_reserve_gb` (no silent `absent = off`); Tier 1 passes.
    - **verdict:** (a) KEEP AS DATA

15. **id:** `rf-p6-reasoning-log-and-sig`
    - **title:** Make `LUNG_REASONING_LOG` unconditional and `LUNG_REQUIRE_SIG` default ON (with `--no-sig` seam)
    - **files:** `impl/Lung/Store.lean`, `impl/Lung/Jnl.lean`, `impl/Lung/Sign.lean`, `spec/LungSpec/JnlRead.lean`, `scripts/test_reasoning_log.sh`
    - **done-when:** `LUNG_REASONING_LOG` env check is deleted (always on); `LUNG_REQUIRE_SIG` is deleted and signed journals are required by default (with `--no-sig` CLI flag for unsigned test fixtures); Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH

---

## Phase 3: Harness Seams, Data Moves & Script-Spec Wiring

16. **id:** `rf-c1-cli-seams-and-route-data`
    - **title:** Convert role/mode/test env switches to CLI subcommands/flags and move `LUNG_CACHE` to `Route` data
    - **files:** `impl/Lung/{CoreMain,Roles,Env,Instructions,InstructionsCheck,Check,Limits,Llm}.lean`, `spec/LungSpec/{InstructionsPlan,ReviewTool,SessionRound,CacheMark}.lean`, `scripts/gate-cache.sh`, `scripts/githooks/pre-commit`, `scripts/tier1-clean`, `scripts/land-direct`
    - **done-when:** `LUNG_REPLY_ENDS_ROUND` -> `lung-agent chat`, `LUNG_REVIEWER` -> `lung-agent review`, `LUNG_ORIENT`/`LUNG_SKILLS` -> `--no-orient`/`--no-skills`, `LUNG_CRASH_AFTER` -> `--test-crash-after`, `LUNG_GATE_CACHE=off` -> `--no-cache`, `LUNG_ALLOW_MAIN_COMMIT` -> `git commit --no-verify`, `LUNG_CACHE` moved into `Lung.Models.Route` data, `LUNG_SELECT` kept as lander seam; Tier 1 passes.
    - **verdict:** (d) HARNESS SEAM + (a) KEEP AS DATA

17. **id:** `rf-w1-affects-taskverify`
    - **title:** Wire `Affects` and `TaskVerify` into `lung-check` verbs and delete shell logic (or delete both specs)
    - **files:** `spec/LungSpec/{Affects,TaskVerify}.lean`, `impl/Lung/Check.lean`, `impl/Lung/TaskVerifyCheck.lean`, `scripts/lean-affects.sh`, `scripts/task`
    - **done-when:** Either `scripts/lean-affects.sh` and `scripts/task` verify selection call `lung-check` verbs backed by `Affects`/`TaskVerify` (shell logic deleted), or both specs and suites are deleted; Tier 1 passes.
    - **verdict:** (e) WIRE THE UNWIRED MODULE AND DELETE WHAT IT REPLACES

18. **id:** `rf-w2-reported-usage-and-memblock`
    - **title:** Wire `ReportedUsage` into `Spend` and `MemoryBlock` into `MemoryWiring`, or delete unused
    - **files:** `spec/LungSpec/{ReportedUsage,MemoryBlock,MemoryWiring}.lean`, `impl/Lung/Spend.lean`
    - **done-when:** `ReportedUsage` is wired into `Spend` (deleting manual fallback where replaced) or deleted; `MemoryBlock` is imported by `MemoryWiring` (or deleted); Tier 1 passes.
    - **verdict:** (e) WIRE THE UNWIRED MODULE AND DELETE WHAT IT REPLACES

---

## Phase 4: Owner-Gated Slices (`[OWNER]` — Separated, Require Measurement or Explicit Word)

19. **id:** `rf-o1-judge-shadow-enable` `[OWNER]`
    - **title:** Enable `judge_shadow_model` across all pool hosts in `fleet-ops` (`~/.lung/host.json`)
    - **files:** `fleet-ops` host profiles (external to this repo)
    - **done-when:** `judge_shadow_model` is enabled on all pool hosts, emitting `{"round": ...}` and `{"end": ...}` records continuously into `judgments.jsonl` for `LungSpec.JudgeReport.reportOf` (`docs/studies/shadow-gates.md`).
    - **verdict:** (e) WIRE / MEASURE

20. **id:** `rf-o2-judge-shadow-resolve` `[OWNER]`
    - **title:** Promote `judge_shadow_model` to `decisionOf` (deleting `judge_shadow_model` key) or delete `JudgeShadow` + keys
    - **files:** `spec/LungSpec/{JudgeShadow,JudgeRound,JudgeReport}.lean`, `impl/Lung/{OrchestrateJudge,OrchestrateJudgeCheck,JudgeReportMain}.lean`, `scripts/mock_llm.py`
    - **done-when:** `LungSpec.JudgeReport.reportOf` reaches its decisive/futile criterion (owner sample floor met, band dominance resolved, wrong-stops <= Judge AND right-stops >= Judge; or futile if zero disagreements/records) and the system raises a `DecisionCard` to the owner; either shadow decides and `judge_shadow_model`/`judge_shadow_timeout_ms` are deleted, or `JudgeShadow` + shadow code + keys are deleted; Tier 1 passes.
    - **verdict:** (e) or (c) [OWNER]

21. **id:** `rf-o3-call-progress` `[OWNER]`
    - **title:** Resolve `LUNG_CALL_PROGRESS` via `CallProgressReport` evidence gate: promote and delete fixed-timeout `providerStall`, or delete `CallProgress`
    - **files:** `impl/Lung/Llm.lean`, `spec/LungSpec/CallProgress.lean`
    - **done-when:** Typed join of `{"call_progress": ...}` and `{"end": ...}` in `judgments.jsonl` (`CallProgressReport`) reaches its decisive/futile criterion (sample floor met, `providerStall` drops AND false-stuck retries within owner budget `< 5%`; or futile/worse) and the system raises a `DecisionCard`; either `LUNG_CALL_PROGRESS` + fixed-timeout `providerStall` are deleted, or `CallProgress.lean` + `Llm.lean` hook are deleted; Tier 1 passes.
    - **verdict:** (b) or (c) [OWNER]

22. **id:** `rf-o4-memory-0076` `[OWNER]`
    - **title:** Complete `0076` judged-recall + reflective-retain rollout and delete `LUNG_MEMORY` / `memory` switch
    - **files:** `impl/Lung/{CoreMain,WorkMain,Memory}.lean`, `spec/LungSpec/{MemoryWiring,WorkProfile,WorkPlan}.lean`, `scripts/test_core_recover.sh`
    - **done-when:** `0076` modules land, `MemoryMeasure.Tally` over `memory.recall_judged`/`memory.helped`/`memory.cost`/`{"end": ...}` reaches its decisive/futile criterion (sample floor met, precision/cost/latency pass) and the system raises a `DecisionCard` to the owner; `LUNG_MEMORY` switch is deleted (or memory wiring is deleted if cancelled); Tier 1 passes.
    - **verdict:** (e) [OWNER]

23. **id:** `rf-o5-telemetry-required` `[OWNER]`
    - **title:** Provision `telemetry` and `telemetry.sink` in `fleet-ops`, wire `TickEvent` / `ScoreboardFormat`, and delete off-branches
    - **files:** `spec/LungSpec/{TelemetryLifecycle,TelemetryShip,TickEvent,ScoreboardFormat}.lean`, `impl/Lung/{ServeMain,WorkMain,TelemetryShip}.lean`, `scripts/scoreboard.sh`
    - **done-when:** `fleet-ops` provisions `spool_dir`, `tenant`, ClickHouse, and systemd units; `telemetry` is required in `host.json`, `telemetry.sink` exits 2 if missing on `ship`, `TickEvent` and `ScoreboardFormat` are wired (or deleted); Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH + (e) WIRE

24. **id:** `rf-o6-addressed-unconditional` `[OWNER]`
    - **title:** Confirm all 5 pool hosts run current `lung-dispatch`, then make `AddressedRows.filter` unconditional and delete `addressed`
    - **files:** `spec/LungSpec/{DispatchTickPlan,AddressedRows}.lean`, `impl/Lung/DispatchTick.lean`, `docs/pool-hosts.md`
    - **done-when:** All 5 pool hosts run current `lung-dispatch`; `addressed` key and off-branch in `AddressedRows.filter` are deleted; Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH

25. **id:** `rf-o7-mesh-identities-and-contract` `[OWNER]`
    - **title:** Roll `$LUNG_MESH` `identities`, wire `Gateway`/`Lanes`/`SendId`/`SendTool`/`Delivery`, contract `MeshMigration`/`MemoryPort`, delete `identities`/`LUNG_IDENTITY`/`LUNG_AGENT_PROFILE`
    - **files:** `spec/LungSpec/{DispatchTickPlan,LaunchRoute,Gateway,Lanes,SendId,SendTool,Delivery,MeshMigration,MemoryPort}.lean`, `impl/Lung/{DispatchTick,WorkMain,CoreMain}.lean`, `scripts/test_work.sh`
    - **done-when:** Canary `to` item succeeds on all 5 hosts; mesh modules are wired (or deleted if mesh rollout is cancelled), `LUNG_IDENTITY`/`LUNG_AGENT_PROFILE` are wired or deleted, `identities` switch is deleted; Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH + (e) WIRE

26. **id:** `rf-o8-oauth-dir` `[OWNER]`
    - **title:** Confirm Copilot OAuth retention (`oauth_dir` as permanent credential data) or delete `oauth_dir` / `CopilotLogin`
    - **files:** `spec/LungSpec/{WorkProfile,WorkEnv,Jail,CopilotLogin}.lean`, `impl/Lung/{WorkMain,Copilot,CopilotLoginCheck}.lean`
    - **done-when:** Owner confirms: either `oauth_dir` is classified as permanent host credential data, or `oauth_dir`, `LUNG_OAUTH_DIR`, and `CopilotLogin` are deleted; Tier 1 passes.
    - **verdict:** (a) KEEP AS DATA or (c) DELETE THE FEATURE

27. **id:** `rf-o9-scope-companions` `[OWNER]`
    - **title:** Provision `lung-pool-loop.service` and `orphan_scope_grace_s` in `fleet-ops`, then require `scope_bind_unit` and `orphan_scope_grace_s` whenever `scope_slice` is set
    - **files:** `spec/LungSpec/{ServeRun,ServePlan,ScopeSweep}.lean`, `impl/Lung/ServeMain.lean`, `docs/pool-hosts.md`
    - **done-when:** When `scope_slice` is non-null, `scope_bind_unit` and `orphan_scope_grace_s` are required (silent unbound/no-sweep off-branches deleted); `scope_slice` stays as host-capability data; Tier 1 passes.
    - **verdict:** (b) TURN ON AND DELETE THE OFF PATH + (a) KEEP AS DATA

28. **id:** `rf-o10-steward-shadow-and-decision` `[OWNER]`
    - **title:** Land `mt-steward-shadow` + typed `0053` comparison (`Backlog`, `StewardPlan`, `Health`, `Metrics`), then wire assisted mode or delete all 4 on decisive `DecisionCard`
    - **files:** `spec/LungSpec/{Backlog,StewardPlan,Health,Metrics}.lean`, `impl/Lung/PoolQueue.lean`
    - **done-when:** Typed comparison (`StewardMeasure`) over `steward_shadow_proposals`, oversight actions, and `lung.outcome` reaches its decisive/futile criterion (rated-wake sample floor met, 0 idle-capacity-with-ready-backlog hours, 0 conflicts, 0 over-budget proposals, 0 missed must-asks, agreement >= owner threshold; or futile/failing) and the system raises a `DecisionCard`; owner decides to wire assisted steward or delete `Backlog`, `StewardPlan`, `Health`, `Metrics`, and `mt-steward-*`; Tier 1 passes.
    - **verdict:** (e) WIRE OR DELETE

29. **id:** `rf-o11-cloud-tenant` `[OWNER]`
    - **title:** Bind `Deployment` and `Tenant` in `impl/` for tenanted cloud deployment or delete both
    - **files:** `spec/LungSpec/{Deployment,Tenant}.lean`, `impl/Lung/`
    - **done-when:** Either bound in `impl/` for first tenanted deployment (`docs/studies/cloud-schema`), or both modules (763 lines) are deleted; Tier 1 passes.
    - **verdict:** (e) WIRE OR DELETE

---

## Phase 5: Final Slice — The Flag-Refusal Check & Exit-Date Removal

30. **id:** `rf-check-no-feature-flags`
    - **title:** Add Tier 1 typed flag-refusal check (by Lean/decoder type signature and closed env/profile/closure registry) and remove `0075` exit-date machinery
    - **files:** `impl/Lung/Check.lean` (or `scripts/gen-aggregates.sh`), `scripts/tier1.sh`, `docs/decisions/0075-flags-have-exits.md` (cross-reference cleanup if needed)
    - **done-when:**
      - Tier 1 refuses any new or unlisted Lean definition with a boolean switch decoder shape (`Option String → Bool`, `Option String → Option Bool`, `Lean.Json → String → Except _ Bool`, or `IO.getEnv` boolean branch) outside the closed `Data`/`HarnessSeam` allowlist.
      - Tier 1 refuses any `IO.getEnv` name in `impl/` or `LUNG_*` env read in `scripts/` not in the typed `Data`/`HarnessSeam` registry.
      - Tier 1 refuses any `spec/LungSpec/**` module with executable `def`s outside the shipped binary import closure (excluding `LungSpec.lean` umbrella and theorem-only modules `Laws`/`Liveness` and `Ledger`) unless explicitly registered as the single in-flight branch-by-abstraction spec.
      - Zero `exit:` / `wire-by:` exit-date checks or parsers exist in the codebase (no prose/text heuristic for `"flag"`).
      - Tier 1 passes cleanly.
    - **verdict:** (e) WIRE THE CHECK (enforces `0081`)
