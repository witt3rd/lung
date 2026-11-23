# Flags audit: ordered worker slices

Every slice below is a **single, small, disjoint change**. Each promotion or deletion slice **also deletes the flag, its off-branch, its suite, and its stale documentation** in the same landing.

---

## Phase 0: Immediate external & measurement actions (by 2026-11-29)

- **Slice 0a — Enable `judge_shadow_model` on all pool hosts** *(captain, `fleet-ops`)*
  Set `judge_shadow_model` in `~/.lung/host.json` across all pool hosts so 14 days of `{"round": ...}` + `{"end": ...}` records accumulate from 2026-11-21+ rounds.
- **Slice 0b — Measure unwired DELETE weight** *(optional baseline)*
  In a temporary worktree, build `lung-agent` with the 36 DELETE unwired spec modules removed and record `exe-bytes-lung-agent` and Tier 1 wall time before/after in `docs/measurements.md`.

---

## Phase 1: Delete dead flags, stale docs, and chief specs (by 2026-12-06)

1. **Slice D1 — Delete dead host-profile docs & docstrings**
   Remove `work = 1` and `serve = 1` from `docs/pool-hosts.md` and `DispatchTickPlan.lean`; remove `review_enforce` from `pool/README.md`; remove retired `dispatch`, `supervise`, `orchestrate`, `review_enforce` from `spec/LungSpec/WorkProfile.lean` docstring.
2. **Slice D2 — Delete stale `UNWIRED` docstrings (39 wired modules)**
   Remove the false `UNWIRED` sentence from the 37 imported-and-wired modules plus `MemoryWire` and `Provenance`. Code and proofs untouched.
3. **Slice D3 — `mt-mesh-delete-chief` (19 unwired modules, 4,287 lines + ~1,250 lines of suites + `LUNG_WAKE_SHADOW`)**
   Edit `Preamble` first (drop `chiefPreamble` / `stewardPreamble`), delete the 19 chief/steward modules leaf-by-leaf (`Asks`, `Away`, `ChiefCalls`, `ChiefEntry`, `ChiefLanded`, `ChiefPlan`, `ChiefSay`, `ChiefSettle`, `ChiefShow`, `Continuation`, `Ingress`, `OffGate`, `Projection`, `Reading`, `Records`, `Refusal`, `Say`, `Settle`, `Wake`), delete their 9 `*Check` suites (`AsksCheck`, `LandedCheck`, `ProjectionCheck`, `ReadingCheck`, `RecordsCheck`, `RefusalCheck`, `SayCheck`, `SettleCheck`, `ShowCheck`), delete `LUNG_LEDGER_WRITE` / `LUNG_STEWARD_CMD`, remove the `LUNG_WAKE_SHADOW` / retired section from `docs/queue.md`, and regenerate `docs/proof-ledger.md` via `scripts/regen-maps.sh`. *(Watch out for live `LungSpec.Records` / `Refusal` namespaces in `JsonRead` / `CallGuard`.)*
4. **Slice D4 — Delete live stale env switches (5 switches)**
   Delete `LUNG_FINISH_JAIL_TESTS` (`scripts/gate-finish.py`), `LUNG_LIMITS_DEBUG` (`impl/Lung/Limits.lean`), `LUNG_PY_RESUME` (`impl/Lung/CoreMain.lean` + test update), `LUNG_KEEP_RUN=off` special case (`WorkMain.lean`, `ServeMain.lean`, `scripts/task`), and `LUNG_EDIT_STEER` (`impl/Lung/Roles.lean`, `spec/LungSpec/EditSteer.lean`).
5. **Slice D5 — Delete dead spec/harness env switches (5 switches)**
   Delete `LUNG_BASE_PROBE` (`Feasibility.lean`), `LUNG_JAIL_NET` (`RoleSetup.lean`), `LUNG_LAND=mock` (`WorkOutcome.lean`, `WorkOutcomeCheck.lean`), `LUNG_REVIEW_ENFORCE` (`WorkSteps.lean`, `pool/README.md`), and `LUNG_QUEUE=off` env var (`Instances.lean`, keeping file `queue.off`/`pool.off` if still used).
6. **Slice D6 — Annotate theorem-only unwired modules**
   Add `proofs-of: System` to `spec/LungSpec/Laws.lean` and `spec/LungSpec/Liveness.lean` so the derived register excludes them.

---

## Phase 2: Promote proven production paths (by 2026-12-06)

7. **Slice P1 — Promote `LUNG_OUTCOMES` & `LUNG_TASK_OUTCOME`**
   Make typed-outcome (`finish`) default ON in `lung-agent` (disabled only by `--reviewer`) and unconditional in `scripts/task`; delete `LUNG_OUTCOMES` and `LUNG_TASK_OUTCOME`.
8. **Slice P2 — Promote `LUNG_SESSION` & `LUNG_TASK_SESSION`**
   Make session mode default for solo tasks in `scripts/task` and `lung-work` (or `--session` CLI flag in `lung-agent`); delete `LUNG_SESSION` and `LUNG_TASK_SESSION`.
9. **Slice P3 — Promote `LUNG_SPEND` (and delete `LUNG_BUDGET`)**
   Flip exact-dollar accounting ON by default in `lung-agent` when fuse/prices are present; delete `LUNG_SPEND` and `LUNG_BUDGET` (and its `docs/temporary.md` entry).
10. **Slice P4 — Promote `stage_timing`**
    Emit `stagesS` unconditionally in `WorkMain`; delete `PoolEvent.stageTimingOn` and the `stage_timing` key.
11. **Slice P5 — Promote `addressed`**
    After confirming all 5 pool hosts run current `lung-dispatch`, make `AddressedRows.filter` unconditional and delete the `addressed` switch from `DispatchTickPlan.readProfile`.
12. **Slice P6 — Promote `claim_reserve_gb` to required host data**
    Require `claim_reserve_gb` in `DispatchTickPlan.readProfile` (`0` for explicit opt-out) instead of silent `absent = off`.
13. **Slice P7 — Promote or delete `LUNG_REASONING_LOG`**
    Check `test_reasoning_log.sh`; if `=0` is unused, make reasoning log unconditional and delete `LUNG_REASONING_LOG`.

---

## Phase 3: Delete superseded unwired modules & tighten ops/CLI flags (by 2026-12-20)

14. **Slice D7 — Delete first-week design specs (9 modules, 1,105 lines)**
    Delete `Fence`, `Journal`, `Live`, `Mandate`, `ReasoningTier`, `Recovery`, `Speculation`, `Validator`, `Watchdog`, and regenerate `docs/proof-ledger.md` (explicitly noting the intentional ledger ratchet drop).
15. **Slice D8 — Delete `JournalSig` & `Lander`**
    Confirm Tier 1 does not call `lung-check --replay-land`, then delete `JournalSig`, `Lander`, `SignCheck`, and `LanderCheck`.
16. **Slice D9 — Delete `vbm-scoreboard` duplicates (5 modules, 2,691 lines)**
    Verify `vbm-scoreboard` / `vbm-strategy` hold equal modules, then delete `Parallel`, `RiskOrder`, `Schedule`, `Scoreboard`, and `Strategy`.
17. **Slice D10 — Delete `Spawn` (425 lines)**
    Delete `spec/LungSpec/Spawn.lean` (git history preserves it if needed later).
18. **Slice G1 — Derived register generator & Tier 1 `--check`**
    Implement the derived flag/shadow/unwired register generator (in `scripts/gen-aggregates.sh` or `lung-check`) and enable `--check` in `scripts/tier1.sh` per `0075-flags-have-exits.md`.
19. **Slice C1 — Replace operational/role env switches with CLI flags & route data**
    Convert `LUNG_REPLY_ENDS_ROUND` (`lung-agent chat`), `LUNG_REVIEWER` (`lung-agent review`), `LUNG_ORIENT`/`LUNG_SKILLS` (`--no-orient`/`--no-skills`), `LUNG_CRASH_AFTER` (`--test-crash-after`), `LUNG_GATE_CACHE=off` (`--no-cache`/`LAND_RC=1`), `LUNG_REQUIRE_SIG` (always-on + `--no-sig` for tests); move `LUNG_CACHE` into `Lung.Models.Route`; reclassify `LUNG_SELECT` and `LUNG_ALLOW_MAIN_COMMIT` as `port:`.
20. **Slice C2 — Tighten `host.json` capability ports & telemetry**
    Once `fleet-ops` provisions them, require `scope_bind_unit` and `orphan_scope_grace_s` whenever `scope_slice` is set; require `telemetry` (`spool_dir`, `tenant`) in `host.json` and `telemetry.sink` on `lung-telemetry ship`; annotate `oauth_dir`, `scope_slice`, `fleet_auto_retry_kinds`, `fleet_alert_window_seconds` as `port:`.
21. **Slice J1 — Judge shadow decision (`judge_shadow_model`, `judge_thresholds`)**
    Run `lung-judge-report $LUNG_HOME/judgments.jsonl` on rounds from 2026-11-21+:
    - If Slice 0a never happened by **2026-12-06**, delete `JudgeShadow` + keys immediately.
    - Otherwise by **2026-12-20**, either **PROMOTE** `decisionOf` to use the shadow and delete `judge_shadow_model`, or **DELETE** `JudgeShadow`, `shadowStep`, and both keys.
22. **Slice J2 — `LUNG_CALL_PROGRESS` decision**
    Collect 14 days of `call_progress` in `judgments.jsonl`; **PROMOTE** (delete `LUNG_CALL_PROGRESS` and fixed-timeout `providerStall`) if `providerStall` drops and false-stuck <5%, else **DELETE** `CallProgress`.
23. **Slice W1 — Wire or delete 2026-12-20 unwired specs**
    Each module without a landed wiring PR by **2026-12-20** is deleted in the next change:
    - `Affects` & `TaskVerify` (replace shell scripts with `lung-check` verbs)
    - `Delivery` (`mt-mesh-steer`)
    - `Health` & `Metrics` (`mt-steward-report`)
    - `MemoryBlock` (import in `MemoryWiring`)
    - `ReportedUsage` (queue `0071` slices 7–10 and wire in `Spend`)
    - `ScoreboardFormat` (`mt-tel-scoreboard-series`)
    - `TickEvent` (`mt-tel-claim-times` + `mt-tel-tick-event-wire`)
24. **Slice W2 — Land `mt-steward-shadow` with comparison (`Backlog`, `StewardPlan`)**
    Land `lung-queue plan` + daily overlap comparison command by **2026-12-20**; run 14 days.

---

## Phase 4: Mesh, memory, cloud, and steward exits (by 2027-01-17)

25. **Slice M1 — Flip & contract mesh `identities` (and `LUNG_IDENTITY`, `LUNG_AGENT_PROFILE`)**
    After canary `to` item succeeds on all 5 hosts, wire `Gateway`, `Lanes`, `SendId`, `SendTool` (add missing step 5b item), `MeshMigration`, `MemoryPort` (step 10), and delete `identities` flag. Delete any module not wired by **2027-01-17**.
26. **Slice M2 — Memory rollout (`LUNG_MEMORY`, `memory`)**
    Per `0076-memory-is-judged-and-reflective.md`, land judged recall + reflective retain with staging and `MemoryMeasure` comparison; once validated 14 days, delete `LUNG_MEMORY` (`LUNG_MEMORY_PROFILE` presence suffices).
27. **Slice S1 — Steward decision (`Backlog`, `StewardPlan`)**
    From 14 days of `mt-steward-shadow` comparison, promote to assisted or delete `Backlog`, `StewardPlan`, and `mt-steward-*`.
28. **Slice K1 — Cloud tenanted deployment (`Deployment`, `Tenant`)**
    Bind in `impl/` for first tenanted deployment (`docs/studies/cloud-schema`) or delete both modules.
