# Flags, shadows, and unwired modules audit (synthesis)

Audited **2026-11-22** at `main` (`dc30022`). **Documents only** (no changes to `spec/`, `impl/`, `pool/`, `scripts/`, or any host profile).

Parts:
- Part (a1): [`flags-env.md`](flags-env.md) — `LUNG_*` environment switches
- Part (a2): [`flags-profile.md`](flags-profile.md) — host-profile (`host.json`) keys
- Part (b) & (c): [`shadow-unwired.md`](shadow-unwired.md) — shadow modes and unwired `spec/` modules
- Execution plan: [`slices.md`](slices.md) — ordered, disjoint worker slices
- Proposed rule: [`docs/decisions/0075-flags-have-exits.md`](../../decisions/0075-flags-have-exits.md)

## 1. Summary counts

| Surface | Total audited | PROMOTE | DELETE | KEEP-WITH-EXIT | Notes |
|---|---:|---:|---:|---:|---|
| Environment switches (`LUNG_*` on/off) | **32** | 4 | 16 | 12 | Out of 164 distinct `LUNG_*` names in code (132 are paths, creds, limits, or test/harness seams). `LUNG_CRASH_AFTER` is in the 16 DELETE/reclassify set (move to `--test-crash-after` CLI hook). |
| Host-profile keys (`host.json` on/off) | **21** | 3 | 6 | 12 | 15 live keys + 6 dead keys still in docs/docstrings. Live fleet `host.json` values are **unknown** from this host (`chef` has no `~/.lung/host.json` and `fleet-ops` is not present). |
| Shadow modes (with code) | **2** | 0 | 1 | 1 | 1 live (`judge_shadow_model`, in 7 files; 0 comparisons recorded in repo); 1 retired (`LUNG_WAKE_SHADOW`, docs only). Plus 5 designed, unbuilt shadows waiting on `judge_shadow_model` comparison. |
| Unwired `spec/LungSpec/**` modules | **58** | 0 | 36 | 21 | +1 (`Ledger`, generated register, kept). Out of 251 spec modules (77,105 lines). Hand-written `UNWIRED` docstring tag was wrong in both directions: **37 of 64 labelled modules are wired**, **32 unwired modules lack the label**. |
| **Total** | **113** | **7** | **59** | **46** | (+1 `Ledger`). Immediate cleanup removes **59 dead/stale items** (including 9,020 lines of unwired spec + ~1,400 lines of suites) and promotes **7 already-proven behaviours**. |

## 2. Direct answer on the shadow progress judge (`judge_shadow_model`)

- **What it is:** After each Judge ask, `lung-orchestrate` asks the decisions endpoint (`converging`, `cause`) and appends `{"shadow": ...}` to `$LUNG_HOME/judgments.jsonl` (`JudgeShadow`, `JudgeRound`, `JudgeReport`, `lung-judge-report`). It never decides (`decisionOf_ignores_shadow`).
- **Records found on this host:** **None** (`judgments.jsonl` does not exist on this box, `~/.lung/host.json` is absent, and no `lung-judge-report` result has ever been committed to the repo). Whether `judge_shadow_model` is enabled on any pool host is **unknown**; `JudgeRound`'s own commit (`51ec7ff`, 2026-11-21) notes no `judgments.jsonl` was on the box that wrote it.
- **How often it would have said `stuck` & what happened afterwards:** **Unknown from live data** until `lung-judge-report` is run on real fleet trails from **2026-11-21 onward** (earlier Judge records sent empty yes/no criteria, fixed in `51ec7ff`). From code + the single measured sample (`JudgeShadow.sampleAnswer`: `converging = 0.33`), 0.33 falls inside the default `300/700` band (`unsettled` / `abstain`), which the fail-closed machine treats as `unavailable` -> **stop**. If live records match that sample, the stuck rate would be near 100%, blocking tasks that currently continue.
- **What promotes it:**
  1. **Turn on** `judge_shadow_model` in `fleet-ops` across all pool hosts by **2026-11-29** (cheap, bounded 5 s timeout, cannot affect tasks).
  2. **Measure** after 14 days (by **2026-12-20**): run `lung-judge-report $LUNG_HOME/judgments.jsonl` on rounds from 2026-11-21+.
  3. **Promote** to deciding if and only if shadow **wrong stops** (would-stop tasks that `landed`) <= Judge's wrong stops AND shadow **right stops** (would-stop tasks that `blocked`) >= Judge's right stops (with band-dominance fixed by tuning question/thresholds, not keeping the shadow open). Note: missed rescues (Judge stopped, shadow said `progressing`) are counterfactual and require an owner-approved live arm if desired.
  4. **Delete** `JudgeShadow` + keys on **2026-12-06** if never enabled, or on **2026-12-20** if it adds zero disagreements/information.

## 3. Complete inventory sorted by verdict

### 3.1 PROMOTE (7 items: 4 env, 3 profile)

| Verdict | Kind | Name | Where read / defined | Default | Introduced | On anywhere? | Reason, exit criterion & date |
|---|---|---|---|---|---|---|---|
| PROMOTE | env | `LUNG_OUTCOMES` | `impl/Lung/Roles.lean`, `LungSpec.Outcome` | `off` | `c2503de` 2026-11-06 | On in pool (`WorkLaunch.seams`) | Production contract for all pool items. Flip default ON in `lung-agent` and delete `LUNG_OUTCOMES`. **By 2026-12-06.** |
| PROMOTE | env | `LUNG_SESSION` | `impl/Lung/CoreMain.lean`, `Roles.lean`, `scripts/task` | `off` | `478ab1d` 2026-11-10 | On in pool (`WorkEnv` / `WorkLaunch`) | Production path for repair rounds (`--continue`). Make session default in `scripts/task` / `lung-work` (or `--session` CLI flag) and delete `LUNG_SESSION`. **By 2026-12-06.** |
| PROMOTE | env | `LUNG_SPEND` | `impl/Lung/Limits.lean`, `Spend.lean` | `off` | `34dc254` 2026-11-11 | On in pool (`WorkEnv`) | `LUNG_BUDGET` is in `docs/temporary.md`. Flip exact-dollar accounting ON when fuse/prices exist; delete `LUNG_SPEND` and `LUNG_BUDGET`. **By 2026-12-06.** |
| PROMOTE | env | `LUNG_TASK_OUTCOME` | `scripts/task`, `WorkLaunch.seams` | `0` | `e5e65bf` 2026-11-10 | On in pool (`WorkLaunch.seams`) | Typed-outcome commit gating fixes `issue #143`. Make unconditional in `scripts/task` and delete `LUNG_TASK_OUTCOME`. **By 2026-12-06.** |
| PROMOTE | profile | `addressed` | `DispatchTickPlan.lean`, `AddressedRows.lean`, `DispatchTick.lean` | `false` | `347d2bd` 2026-11-18 | unknown | Safe by proof (`today_item_decodes_unchanged`). Roll `lung-dispatch` everywhere, make address reading unconditional, delete `addressed`. **By 2026-12-06.** |
| PROMOTE | profile | `claim_reserve_gb` | `DispatchTickPlan.lean`, `DispatchHostRead.lean` | `none` | `ff474c2` 2026-11-18 | unknown | `systemd-oomd` killed 6 GB slices twice without it. Require in `host.json` (`0` for explicit opt-out) instead of silent `absent = off`. **By 2026-12-06.** |
| PROMOTE | profile | `stage_timing` | `PoolEvent.lean`, `WorkMain.lean` | `false` | `39d7409` 2026-11-21 | unknown | Purely additive, bounded (6 ints from clocks already read), reversible. Emit `stagesS` unconditionally; delete `stageTimingOn` and key. **By 2026-12-06.** |

### 3.2 DELETE (59 items: 16 env, 6 profile, 1 shadow, 36 unwired)

| Verdict | Kind | Name | Where read / defined | Default / Size | Introduced | On anywhere? | Reason & target date |
|---|---|---|---|---|---|---|---|
| DELETE | env | `LUNG_AGENT_PROFILE` | `LaunchRoute.lean`, `scripts/test_work.sh` | unset | `feecf90` 2026-11-18 | Only if `identities=1` | Nothing in `lung-agent` reads it. Wire with `identities=1` or delete by **2026-12-20**. |
| DELETE | env | `LUNG_BASE_PROBE` | `spec/LungSpec/Feasibility.lean` only | `none` | `~2026-11` | No | Never wired into `impl/` or `scripts/`. Delete with `Feasibility.lean` cleanup. **By 2026-12-06.** |
| DELETE | env | `LUNG_CRASH_AFTER` | `impl/Lung/Roles.lean`, `CoreMain.lean` | `none` | `c235409` 2026-11-02 | Tests only | Fault-injection test hook, not a feature flag. Replace with `--test-crash-after` CLI hook or delete env var. **By 2026-12-20.** |
| DELETE | env | `LUNG_EDIT_STEER` | `impl/Lung/Roles.lean`, `EditSteer.lean` | `off` | `c2503de` 2026-11-06 | unknown | 16 days old, zero recorded trial results, no owner. Delete env switch, `editSteerOn`, and `EditSteer.lean`. **By 2026-12-06.** |
| DELETE | env | `LUNG_FINISH_JAIL_TESTS` | `scripts/gate-finish.py` | `off` | `14c2195` 2026-11-06 | No | Legacy rollback toggle for a 2026-11-06 change (`git revert` covers it). Delete branch. **By 2026-12-06.** |
| DELETE | env | `LUNG_IDENTITY` | `LaunchRoute.lean`, `scripts/test_work.sh` | unset | `feecf90` 2026-11-18 | Only if `identities=1` | Nothing in `lung-agent` reads it. Wire with `identities=1` or delete by **2026-12-20**. |
| DELETE | env | `LUNG_JAIL_NET` | `spec/LungSpec/RoleSetup.lean` only | `false` | `4f7a420` 2026-11-01 | No | Dead spec field; no `impl/` or `scripts/` reader. Delete. **By 2026-12-06.** |
| DELETE | env | `LUNG_KEEP_RUN=off` | `WorkMain.lean`, `ServeMain.lean`, `scripts/task` | `<LUNG_HOME>/kept` | `724ea73` 2026-11-06 | `pool/loop` sets path | Delete the `=off` special case (keep path or derive from `LUNG_HOME`). **By 2026-12-06.** |
| DELETE | env | `LUNG_LAND=mock` | `WorkOutcome.lean`, `WorkOutcomeCheck.lean` | `""` | `372fb06` 2026-11-04 | No | Mirrors deleted `pool/claim` bash script. Delete. **By 2026-12-06.** |
| DELETE | env | `LUNG_LEDGER_WRITE` | `spec/LungSpec/Asks.lean` only | `off` | `889e174` 2026-11-02 | No | Retired chief (`0049`). Delete with `Asks.lean`. **By 2026-12-06.** |
| DELETE | env | `LUNG_LIMITS_DEBUG` | `impl/Lung/Limits.lean` | `off` | `6457b70` 2026-11-02 | No | Ad-hoc stderr debug printf from 2026-11-02. Delete. **By 2026-12-06.** |
| DELETE | env | `LUNG_PY_RESUME` | `impl/Lung/CoreMain.lean` | `off` | `8e03cd2` 2026-11-05 | Tests only | Fresh run must start with clean namespace (`--recover` handles resume). Delete or move to test fixture. **By 2026-12-06.** |
| DELETE | env | `LUNG_QUEUE=off` | `impl/Lung/Instances.lean`, `ChiefSettle.lean` | on | `6abdd16` 2026-11-04 | No (`pool.off` used) | Env var cannot toggle a running daemon; keep file `queue.off`/`pool.off` if needed and delete env var. **By 2026-12-06.** |
| DELETE | env | `LUNG_REVIEW_ENFORCE` | `pool/README.md`, `WorkSteps.lean` | `0` | `ac7def5` 2026-11-10 | No | Retired `pool/claim` switch. Delete from `WorkSteps.lean`, `pool/README.md`, `docs/pool-hosts.md`. **By 2026-12-06.** |
| DELETE | env | `LUNG_STEWARD_CMD` | `spec/LungSpec/ChiefEntry.lean` | unset | `889e174` 2026-11-02 | No | Retired chief (`0049`). Delete with `ChiefEntry.lean`. **By 2026-12-06.** |
| DELETE | env | `LUNG_TASK_SESSION` | `scripts/task`, `WorkLaunch.lean` | `0` | `bb21f4e` 2026-11-11 | On in `WorkLaunch.seams` | Companion to `LUNG_SESSION`. Delete when `LUNG_SESSION` is promoted. **By 2026-12-06.** |
| DELETE | profile | `dispatch` | Docs/docstrings only (`WorkProfile.lean`) | `0` | Pre-2026-11-17 | No | Retired shell-claim switch; zero code readers. Delete docstring entry. **By 2026-12-06.** |
| DELETE | profile | `orchestrate` | Docs/docstrings only (`WorkProfile.lean`, `fleet-operations.md`) | `0` | Pre-2026-11-17 | No | Retired shell-claim switch; zero code readers. Delete doc/docstring entry. **By 2026-12-06.** |
| DELETE | profile | `review_enforce` | Docs/docstrings only (`pool/README.md`, `WorkProfile.lean`) | `0` | `ac7def5` 2026-11-10 | No | Retired `pool/claim` switch; zero code readers. Delete doc/docstring entry. **By 2026-12-06.** |
| DELETE | profile | `serve` | Docs/docstrings only (`docs/pool-hosts.md`, `DispatchTickPlan.lean`) | absent | `533264e` 2026-11-17 | No | `pool/loop` runs `lung-serve` unconditionally. Delete doc/docstring entry. **By 2026-12-06.** |
| DELETE | profile | `supervise` | Docs/docstrings only (`WorkProfile.lean`) | `0` | `7494860` 2026-11-14 | No | Retired shell-claim switch; zero code readers. Delete docstring entry. **By 2026-12-06.** |
| DELETE | profile | `work` | Docs/docstrings only (`docs/pool-hosts.md`, `DispatchTickPlan.lean`) | absent | `533264e` 2026-11-17 | No | `lung-work` is unconditional. Delete doc/docstring entry. **By 2026-12-06.** |
| DELETE | shadow | `LUNG_WAKE_SHADOW` | `docs/queue.md` (retired section) | retired | `e7e4e52` 2026-11-05 | No | Chief/steward retired (`0049`); soak result never recorded. Delete section with `docs/queue.md` retired text. **By 2026-12-06.** |
| DELETE | unwired | `Asks` | `spec/LungSpec/Asks.lean` | 430L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Away` | `spec/LungSpec/Away.lean` | 42L | 2026-11-03 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `ChiefCalls` | `spec/LungSpec/ChiefCalls.lean` | 223L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `ChiefEntry` | `spec/LungSpec/ChiefEntry.lean` | 352L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `ChiefLanded` | `spec/LungSpec/ChiefLanded.lean` | 92L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `ChiefPlan` | `spec/LungSpec/ChiefPlan.lean` | 289L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `ChiefSay` | `spec/LungSpec/ChiefSay.lean` | 149L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `ChiefSettle` | `spec/LungSpec/ChiefSettle.lean` | 352L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `ChiefShow` | `spec/LungSpec/ChiefShow.lean` | 140L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Continuation` | `spec/LungSpec/Continuation.lean` | 91L | 2026-11-01 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Ingress` | `spec/LungSpec/Ingress.lean` | 98L | 2026-11-01 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `OffGate` | `spec/LungSpec/OffGate.lean` | 14L | 2026-11-05 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Projection` | `spec/LungSpec/Projection.lean` | 201L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Reading` | `spec/LungSpec/Reading.lean` | 185L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Records` | `spec/LungSpec/Records.lean` | 290L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Refusal` | `spec/LungSpec/Refusal.lean` | 320L | 2026-11-03 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Say` | `spec/LungSpec/Say.lean` | 176L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Settle` | `spec/LungSpec/Settle.lean` | 182L | 2026-11-04 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Wake` | `spec/LungSpec/Wake.lean` | 661L | 2026-11-05 | N/A | Retired chief/steward (`0049`); queued `mt-mesh-delete-chief`. Delete module, suite, and ledger claims. **By 2026-12-06.** |
| DELETE | unwired | `Fence` | `spec/LungSpec/Fence.lean` | 39L | 2026-11-02 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `Journal` | `spec/LungSpec/Journal.lean` | 164L | 2026-11-01 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `Live` | `spec/LungSpec/Live.lean` | 428L | 2026-11-01 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `Mandate` | `spec/LungSpec/Mandate.lean` | 125L | 2026-11-01 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `ReasoningTier` | `spec/LungSpec/ReasoningTier.lean` | 59L | 2026-11-06 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `Recovery` | `spec/LungSpec/Recovery.lean` | 186L | 2026-11-01 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `Speculation` | `spec/LungSpec/Speculation.lean` | 69L | 2026-11-01 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `Validator` | `spec/LungSpec/Validator.lean` | 49L | 2026-11-01 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `Watchdog` | `spec/LungSpec/Watchdog.lean` | 86L | 2026-11-01 | N/A | First-week design superseded by `vbm-journal`, SQL claim fencing, and orchestrator. Delete module and ledger claims. **By 2026-12-20.** |
| DELETE | unwired | `JournalSig` | `spec/LungSpec/JournalSig.lean` | 155L | 2026-11-04 | N/A | Superseded by `vbm-journal` `driveSigned`; only `SignCheck` reads it. Delete with suite by **2026-12-20**. |
| DELETE | unwired | `Lander` | `spec/LungSpec/Lander.lean` | 257L | 2026-11-04 | N/A | Superseded by `vbm-land`; `LanderCheck` replays deleted `scripts/land`. Delete with suite by **2026-12-20**. |
| DELETE | unwired | `Parallel` | `spec/LungSpec/Parallel.lean` | 568L | 2026-11-18 | N/A | General stewardship math (`0058`/`0062`); belongs in `vbm-scoreboard`. Delete after family check by **2026-12-20**. |
| DELETE | unwired | `RiskOrder` | `spec/LungSpec/RiskOrder.lean` | 340L | 2026-11-18 | N/A | General stewardship math (`0058`/`0062`); belongs in `vbm-scoreboard`. Delete after family check by **2026-12-20**. |
| DELETE | unwired | `Schedule` | `spec/LungSpec/Schedule.lean` | 235L | 2026-11-01 | N/A | General stewardship math (`0058`/`0062`); belongs in `vbm-scoreboard`. Delete after family check by **2026-12-20**. |
| DELETE | unwired | `Scoreboard` | `spec/LungSpec/Scoreboard.lean` | 529L | 2026-11-18 | N/A | General stewardship math (`0058`/`0062`); belongs in `vbm-scoreboard`. Delete after family check by **2026-12-20**. |
| DELETE | unwired | `Spawn` | `spec/LungSpec/Spawn.lean` | 425L | 2026-11-18 | N/A | Decision `0057` spawn-on-demand; no wiring item or scheduled runtime. Delete (re-add from git if needed) by **2026-12-20**. |
| DELETE | unwired | `Strategy` | `spec/LungSpec/Strategy.lean` | 1019L | 2026-11-18 | N/A | General stewardship math (`0058`/`0062`); belongs in `vbm-scoreboard`. Delete after family check by **2026-12-20**. |

### 3.3 KEEP-WITH-EXIT (46 items: 12 env, 12 profile, 1 shadow, 21 unwired)

| Verdict | Kind | Name | Where read / defined | Default / State | Introduced | On anywhere? | Exit criterion & date |
|---|---|---|---|---|---|---|---|
| KEEP-WITH-EXIT | env | `LUNG_REASONING_LOG` | `impl/Lung/Store.lean` | `on` | `3308acf` 2026-11-06 | On everywhere | Check `test_reasoning_log.sh`; if unused as `=0`, delete opt-out and make unconditional. **By 2026-12-06.** |
| KEEP-WITH-EXIT | env | `LUNG_ALLOW_MAIN_COMMIT` | `scripts/githooks/pre-commit` | `off` | `f34b094` 2026-11-02 | Off | Permanent maintainer escape hatch; keep as `port:` or delete in favour of `git commit --no-verify`. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_CACHE` | `CoreMain.lean`, `Limits.lean`, `Llm.lean` | `off` | `5d706ce` 2026-11-11 | On for `cache": "breakpoint"` routes | Route property, not rollout flag. Move into `Lung.Models.Route` and delete from `WorkEnv`. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_CALL_PROGRESS` | `impl/Lung/Llm.lean` (`CallProgress`) | `off` | `459694f` 2026-11-22 | unknown | Enable on 1+ pool hosts, collect 14d `call_progress` records; promote if `providerStall` drops and false-stuck <5%, else delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_GATE_CACHE` | `impl/Lung/Check.lean`, `gate-cache.sh` | `on` | `4edf397` 2026-11-04 | On in Tier 1; off in RC/Tier 2 | Operational bypass governed by `LAND_RC=1` and `--no-cache`. Delete `LUNG_GATE_CACHE=off` once callers use `--no-cache`. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_ORIENT` | `impl/Lung/Instructions.lean` | `on` | `630a22c` 2026-11-02 | On everywhere | Test/golden opt-out (`=0`). Replace with `--no-orient` CLI flag and delete env var. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_REPLY_ENDS_ROUND` | `impl/Lung/Env.lean`, `Roles.lean` | `off` | `a29b374` 2026-11-20 | Off in pool; used by chat agents | Distinct operational mode. Replace with `lung-agent chat` / `--reply-ends-round` CLI flag and delete env var. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_REQUIRE_SIG` | `impl/Lung/Jnl.lean`, `Sign.lean` | `off` | `f5cf67c` 2026-11-02 | unknown | Promote to always-on for `lung-agent` (with `--no-sig` for tests) or delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_REVIEWER` | `CoreMain.lean`, `Roles.lean` | `off` | `5cf3942` 2026-11-10 | unknown | Role mode, not rollout flag. Replace with `lung-agent review` / `--reviewer` CLI flag and delete env var. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_SELECT` | `scripts/tier1-clean`, `land-direct` | unset | `412e2f7` 2026-11-04 | Set by `land-direct` | Lander-internal delta test selection (`LAND_RC=1` runs full). Reclassify as `port:` / `LAND_SELECT`. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_SKILLS` | `impl/Lung/Instructions.lean` | `on` | `7e86ee0` 2026-11-02 | On everywhere | Test/golden opt-out (`=0`). Fold into `--no-skills` CLI flag and delete env var. **By 2026-12-20.** |
| KEEP-WITH-EXIT | env | `LUNG_MEMORY` | `impl/Lung/CoreMain.lean` (`MemoryWiring`) | `off` | `f7424cb` 2026-11-21 | Off (`0076`) | Blocked by `0076` until judged recall + reflective retain land and pass 14d shadow/live validation; then `LUNG_MEMORY_PROFILE` presence alone suffices. **By 2027-01-17.** |
| KEEP-WITH-EXIT | profile | `fleet_alert_window_seconds` | `FleetViewRun.lean`, `PoolQueue.lean` | `none` | `94fc2a1` 2026-11-20 | unknown | Operator policy data. Reclassify as `port:` (or require explicit value like `fleet_bucket_seconds`). **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `fleet_auto_retry_kinds` | `FleetViewRun.lean`, `PoolQueue.lean` | `[]` | `94fc2a1` 2026-11-20 | unknown | Operator policy data. Reclassify as `port:` (or require explicit list when `fleet-view` runs). **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `judge_shadow_model` (+ `judge_shadow_timeout_ms`) | `JudgeShadow.lean`, `OrchestrateJudge.lean` | `none` (`5000` ms) | `40c3805` 2026-11-18 | unknown | Turn on across pool hosts by **2026-11-29**; run `lung-judge-report` after 14d; promote or delete by **2026-12-20** (delete **2026-12-06** if never enabled). |
| KEEP-WITH-EXIT | profile | `judge_thresholds` | `JudgeRound.lean`, `OrchestrateJudge.lean` | `300/700` | `51ec7ff` 2026-11-21 | unknown | Tied to `judge_shadow_model` calibration; fold or delete with shadow resolution. **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `oauth_dir` | `WorkProfile.lean`, `WorkEnv.lean`, `Jail.lean` | `none` | `7d57ad3` 2026-11-21 | unknown | Host credential-store port. Reclassify as `port:` (or delete if Copilot OAuth retires). **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `orphan_scope_grace_s` | `ServeRun.lean`, `ScopeSweep.lean` | `none` | `03af0fc` 2026-11-19 | unknown | Require whenever `scope_slice` is set once `fleet-ops` sets grace (e.g. `600`). **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `scope_bind_unit` | `ServeRun.lean`, `ServePlan.lean` | `none` | `142fdb6` 2026-11-18 | unknown | Require whenever `scope_slice` is set once `lung-pool-loop.service` is in `fleet-ops`. **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `scope_slice` | `ServeRun.lean`, `ServeMain.lean` | `none` | `1b50224` 2026-11-17 | unknown | Host capability port (systemd user bus). Reclassify as `port:` (`null` only in tests/containers). **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `telemetry` | `TelemetryLifecycle.lean`, `ServeMain.lean`, `WorkMain.lean` | `none` | `7926ef0` 2026-11-21 | unknown | Require `spool_dir` and `tenant` in `host.json` once `fleet-ops` provisions them; delete `false`/absent off-branch. **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `telemetry.sink` | `TelemetryShip.lean` | `none` | `6666b0d` 2026-11-21 | unknown | Require when `lung-telemetry ship` runs once ClickHouse ingest is live (exit 2 if missing, not silent 0). **By 2026-12-20.** |
| KEEP-WITH-EXIT | profile | `identities` | `DispatchTickPlan.lean`, `LaunchRoute.lean` | `false` | `feecf90` 2026-11-18 | unknown | Mesh step 2 (`$LUNG_MESH` + `addressed` on all hosts first). Canary item with `to` succeeds on all 5 hosts, then delete flag. **By 2027-01-17.** |
| KEEP-WITH-EXIT | profile | `memory` | `WorkProfile.lean`, `WorkPlan.lean`, `WorkMain.lean` | `none` | `f9c236e` 2026-11-21 | Off (`0076`) | Blocked by `0076` until judged recall + reflective retain land and pass `MemoryMeasure` shadow comparison. **By 2027-01-17.** |
| KEEP-WITH-EXIT | shadow | `judge_shadow_model` (code + `JudgeShadow` / `JudgeRound` / `JudgeReport`) | `OrchestrateJudge.lean`, `lung-judge-report` | off | `40c3805` 2026-11-18 | unknown | Enable on pool hosts by **2026-11-29**; run `lung-judge-report` on 2026-11-21+ rounds; promote or delete by **2026-12-20** (delete **2026-12-06** if never enabled). |
| KEEP-WITH-EXIT | unwired | `Laws` (375L) | `spec/LungSpec/Laws.lean` | theorem-only | 2026-11-02 | N/A | Proofs of wired `System` machine; costs no runtime code. Annotate `proofs-of: System` so register excludes it. **By 2026-12-06.** |
| KEEP-WITH-EXIT | unwired | `Liveness` (336L) | `spec/LungSpec/Liveness.lean` | theorem-only | 2026-11-02 | N/A | Proofs of wired `System` machine; costs no runtime code. Annotate `proofs-of: System`. **By 2026-12-06.** |
| KEEP-WITH-EXIT | unwired | `Affects` (439L) | `spec/LungSpec/Affects.lean` | unwired | 2026-11-16 | N/A | Spec of `scripts/lean-affects.sh`. Replace script with `lung-check` verb calling spec, or delete spec + suite. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `Delivery` (119L) | `spec/LungSpec/Delivery.lean` | unwired | 2026-11-01 | N/A | Target of queued `mt-mesh-steer`. Wire in `mt-mesh-steer` or delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `Health` (557L) | `spec/LungSpec/Health.lean` | unwired | 2026-11-18 | N/A | Target of queued `mt-steward-report`. Wire or delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `MemoryBlock` (159L) | `spec/LungSpec/MemoryBlock.lean` | unwired | 2026-11-21 | N/A | `memory_cannot_prompt` theorem; import in `MemoryWiring` or delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `Metrics` (438L) | `spec/LungSpec/Metrics.lean` | unwired | 2026-11-18 | N/A | Target of queued `mt-steward-report`. Wire or delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `ReportedUsage` (481L) | `spec/LungSpec/ReportedUsage.lean` | unwired | 2026-11-21 | N/A | Decision `0071` slices 7–10 (no backlog item yet). Queue item and wire in `Spend`, or delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `ScoreboardFormat` (824L) | `spec/LungSpec/ScoreboardFormat.lean` | unwired | 2026-11-18 | N/A | Target of queued `mt-tel-scoreboard-series`. Wire into `scripts/scoreboard.sh` or delete (contract lives in `vbm-scoreboard`). **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `TaskVerify` (298L) | `spec/LungSpec/TaskVerify.lean` | unwired | 2026-11-13 | N/A | Spec of `scripts/task` verify choice. Replace script logic with `lung-check` verb calling spec, or delete spec + suite. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `TickEvent` (365L) | `spec/LungSpec/TickEvent.lean` | unwired | 2026-11-18 | N/A | Target of queued `mt-tel-tick-event-wire`. Land `mt-tel-claim-times` + `mt-tel-tick-event-wire`, or delete. **By 2026-12-20.** |
| KEEP-WITH-EXIT | unwired | `Backlog` (796L) | `spec/LungSpec/Backlog.lean` | unwired | 2026-11-18 | N/A | Target of queued `mt-steward-shadow` (`lung-queue plan` + 14d comparison). Shadow lands **2026-12-20**; flip/delete **2027-01-17**. |
| KEEP-WITH-EXIT | unwired | `Deployment` (563L) | `spec/LungSpec/Deployment.lean` | unwired | 2026-11-18 | N/A | Cloud tenanted deployment (`0055`/`0056`/`0070`; no item yet). Bind in `impl/` or delete. **By 2027-01-17.** |
| KEEP-WITH-EXIT | unwired | `Gateway` (171L) | `spec/LungSpec/Gateway.lean` | unwired | 2026-11-17 | N/A | Mesh (`mt-mesh-served-by`). Wire behind flag (after `addressed` is on all hosts) or delete. **By 2027-01-17.** |
| KEEP-WITH-EXIT | unwired | `Lanes` (259L) | `spec/LungSpec/Lanes.lean` | unwired | 2026-11-18 | N/A | Mesh (`mt-lane-claim`). Wire or delete. **By 2027-01-17.** |
| KEEP-WITH-EXIT | unwired | `MemoryPort` (263L) | `spec/LungSpec/MemoryPort.lean` | unwired | 2026-11-17 | N/A | Imported only by `MeshMigration`; wire at mesh step 10 or delete together. **By 2027-01-17.** |
| KEEP-WITH-EXIT | unwired | `MeshMigration` (159L) | `spec/LungSpec/MeshMigration.lean` | unwired | 2026-11-17 | N/A | Expand half of mesh step 1; contract at step 10 or delete. **By 2027-01-17.** |
| KEEP-WITH-EXIT | unwired | `SendId` (129L) | `spec/LungSpec/SendId.lean` | unwired | 2026-11-18 | N/A | Mesh step 5a; needs step 5b item in `docs/backlog/` to wire tools, or delete. **By 2027-01-17.** |
| KEEP-WITH-EXIT | unwired | `SendTool` (514L) | `spec/LungSpec/SendTool.lean` | unwired | 2026-11-17 | N/A | Mesh (`mt-mesh-reply` + missing step 5b item). Wire or delete. **By 2027-01-17.** |
| KEEP-WITH-EXIT | unwired | `StewardPlan` (676L) | `spec/LungSpec/StewardPlan.lean` | unwired | 2026-11-04 | N/A | Target of queued `mt-steward-shadow` (`lung-queue plan` + 14d comparison). Shadow lands **2026-12-20**; flip/delete **2027-01-17**. |
| KEEP-WITH-EXIT | unwired | `Tenant` (200L) | `spec/LungSpec/Tenant.lean` | unwired | 2026-11-18 | N/A | Cloud tenant isolation (`0055`/`0056`/`0070`; no item yet). Bind in `impl/` or delete. **By 2027-01-17.** |

*(Note: `Ledger` in `spec/LungSpec/Ledger.lean` is the generated obligation register—excluded from the 57 unwired table rows in `shadow-unwired.md` and kept permanently. Also 39 wired modules carrying stale `UNWIRED` docstrings—37 imported + `MemoryWire` and `Provenance`—keep their code and have only their stale `UNWIRED` docstring removed in Slice S2.)*

## 4. Proposed rule summary

See [`docs/decisions/0075-flags-have-exits.md`](../../decisions/0075-flags-have-exits.md):
1. Reversible & bounded changes land **ON** by default; default-off requires a named irreversible/unbounded/cross-host hazard.
2. Every flag carries `exit: <measurement> by <YYYY-MM-DD>` (<= 8 weeks) or `port:` in its definition.
3. Promoting a flag **deletes** the flag, its off-branch, and its docs in the same change.
4. Every shadow lands **with** its outcome-comparison command.
5. Every unwired spec module carries `wire-by: <YYYY-MM-DD> item: <id>` (<= 6 weeks) or `proofs-of: <Module>`.
6. The live register is **derived from the tree** (replacing hand-written `UNWIRED` tags).
7. Tier 1 (`--check`) fails on missing/expired `exit:`, `wire-by:`, or unread shadow record kinds.
