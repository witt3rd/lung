# Caps audit, part: runtime numbers (`impl/`, `pool/`, `scripts/`, host-profile keys and their defaults)

Documents only. Scope of this part: the numeric limits in `impl/`, `pool/`, `scripts/`, the host-profile keys (`docs/pool-hosts.md`) and
the `spec/` definitions and vendored defaults they read. The synthesis (the merged README and slices) is the last part's; the table and
the ordered slices of THIS part are below, in the format the full task asked for.

**The owner's rule, as applied.** A cap is for a RUNAWAY (money or machine). Whether a process is still making progress is a DECISION: the
Judge port, a typed question over typed observations, a truth table in `spec/` that fails toward waiting. KEEP = a runaway ceiling that must
be a number (the harm is named). CONVERT = really a progress question. DELETE = protects nothing real.

## Counts

| Verdict | Rows |
|---|---|
| CONVERT | 10 |
| KEEP | 27 |
| DELETE | 10 |
| total | 47 |

Rows group numbers that are one decision (for example the six ceilings of the claim guard are one row). Line numbers are as of this commit.

## What is the whole of the runaway ceiling

After every CONVERT slice below, the numbers that end a run are exactly: **the money fuse**, **the item wall** (`orchestrate_wall_s`),
**the machine's own protections** (headroom, tick watchdog, depth guard, response size), and **the typed failures of a connection** (a reset, a
refusal, a closed socket). Nothing else decides that a process is dead. The item wall is the backstop for the one case a judge cannot cover:
the judge itself being unreachable or wrong for a whole run.

## Findings that are not rows

* **`docs/limits.md` is wrong in places.** Response size: the page says 8 MiB, `substrate/http.c:30` says 64 MiB. It lists wake budgets (6 and 12
  per hour) that exist nowhere in `impl/`, `spec/` or `scripts/`. It does not list `keepTurns`, the evidence retention (60), the git clone and
  fetch timeouts, or `LUNG_MAX_TASKS`'s default 8.
* **Defaults of ours that the rule forbids, still present.** `WorkMain.lean:270,301,306` guess 900/900/21600/900 (`secondsOr`); `pool/loop:14`
  guesses lease 120 and beat 30; `scripts/task:106-107` guesses verify rounds 6, py timeout 900000 ms, budget 1500000 (the spec says 600000 and
  5000000: three numbers for one setting); `pool/enqueue:73` guesses retries 1; `Python.lean:33` has a third py default, 120000.
  `LungSpec.WorkProfile` states the rule and is UNWIRED (decision 0043 slice 2): wiring it is the cheapest honest cleanup.
* **A `0` that means two things.** `substrate/http.c:269` reads timeout 0 as 120 s; the call-progress path hands the substrate its largest word
  to mean "no deadline". Both are correct today; a caller that passes 0 by mistake gets a 120 s deadline and no warning.
* **Limits I could not find a harm for:** the follow-up ring (16), the mailbox (8), the wake budgets, `usd_cap`, the guest's 2000-line/50 KB
  literal, `windowFallback` 128000, the cost-unit weights, the shell defaults above, the vendored `excerptBytes` 8192. They are the DELETE rows.
  The shadow-judge 5 s (KEEP) has a harm only because the shadow runs inline; that is a design choice, not a harm.

## The table (sorted by verdict: CONVERT, KEEP, DELETE)

| # | Verdict | Limit | Where | Value | Protects against | Reason |
|---|---|---|---|---|---|---|
| 1 | CONVERT | Model-call silence deadline + one retry → `providerStall` | spec/LungSpec/RunLimits.lean:51 (`httpMs`, `LUNG_TIMEOUT_MS`); impl/Lung/Llm.lean:74,132; impl/Lung/Http.lean:22,28 (120000 default) | 90 s of silence, one retry | a hung connection (and a model that is merely thinking looks identical: measured, a 200k-token call killed a run with 58 good calls) | The question is "is this provider still working?", not a number. The machinery is already written and OFF: `LUNG_CALL_PROGRESS=1` (`LungSpec.CallProgress`). Slice S1 turns it on and deletes the number. |
| 2 | CONVERT | Python strike wall clock | spec/LungSpec/RunLimits.lean:53 (`pyMs`, 600000); impl/Lung/Python.lean:33 (`Config.timeoutMs` 120000); scripts/task:107 (`LUNG_PY_TIMEOUT_MS` 900000); `LungSpec.PyStrike.overdue` | 600 s in the spec, 120 s in `Config`, 900 s in `scripts/task`: three different defaults | a runaway process in the agent's shell | A strike that is compiling is not a runaway; a strike that is silent and idle is. Progress is observable (CPU of the process tree, output bytes, children). Slice S2. The runaway ceiling that stays is the item wall (`orchestrate_wall_s`) and the fuse. |
| 3 | CONVERT | `wall_s`: one agent attempt | impl/Lung/WorkMain.lean:306 (`secondsOr c.prof "wall_s" 900`); spec/LungSpec/WorkLaunch.lean:38 (`timeout --kill-after=20 "$2"`) | 900 s | an attempt that never returns | 15 minutes for a whole attempt of a coding agent is the "deadline of a few minutes" the owner says has bitten. Attempt progress is the same question as the strike's (journal growing, calls completing). Slice S3. `docs/limits.md` says all four worker settings "prevent a harm"; this one prevents the same harm as the item wall, only earlier and blind. |
| 4 | CONVERT | `prep_s`: project setup (hook and prep command) | impl/Lung/WorkMain.lean:270; spec/LungSpec/WorkCalls.lean:63,71 (`timeout --foreground`) | 900 s | a frozen setup holding a worktree | A cold fetch of tools on a slow host can pass 900 s and then the item blocks for a reason that is not the project's. Process progress (CPU, bytes, children, files written under the worktree) is observable. Slice S3. |
| 5 | CONVERT | `build_s`: the prebuild | impl/Lung/WorkMain.lean:270; spec/LungSpec/WorkCalls.lean:78 | 900 s | a hung compile holding worktree and memory | As `prep_s`: a Lean build from cold is the longest honest thing we run. Slice S3. |
| 6 | CONVERT | Gate (verify) rounds | scripts/task:106 (`LUNG_VERIFY_ROUNDS:-6`); spec/LungSpec/RoleGuard.lean:176-178 (6 with members, 5 without); spec/LungSpec/WorkEnv.lean:66,201 (`verifyRounds`, profile `verify_rounds`) | 6 (5) | a verifier that never passes | "A number of rounds" is named in the owner's rule. The orchestrator already has a judge that asks whether the repairs are converging (`LungSpec.OrchJudge`, the shadow and round records exist, `lung-judge-report` measures them). Two authorities are one too many: the number stops a run the judge would continue. Slice S4. |
| 7 | CONVERT | Provider retry count (3) and give-up | spec/LungSpec/Agent.lean:51 (`maxAttempts`), :256 | 3 attempts | a dead provider | Whether a provider is recovering is a progress question over the typed failure classes already seen. Backoff curve stays (pacing, see KEEP). Slice S5, after S1 (it reuses its moment rule). |
| 8 | CONVERT | Repeated identical read-only call refused on the 3rd | spec/LungSpec/CallGuard.lean:89 (`doomLimit` 2; duplicate `Turn.lean:17`) | 2 repeats allowed | a doom loop | The count stands in for "the repeats add no information". The typed data exists: the digest of each result. A repeat whose result digest is equal to the last is no progress; one whose result changed is. Refusal becomes a judged nudge. Slice S6 (low). |
| 9 | CONVERT | Heartbeat `stalled` after 600 s without progress | spec/LungSpec/Heartbeat.lean:37 (`stallAfter`); impl/Lung/Instances.lean:59 (`LUNG_STALL_MS`) | 600 s | a commission that is alive but doing nothing | This is literally a number standing in for "making progress". It only labels (display and alarm), it kills nothing, so the harm of getting it wrong is a false alarm. Slice S7 (low): the label comes from the judge over the journal's growth. |
| 10 | CONVERT | Resubmit an infrastructure block once; feeding circuit at two | spec/LungSpec/Requeue.lean (`plan_never_twice`), spec/LungSpec/Pace.lean:121 (`circuit`) | 1 resubmission; 2 same-kind blocks | a poison item bouncing; feeding the same failure again | Both are counts of retries. The typed question is "did the cause change?": the observations are in the data already (the main sha and the host binary at the failure and now, the block kind). Retry when the world changed, not once; stop feeding when nothing changed. Slice S8 (low). KEEP both until then: they protect money across items and nothing else does. |
| 11 | KEEP | Money fuse (`LUNG_FUSE_USD`, `orchestrate_fuse_usd`, `classes.<c>.fuse_usd`) | spec/LungSpec/Spend.lean (`resolve_fuse`); spec/LungSpec/WorkProfile.lean:21 (`fuseOf`, required, no default) | a dollar amount from the profile | runaway spend, in real dollars | The one number that must exist: nothing a judge says may extend it. Keep. No default of ours any more (the old `// 2` is gone in the spec; WorkMain must be checked to read through `fuseOf`). |
| 12 | KEEP | Item wall `orchestrate_wall_s` (+ supervisor deadline slack 600 s, `--kill-after` 60 s / 20 s) | impl/Lung/WorkMain.lean:301 (21600); spec/LungSpec/ServeRun.lean:518 (`defaultWallSeconds` 21600); spec/LungSpec/ServePlan.lean:154,169 (`killAfterMs` 20000, slack 600) | 6 h; 600 s; 20 s / 60 s | a host held for ever by one item (worktree, 5 GB of build, a lease renewed by a worker that does nothing) | The last-resort ceiling the CONVERT slices fall back on: it cannot be a judgment because the thing it guards against is the judge being unreachable or wrong. Keep, but the 21600 must come from the profile with no default of ours (see "defaults that are ours" below). |
| 13 | KEEP | Call breaker | spec/LungSpec/Breaker.lean:22,25 (`windowMs` 1 h, `defaultCap` 300); impl/Lung/Breaker.lean; profile `calls_per_hour` (required) | 300 calls / hour / machine | runaway spend (585 calls in 33 min by a recursive steward) | A call count is on the owner's list of guards that bit. Kept because it is the only guard that works when a route reports no cost and when spend is off, and the harm was real and measured. Doubts: (1) machine-wide, so several workers share 300; (2) it duplicates the fuse once `LUNG_SPEND=1`. Revisit after S1: if the fuse is mandatory for every route, delete it. |
| 14 | KEEP | Legacy cost budget | spec/LungSpec/RunLimits.lean:44 (`budget` 5,000,000); scripts/task:107 (`LUNG_BUDGET:-1500000`) | 5,000,000 units (1,500,000 in the script) | runaway spend while `LUNG_SPEND` is off | Two numbers for one thing (the script overrides the spec by a third). Not enforced when spend is on, so it dies with spend-by-default. KEEP until then; the number in `scripts/task` is a default of ours that should go with it. |
| 15 | KEEP | Tick watchdog | spec/LungSpec/ServeWatch.lean:10 (`defaultSeconds`), :13 (`pollMs` 200); `LUNG_TICK_DEADLINE_S` | 120 s | a tick that never ends (165 hung ticks on one host, 2026-11-17) | A tick is ours, takes ms, and has no model in it: a deadline is right. Keep. |
| 16 | KEEP | HTTP silence deadline of the other ports: judge, route, memory, fleet publish, telemetry ship/migrate, windows ask | spec/LungSpec/JudgeRead.lean:94 (100000); MemoryRun.lean:46 (30000); RunLimits.lean:262-263 (`WindowAsk.timeoutMs` 20000); profile `fleet_publish_timeout_ms`, `telemetry.sink.timeout_ms`, `telemetry.migrate.timeout_ms` (required, no default) | 100 s; 30 s; 20 s; profile | a hung connection holding a caller | None of these is a model that is thinking (a decision call takes 0.3 s; a recall 5 s; a model list is a GET). Every one fails typed and closed (`failed`, `unavailable`, `unreachable`) and the run goes on. Keep. The memory default was already raised once because a short deadline hurt. |
| 17 | KEEP | Judge shadow call silence deadline | spec/LungSpec/JudgeShadow.lean:49 (`defaultTimeoutMs`); profile `judge_shadow_timeout_ms` | 5 s | a hung decisions endpoint between a Judge answer and the next round | Only evidence; a late answer is a lost record, not a wrong decision. Still a "few seconds" guard on a model call: say so. Better: make the shadow concurrent and delete the bound (then nothing waits for it). Kept for now, flagged. |
| 18 | KEEP | HTTP response size | substrate/http.c:30 (`MAX_RESPONSE` 64 MiB); :244,335 | 64 MiB | memory | Machine. NOTE: `docs/limits.md` says 8 MiB; the code says 64 MiB. The document is wrong (or the code changed and nobody wrote it down). |
| 19 | KEEP | Substrate default deadline when none passed | substrate/http.c:269 (`timeout_ms ? timeout_ms : 120000`); impl/Lung/Http.lean:22,28 | 120 s | a caller that forgot a bound | Machine. A 0 meaning "120 s" is a trap (the same 0 reaches the call-progress path as "largest word"); keep the number, but make the C refuse 0. |
| 20 | KEEP | psql call | spec/LungSpec/QueueCli.lean:468 (`timeout 60 psql`); pool/lung-q:20 (`PGCONNECT_TIMEOUT` 5) | 60 s; 5 s | a hung connection to the pool's store (a call takes 10 ms) | Machine, and a typed fail (the store is away, never a lost lease). Keep. |
| 21 | KEEP | git fetch / clone in setup | spec/LungSpec/WorkCalls.lean:45 (`timeout 60 git fetch`); pool/repo-cache:17 (clone 900 s), :18 (fetch 120 s) | 60 s; 900 s; 120 s | a hung network on a git remote | Machine. Not documented in `docs/limits.md` at all. A first clone of a large repository on a slow link can exceed 900 s: no incident found, one is possible; same family as `prep_s` and could move under S3 when it exists. |
| 22 | KEEP | Lease and beat | pool/loop:14 (`LUNG_POOL_LEASE:-120`, `LUNG_POOL_BEAT:-30`); spec/LungSpec/ServePlan.lean (`beatMs`), DispatchTickPlan (lease argument) | 120 s lease, 30 s beat | a lost process (the lease lapsing is the queue's failover) | Lease expiry IS the liveness test of a queue (a visibility timeout), a typed fact not a guess about progress. Keep. But the numbers are shell defaults of ours in `pool/loop`; they are host data (`WorkProfile` already says so). Move them to the profile, required. |
| 23 | KEEP | Heartbeat `dead` after 30 s | spec/LungSpec/Heartbeat.lean:36 (`deadAfter`); impl/Lung/Instances.lean:59 (`LUNG_DEAD_MS`) | 30 s (3 beat periods) | a lost process read as idle (2026-11-03: every fleet worker dead for hours) | A beat is a typed timestamp; "no beat for three periods" is liveness, not progress. Keep. |
| 24 | KEEP | Loop tick | pool/loop:15 (`sleep 20`); spec/LungSpec/ServePlan.lean:151 (`pollMs` 500); impl/Lung/Instances.lean:84 (`IO.sleep 100`) | 20 s; 500 ms; 100 ms | busy-looping the CPU and the store | Pacing, not a limit on anything anyone reads or does. Keep. |
| 25 | KEEP | Claim headroom: `pressureCeil`, `memCeil`, `memFloorGB`, `diskFloorGB`, `sysCpuCeil`, `sysMemCeil`, `claim_reserve_gb` | spec/LungSpec/DispatchTickPlan.lean:118,164-169 (all required, no default); spec/LungSpec/DispatchHostRead.lean (`verdict`, `reserveOk`) | profile data (examples in docs: 250, 750 permille) | the machine: OOM kill of a whole slice, a full disk, starving other work | Machine, host data, typed, no default of ours. They limit how many items a host takes, never what a model does. Keep. |
| 26 | KEEP | `quantum` and `patience` | spec/LungSpec/DispatchTickPlan.lean:118,164-165; vendor/vbm-dispatcher/VbmDispatcher/Pool.lean:151,162 | profile data (600 s, 120 in the old script) | (not a cap) priority aging; how long a host that lost an item defers | Scheduling parameters. They stop nothing. Listed because the task names them. Keep as host data. |
| 27 | KEEP | Item `retries` (delivery count) and reaping | pool/enqueue:14,73 (default 1); pool `lung.reap` | 1 (so 2 deliveries) | a poison item that kills every worker that takes it (OOM) | Typed, counts lost leases, not time. Keep. Default 1 is ours in `pool/enqueue`: say so. |
| 28 | KEEP | Orphan guards: `youngSeconds`, `orphan_scope_grace_s` | spec/LungSpec/Reattach.lean:52 (30 s); profile `orphan_scope_grace_s` (no default, off when absent) | 30 s; profile | reaping a live worker's directory between its creation and its pid file | A race window, not a progress question. Keep; a lock would be better than a time (note). |
| 29 | KEEP | Deep-input guards | vendor/vbm-json/LeanJson/Policy.lean:10 (`maxDepth` 512); LeanJsonSimd/ParseSimd.lean:939 (`simdLimit` 64 MiB); spec/LungSpec/FleetView.lean:57 (`canonDepth` 64); spec/LungSpec/Money.lean:71 (`maxScale` 30) | 512; 64 MiB; 64; 30 | stack and memory; unbounded decimal arithmetic | Machine; refuse typed. Keep. Types' own ranges (`maxTimeoutMs` 2^32-1, `maxDeadlineMs`) are the substrate's word size, not policy. |
| 30 | KEEP | Telemetry sink: `batch_rows`, `poll_ms`, `timeout_ms` | spec/LungSpec/TelemetryShip.lean (`SinkCfg.ofProfile`); docs/limits.md | profile data, required | memory and HTTP payload per insert; CPU between passes | Machine, no default of ours. Keep. |
| 31 | KEEP | Evidence retention | spec/LungSpec/WorkRun.lean:298 (`retain` 60) | 60 runs | disk | Prunes the default directory only. Keep, but undocumented in `docs/limits.md`. |
| 32 | KEEP | Retry backoff curve and jitter | spec/LungSpec/Agent.lean:189-194 (`jexp`: 500 ms doubling to 10 s; `Retry-After` up to 120 s); spec/LungSpec/Reply.lean:418-422 (jitter 80..120 %, `sleepMs`) | 500 ms..10 s; 120 s; ±20 % | hammering a provider; a provider asking for an absurd wait | Pacing, not a count. Keep (the COUNT is CONVERT, above). |
| 33 | KEEP | Depth guard | spec/LungSpec/RoleGuard.lean (`chiefChildDepth`); `LUNG_DEPTH` | depth 0 or 1 | a fork bomb of agents | Machine and money. Keep. Tier 1 checks it. |
| 34 | KEEP | Context shaping fractions and `keepTurns` | spec/LungSpec/Policy.lean (ctxLimit = twice the working budget; elide at half; compaction 3/4; note 1/8; tail 1/4; `noteBytes` 300 :126); vendor/vbm-context/VbmContext/Budget.lean:9 (`keepTurns` 4) | fractions; 300 bytes; 4 turns | (not a cap) how a long context is folded into handles | Derived from the window, nothing refused, `recall` reads it all back. Not in `docs/limits.md` as `keepTurns`; add it. |
| 35 | KEEP | Test and gate runaway ceilings | scripts/test_*.sh (`timeout 60` x93, `timeout 90` x15, `timeout 120` x9, 20 x2, 30, 40 x1); .land/land.conf:16 (`LAND_RC_TIMEOUT` 3600); scripts/tier1.sh:22-23 (time log trimmed at 2000 lines to 1000) | 60..120 s per test; 3600 s | a hung test blocking the one lander; disk | Machine. Known cost: a test failed in parallel under load and passed alone (tier1.sh:63-64). Keep, but they are 93 literals spread over 40 files; one ceiling per file would say the same thing. |
| 36 | KEEP | Display truncations of log lines | spec/LungSpec/Provenance.lean:346, InterpPlan.lean:101,127 (`take 100`); ToolPorts.lean:43 (`take 110`); ChiefShow.lean (`take 60`); ServePlan.lean:74,169 (label 70); Say.lean:72 (`take 70`); CliPlan.lean:197 (`take 200`); Asks.lean:369 (`take 80`) | 60..200 characters | (not a limit on a model) one line for a human | The full text is carried beside (`some msg`, the journal). Not read by a model. Keep; if any line is ever fed back to a model, it is a hole: check `Provenance.lean:346`. |
| 37 | KEEP | Reasoning log tiers (unwired) | spec/LungSpec/ReasoningTier.lean:28-30 (100 runs, 30 and 180 days) | 100; 30 d; 180 d | (not a cap) privacy horizon of stored reasoning text | STATUS unwired. A retention policy, not a runaway guard. Keep out of this audit's slices. |
| 38 | DELETE | Follow-up ring | spec/LungSpec/RunLimits.lean:58 (`followCap`), 137; `LUNG_FOLLOW_CAP`; spec/LungSpec/Ring.lean | 16 at once | an unbounded queue | At most 16 x admission cap (a quarter of the window) of memory, about a megabyte. The cost of the number is real: the 17th steer is REFUSED with `queueFull`, a hole for a human's words. An inbox that spills to the journal as handles harms nothing. No harm found that justifies the refusal. |
| 39 | DELETE | Mailbox of 8 per actor | impl/Lung/Sim.lean:50 (`cap`), impl/Lung/Runtime.lean (`cap` parameter) | 8 | `docs/limits.md` lists it "under review, until a harm is named" | No harm found. Only the simulator and the runtime theorems use it. |
| 40 | DELETE | Wake budgets of chief/steward (6 and 12 per hour) | docs/limits.md only | 6 / 12 | (none named) | Not found in `impl/`, `spec/` or `scripts/`: the roles were retired (decision 0049). A document line for something that does not exist. Delete the line. |
| 41 | DELETE | Tasks per steward `LUNG_MAX_TASKS` default 8 | spec/LungSpec/MeshPlan.lean:33,68 (`commissions.getD 8`); spec/LungSpec/RoleSetup.lean:110 (`parseNat ... 8`) | 8 | a fork bomb | The depth guard is the fork-bomb ceiling; WorkEnv sets `LUNG_MAX_TASKS=1` for every pool worker. A default of ours for a retired role. Delete the 8 (required or absent). Not confirmed that nothing else starts a steward. |
| 42 | DELETE | Python helper output bound | impl/Lung/guest.py:33-34 (`MAX_LINES` 2000, `MAX_BYTES` 50 KB) | 2000 lines / 50 KB | one print flooding the context | The spill to a file with a pointer is the right thing and stays; the LITERAL is a second excerpt rule beside `Limits.excerptBytes` (derived from the window). Use the derived one. `docs/limits.md` already lists it under review. |
| 43 | DELETE | `windowFallback` and `ctxBudgetDefault` | spec/LungSpec/Policy.lean:95,98,101 (128000; excerpt default 96000) | 128000 tokens | a run with no window to size its context by | A guessed number nobody chose, used when `LUNG_WINDOW` and the provider's list are both silent. Docs say a money setting that cannot be read is "a refusal to run under a number nobody chose"; the same for the window: refuse, naming `LUNG_WINDOW`. What happens without it: a usage error, typed, before any call. |
| 44 | DELETE | Cost-unit weights `cachedPerMille` 100, `outputPerMille` 4000 | spec/LungSpec/Policy.lean:34,37; RunLimits.lean:63-66 | 100; 4000 | (prices of the legacy budget) | Prices of the cost-unit budget, which dies when `LUNG_SPEND=1` is the default. Real prices come from the route (`LUNG_PRICE_*`). Delete with the budget. |
| 45 | DELETE | `usd_cap` in the host profile | docs/pool-hosts.md:28; docs/limits.md:64; docs/temporary.md:8; only test fixtures in impl/Lung/WorkProfileCheck.lean | 10 | ("one item taking a host") | No reader in `impl/` or `spec/`. docs/temporary.md says the old fixed limit "killed productive runs" and money enforcement replaced it. Delete from the two pages. What happens: nothing. |
| 46 | DELETE | Shell defaults of the old claim still named in `WorkMain` | impl/Lung/WorkMain.lean:270,301,306 (`secondsOr ... 900/900/21600/900`); spec/LungSpec/ServeRun.lean:518 | 900; 900; 21600; 900 | (none: they are the old shell's `//` defaults) | `WorkProfile.lean` states the rule "every number a worker uses is the host profile's, a missing one is a typed refusal" and is unwired; `WorkMain` still guesses. Wire `WorkProfile` or delete the defaults. What happens: a profile missing a key is refused naming it, as for the other keys. |
| 47 | DELETE | vendor `excerptBytes` 8192 | vendor/vbm-context/VbmContext/Budget.lean:6 | 8192 bytes | (the typed excerpt cut deleted from lung per docs/limits.md) | The lung page says this was deleted; the vendored constant is still there and `Policy.lean` imports its module. Not confirmed that it is unused. If unused, delete in the family library. |

## Ordered conversion slices

Each slice: the spec first (an unwired module, proved, with a non-vacuity witness), then the wiring behind a key that defaults OFF (a host
profile `agent_env` key or a profile key), then, when the key is on, the number is not read; the number is deleted only when the key is
on everywhere and has been measured. The shared design is `LungSpec.CallProgress`, which is already written and is the template: a
`moment` (when to ask), a `wire` (the typed question over typed observations; a field that cannot be observed is `null`, never a
guess), a `table` (answer to decision; a confident low answer = stuck; anything else, and an unreachable or undecodable judge, WAITS),
a `recordOf` (every judged moment is written beside the Judge's trail so the judge's quality can be measured).

**S0. Make the runaway ceilings the only numbers (precondition).** Wire `LungSpec.WorkProfile` into `lung-work` (it is stated and unwired):
`orchestrate_wall_s`, the fuse, `calls_per_hour` become required profile keys with a refusal that names the key; delete the
`secondsOr ... 900/21600` guesses; move lease and beat from `pool/loop` to the profile; delete `usd_cap` from `docs/pool-hosts.md` and
`docs/limits.md`. Reason it is first: the other slices fall back on these ceilings, so they must be explicit and one place. Gate:
`scripts/test_work.sh`. No behaviour change on a profile that already carries the keys.

**S1. Model call: turn `LUNG_CALL_PROGRESS` on, delete the 90 s.** The spec and the test exist (`LungSpec.CallProgress`,
`scripts/test_call_progress.sh`). Steps: (a) run it ON for one host's `agent_env` and compare the trail (`call_progress` records) against
what happened next, with the 300-call cap and a spend fuse in place; (b) make it the default when `LUNG_SPEND=1` (the fuse is then the
ceiling); (c) delete `httpMs`, `LUNG_TIMEOUT_MS`, `providerStall`'s retry; (d) make `substrate/http.c` refuse timeout 0 instead of reading it as
120 s. Observations still missing (`null` today): bytes received, connected, status; add them in the substrate (a counter read between
the poll steps), because without them the judge sees only elapsed time and size.

**S2. Python strike progress.** New spec `LungSpec.StrikeProgress` (beside `PyStrike`). Observations (typed, read from `/proc` of the strike's
process tree, never from its output text): ms since start, CPU ticks of the tree now and at the previous look, number of live
children, bytes written to stdout/stderr since the last look, ms since the last byte. Question `strike_progress` (yes/no: is this strike still
working). Moment: the doubling schedule of `CallProgress.moment`, starting at the slowest strike this process has finished (with none finished,
the first look is at the item wall's share, never earlier: no constant). Table: only a confidently low answer, twice in a row, kills the
guest (as the timeout does now); unreachable judge waits. Key `LUNG_STRIKE_PROGRESS=1`, default OFF; when on, `pyMs` is read as "none".
Delete `pyMs`, the three py defaults (600000, 120000, 900000) and `PyStrike.overdue`'s number when on everywhere.

**S3. Setup and attempt progress: prep, build, the agent attempt (`prep_s`, `build_s`, `wall_s`) and the git clone/fetch.** Reuse S2's
observation type (a child process tree) as one module `LungSpec.ProcProgress`, so the three questions share one table. Wiring in
`lung-work` (`WorkCalls.hookCall`, `prepCall`, `buildCall`, `WorkLaunch.agentCommand`): replace `timeout --foreground N` by a supervised child
that the harness watches and the judge is asked about at the doubling moments. For the attempt, add the journal's growth (the spec of what a
journal line count means is `LungSpec.Journal`) and the calls completed to the observation. Key `progress_steps=1` in the host profile, default
OFF; when on, `prep_s`, `build_s`, `wall_s` are not read. Keep `orchestrate_wall_s` (the backstop) and the 20 s/60 s `--kill-after` (grace after a
decision, not a deadline).

**S4. Verify rounds (`verify_rounds`, `LUNG_VERIFY_ROUNDS`, `RoleGuard.gateRounds`).** The orchestrator's judge (`LungSpec.OrchJudge`,
`JudgeRound`, `JudgeShadow`) already asks whether the repairs converge and records what each source would have decided. Steps: (a) read the
records with `lung-judge-report`: tasks the number stopped that the judge would have continued, and the reverse; (b) add the observation the
judge lacks, the typed set of failing checks of each round (an id list, not log text), so "the same checks fail again" is data; (c) key
`judge_rounds=1` in the profile: rounds continue while the judge is not confidently low, the number is not read. The fuse and the item wall
bound it. Delete `verifyRounds` from `WorkEnv.Profile`, the `6/5` in `RoleGuard.gateRounds`, and `scripts/task:106`.

**S5. Provider retries (`maxAttempts` 3).** After S1. The spec module `LungSpec.ProviderProgress` over the typed failure classes already
seen in this session (class, `Retry-After`, count of consecutive failures of the same class, time since the first): question "is the provider
recovering"; an unreachable judge keeps retrying with the existing backoff curve (the curve is pacing and stays). Key `LUNG_RETRY_JUDGED=1`.
The fuse and the item wall bound it.

**S6. Doom loop (`doomLimit` 2).** Low priority (cheap and the harm is real; no incident shows it biting). Spec: a repeat whose result
digest equals the previous one is "no new information"; the refusal becomes a judged nudge. Delete the duplicate `Turn.doomLimit`.

**S7. Heartbeat `stalled` (600 s).** Low priority: it kills nothing. Move the label to the judge over the journal's growth; keep `deadAfter`
30 s (liveness, a typed fact).

**S8. Requeue-once and the feeding circuit.** Low priority and last: they protect money across items and nothing replaces them until the
observation exists. Spec: "did the cause change since the last block of this kind" over (block kind, main's sha, the host binary's sha); retry
when it changed, stop feeding when it did not. Keep the numbers until then.

**Deletions that need no slice (one change each, any order):** the follow-up ring, the mailbox, the wake-budget line, `LUNG_MAX_TASKS`'s 8,
the guest's 2000/50 KB literal (use `excerptBytes`), `windowFallback` (refuse naming `LUNG_WINDOW`), the cost-unit weights with the budget,
`usd_cap`, the vendored `excerptBytes` (after checking it is unused), and the corrections to `docs/limits.md` listed above.

## What I doubt (not checked)

* Whether `LungSpec.WorkProfile.fuseOf` is what `WorkMain` actually reads for the fuse; I did not find the read in `WorkMain.lean` by grep.
* That nothing outside `impl/`, `spec/`, `scripts/` reads `usd_cap` (the five-host fixtures in `WorkProfileCheck.lean` write it; a host's own
  `host.json` may carry it harmlessly).
* That the vendored `VbmContext.Budget.excerptBytes` (8192) is unused; `Policy.lean` imports that module.
* The 93 `timeout 60` literals in `scripts/test_*.sh` were counted, not read one by one; the tests' runaway ceilings are listed as one row.
* I did not read `pool/claim`'s replacement paths beyond `pool/loop`, `lung-q`, `enqueue`, `repo-cache`; the `.land/` vendored lander's own
  timeouts (`LAND_RC_TIMEOUT` 3600 aside) are outside this part.
* Line numbers come from grep at this commit; I did not open every file around its hit.
