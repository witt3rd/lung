# Which tests of the old pool shell can be deleted, which must be ported, and what replaces each

Study (docs only, nothing built or run: every row below is from reading the scripts and what they exercise). Decision 0043, "Slice 5 begun", says the shell `pool/claim` and its siblings go once the tests that exercise them are replaced. The live path is `pool/loop` -> `lung-serve` -> `lung-work` -> `lung-orchestrate` -> `scripts/task`.

## 1. Result

| class | meaning | rows |
|---|---|---|
| **A** | a feature of the live path, covered by a named case or suite | **82** (26 covered elsewhere, 56 `A†`: tests that stay as they are) |
| **B** | a feature of the live path with NO covering test | **9** rows = **6 replacement tests** (section 4) |
| **C** | retired (mock worker, the shell's repair loop, the shell's digest and `close` calls, the `route`/`sessions` profile switches, the budget that follows the route, the git queue): safe to delete with its test | **31** |
| | total | **122** rows |

Per script (A / B / C):

| script | rows | A | B | C | verdict |
|---|---|---|---|---|---|
| `scripts/test_pool_claim.sh` | 32 | 9 | 7 | 16 | DELETE, after the B rows are covered |
| `scripts/test_pool_route.sh` | 34 | 17 | 2 | 15 | DELETE, after the B rows are covered |
| `scripts/test_task.sh` | 22 | 22 `A†` | 0 | 0 | KEEP: it tests `scripts/task`, which is live (only a comment and one message name `pool/claim`) |
| `scripts/test_provider_stall.sh` | 5 | 5 `A†` | 0 | 0 | KEEP: it tests the agent binary (the claim is only named in a comment) |
| `scripts/test_session.sh` | 29 | 29 `A†` | 0 | 0 | KEEP: it tests `lung-agent` verbs (one comment, L73, names the claim) |
| total | 122 | 82 | 9 | 31 | |

`A†` = the feature is live and its test is the test itself, which stays (nothing in `test_serve.sh` or `test_work.sh` covers `scripts/task` or `lung-agent`: both stub them). So only the first two scripts are really "claim tests". **`test_task.sh`, `test_provider_stall.sh` and `test_session.sh` are not to be deleted or ported**: they only need their comments and one failure message edited when `pool/claim` is gone (and `scripts/tests-map.txt` regenerated: it lists `pool/claim` as a dependency of `test_task.sh`).

How to read the rows: a row is one `ran_case` site (one place that counts a case). Where a site is inside a loop or a function that runs several times, the row says so; the script's printed `ran: ... N cases` is larger than its row count for that reason (`test_pool_claim.sh` runs its `item` function five times, `test_task.sh` its `crew`, `fast` and `gate` functions two, two and three times and its unsafe-id loop six times, `test_pool_route.sh` its A2 loop three times). `Lnn` is the line of the script. Covering names: `test_serve.sh Lnn` and `test_work.sh Lnn` are lines of those scripts; a name with a dot (`WorkEnv.route_model_wins`) is a theorem of `spec/LungSpec/`; `...Check` is the suite of `impl/Lung/` that runs the spec against the real tool.

## 2. Rows for the two scripts to delete

### 2.1 `scripts/test_pool_claim.sh` (32 rows)

| case | what it checks | class | covered by / what replaces it |
|---|---|---|---|
| L35 | the git queue opens on a local bare remote | **C** | the git queue (`pool/lung-q-git`) is retired; the live store is pgmq via `lung-queue`/`lung-serve` |
| L39 | the test registers its host in the git queue (`queue-git append register`) | **C** | git-queue setup only |
| L61 | `pool/enqueue add` puts an item with its brief (incl. the `mock:` field) in the git queue (runs once per item: ok1, bl1, fa1, st1, jp1) | **C** | setup for the mock worker; `pool/enqueue` itself stays (see section 6) |
| L89 | an `ok` item ends `landed`/`verified`, with a sha that is a commit of the project whose message has `Task-ID: <id>` | **A** | test_serve.sh L56 (summary `landed,verified,e999067`); `LungSpec.WorkOutcome.outcomeOf` (done + exit 0 = verified); `Lung.DispatchRunCliCheck` (a) |
| L90 | the run left no worktree behind | **A** | test_work.sh L32 (worktree destroyed), L33 (run record), L34 (scratch); `WorkSteps.endAct_wtRemove` |
| L93 | a run that typed `blocked(missingInput)` ends blocked with that kind and no sha | **A** | `WorkOutcome.outcomeOf_blocked_kind`, `outcomeOf_no_sha`; `DispatchRunCliCheck` (b) (a typed stop keeps its kind, `landedSha` null) |
| L96 | a failed provider call ends as a typed blocked, never a done run, no sha | **A** | `WorkOutcome.outcomeOf_noEnd` (no typed end = blocked/noOutcome); `OrchestrateTaskAgentCheck` (no typed end is a typed `noFinish`) |
| L102 | THE JOURNAL PATH: the typed record of a done run is found at the path `scripts/task` writes under the journals directory the caller hands it, so the item lands (a wrong path would end EVERY item `blocked(noOutcome)`) | **B** | B6: nothing ties the two halves in the live path. `scripts/task` writes `<dir>/task-<id>.journal` (pinned by test_task.sh L84, which stays); `lung-work` reads `WorkRun.journalPath scratch tid` and sets `LUNG_TASK_JOURNALS=<scratch>/journals` (`WorkLaunch.seams`); no theorem or test says the two are the same string |
| L104 | the host profile's `tmp` key is honoured: the scratch is made under it and none is left in the caller's TMPDIR | **B** | B3: in the live path `pool/loop` (shell) exports `TMPDIR` from the profile's `tmp`; `lung-work` only reads `TMPDIR` (test_work.sh L34). Nothing tests the `tmp` key |
| L106 | every item ended exactly once (no duplicate outcome events) | **A** | test_serve.sh L54 (`lung.finish` called exactly once); the store's fenced finish is a law of `pool/conformance.sh` |
| L107 | exactly the two `ok` items landed | **A** | an aggregate of rows 89/93/96: `WorkOutcome.outcomeOf_no_sha`, `outcomeOf_range`; test_serve.sh L56 and L63 |
| L108 | an item that did not land reports no sha | **A** | `WorkOutcome.outcomeOf_no_sha`; `DispatchRunCliCheck` (b) and (c) (a blocked item's `landedSha` is null, a forged base cannot make it landed) |
| L109 | a `verified` item always carries a hex sha of 7 or more characters | **A** | `WorkOutcome.outcomeOf_no_sha` (no sha is never done/verified); `DispatchRunCliCheck` (a) (landed commit as seven characters) |
| L111 | nothing was pushed: main did not move (the landing was SIMULATED by `LUNG_LAND=mock`) | **C** | the mock landing (`LUNG_LAND=mock`) is retired; the real lander is `Lung.OrchestrateLanderCheck` |
| L113 | a blocked item's branch is KEPT with its commit (the artifact rule) | **A** | test_work.sh L76 (`reap` keeps a branch that never landed; one code path serves run and reap); `WorkSteps.endAct_branchDelete`, `WorkRun.branchDelete_only_landed_foreign` |
| L147 | `pool/enqueue add ses1` (the sessions part) | **C** | git-queue setup, mock worker |
| L167 | two rounds: the lander refuses the first (exit 13), the second lands; the item ends `landed`/`verified` with a sha | **C** | the SHELL's repair loop (`repair_rounds`, `sessions` key). Live counterpart: the orchestrator's vectors `repair-after-red-checks` and `two-repairs-then-lands`, run by `Lung.OrchestrateCheck` |
| L169 | the stub lander ran exactly twice | **C** | shell repair loop (the stub lander is the shell's) |
| L171 | the session item kept a `*.journal` under `kept/<id>/journals/` | **B** | B4: `lung-work` copies `<scratch>/journals` into the evidence (`WorkMain.keepEvidence`); test_work.sh L36 checks only `orch-spec.json`, `orch-report.json`, `change.patch` |
| L172 | exactly ONE journal file for the task | **C** | this was the shell's rename-apart (`mv ... .rN.journal`, claim line 564) switched off; no live code renames a journal |
| L173 | no journal was renamed `.rN` | **C** | same |
| L174 | the one journal holds the TWO rounds' round ends (a repair round continues the SAME journal) | **B** | B1: the agent-level half is test_session.sh L50; the `scripts/task --continue ID FILE` half (what `Lung.OrchestrateTaskAgent` really runs) has no test |
| L175 | the run end (`kind:outcome`) was written exactly once, by `lung-agent close` | **C** | only the shell calls `close` (no caller in impl/, scripts/task or the orchestrator); the verb stays and test_session.sh C/C2/C3/F pin it |
| L176 | the log says `close ses1: [close] ... ended the run` | **C** | a log line of the shell |
| L178 | the continued round's request extends the first (earlier messages a byte-identical prefix) THROUGH `scripts/task --continue` | **B** | B1: agent level is test_session.sh L53; through the script it is not tested |
| L187 | the continuation's request carries the failure WHOLE with the shell's typed header (`the kind of round is tier1`, `the lander exited 13`) and the lander's complete output | **C** | the header format is the shell's (`PoolSession.wholeFailure`). The live feedback is the vendored `Feedback.text` written whole to `feedback-N.txt`: `OrchestrateAgentCheck` (b), `OrchestrateLanderCheck` (whole log), and `--message-file` in test_cli_golden.sh |
| L196 | the continuation was NOT sent a digest of earlier rounds (`What the earlier rounds saw`) | **C** | the digest path (`rounds.txt`) is shell-only; the orchestrator never makes a digest |
| L201 | `pool/enqueue add ses2` | **C** | git-queue setup |
| L204 | a blocked item under the sessions switch ends blocked with its own kind (the harness reads the LAST ROUND END, and commits nothing) | **B** | B2: the Lean readers are covered (`OrchestrateEndCheck` (d), `WorkOutcome.outcomeOf_blocked_kind`), but `scripts/task`'s own commit gate under `LUNG_TASK_SESSION=1` (reads `round-end`, task L123) is never run: test_task.sh runs its gate with the session OFF, and the live launch sets it ON (test_work.sh L43) |
| L206 | the blocked session item kept a journal | **B** | B4 (same as L171) |
| L207 | the run end of a blocked session item was written exactly once | **C** | `close`, shell only (as L175) |
| L208 | the log says `close ses2 ... ended the run: [blocked(missingInput)` | **C** | a log line of the shell |

Two observations on this script. (1) Its `st1` item (`stall`, L98) has no assertion of its own: the header promises `stall -> blocked(providerStall)` but the only checks that touch it are the aggregate rows L106 to L109. The stall is really tested by `test_provider_stall.sh` (agent level) and by `WorkOutcome` (`blocked` kinds). (2) Rows L89 to L96 and L106 to L109 are the shell claim's own typed-outcome table; its live twin is `LungSpec.WorkOutcome`, which `Lung.WorkOutcomeCheck` compares with the shell's `case` and `jq` text COPIED into the suite (not read from `pool/claim`), so deleting `pool/claim` does not break that suite.

### 2.2 `scripts/test_pool_route.sh` (34 rows)

| case | what it checks | class | covered by / what replaces it |
|---|---|---|---|
| L102 | key `route` ABSENT: the router is never run | **C** | the live `lung-work` always asks the router (`WorkMain.askRouter`, unconditional); the `route` profile switch is retired |
| L103 | key absent: the launcher carries the profile's `model` | **A** | `WorkEnv.no_route_model`; `WorkEnvCheck` (route none, against the shell's order) |
| L104 | key absent: the launcher keeps the profile's `agent_env` `LUNG_REASONING` | **A** | same (`WorkEnvCheck`, `WorkEnv.lastOf_base`) |
| L105 | key absent: the outcome event has no `route` member | **C** | *route record*: the live finish event has no routing member at all (see D1) |
| L109 | key 0, 2 or "yes" is off too (router not run, no member) | **C** | the switch is retired |
| L117 | key 1: the router is run | **A** | test_work.sh L45 (the routed model reaches the launch) and L54-L55 (a router that refuses is run and said) |
| L118 | the router is handed the item's OWN body (`intent`, `route_class`, `route_reasoning`) | **B** | B5: `WorkSteps.routerFile` builds that file with no theorem or test; the stub `route` of test_work.sh does not look at its argument |
| L120 | the launcher carries the route's model | **A** | test_work.sh L45 (`LUNG_MODEL=routed/m`); `WorkEnv.route_model_wins` |
| L121 | the launcher carries the route's reasoning level | **A** | `WorkEnvCheck` (route cases against the shell's order), `WorkRun.routeOf_answered`, `WorkEnv.route_keys` |
| L123 | the route's model is the LAST `LUNG_MODEL` (wins over profile and `agent_env`) | **A** | `WorkEnv.route_model_wins` and its witness |
| L124 | the route's level is the LAST `LUNG_REASONING` | **A** | `WorkEnvCheck` (ordered member list against the shell); `WorkEnv.lastOf_append` |
| L125 | the event records class and level, typed | **C** | *route record* (D1) |
| L130 | BUDGET FOLLOWS THE ROUTE: with `usd_cap` and the class's prices `LUNG_BUDGET=4000000` | **C** | deleted by decision 0043 ("the budget that follows the route"): the orchestrated agent runs under an exact money fuse (`WorkProfile.fuseOf`, `WorkPrompt.picoOfUsd`; test_work.sh L39 checks the routed class's fuse) |
| L132 | an explicit profile `budget` is not overridden by the route | **C** | same (`LUNG_BUDGET`/`rb` block deleted) |
| L134 | the event records the model and reasoning, typed | **C** | *route record* (D1) |
| L136 | the event records where each field came from (`item/router`) | **C** | *route record* (D1) |
| L140 | the stub lander's exit 13 gives the run a REPAIR ROUND (2 worker rounds): the precondition of the next case | **C** | the shell's repair loop |
| L141 | the router runs ONCE per run, not once per repair round | **B** | B5: the live property holds by construction (`WorkMain` asks once before the plan) but no test counts router calls |
| L142 | the run's log line says `route r1: class everyday (item), level high (router), model ..., reasoning high` | **C** | a log line of the shell (the live `lung-work` prints its own `route ID: class ...` for people; nothing decides on it) |
| L149 | key 1 and a REFUSING router: the router was run | **A** | test_work.sh L54-L55 (`ROUTE=refuse`) |
| L150 | a refused routing falls back to the profile's `model` | **A** | `WorkRun.routeOf_unanswered`; `WorkEnv.no_route_model`; `WorkSteps.routeFor_unanswered` |
| L151 | a refused routing keeps the profile's `agent_env` reasoning | **A** | same |
| L152 | a refused routing records no class and no level in the event | **C** | *route record* (D1) |
| L154 | a refused routing records both sources as `default` | **C** | *route record* (D1) |
| L156 | the event names the model the run used | **C** | *route record* (D1) |
| L157 | the run says `the router refused` | **A** | test_work.sh L55 (`the router refused` said) |
| L166 | a class entry with no `cache` key appends no `LUNG_CACHE` | **A** | `WorkEnv.route_keys` (`LUNG_CACHE` iff the class word is `breakpoint`); `WorkRun.routeOf_cache_read`; `WorkEnvCheck` cache words |
| L167 | the routed class reached the launcher (guards the case above) | **A** | test_work.sh L45 |
| L170 | `cache: breakpoint` exports `LUNG_CACHE=breakpoint` as the last one | **A** | `WorkEnv.route_keys`, `routeOf_cache_class`; `WorkPlanCheck` (route with `cache := breakpoint`) |
| L171 | the launcher carries exactly one `LUNG_CACHE` | **A** | `WorkEnv.route_keys` (the member exists iff `breakpoint`, with that value); `WorkEnvCheck` |
| L172 | the run says `class everyday takes the cache marker` | **C** | a log line of the shell (the live path prints nothing) |
| L174 | appending the cache member did not lose the route's model | **A** | `WorkEnv.route_model_wins` |
| L177 | a default route (router refused) appends no cache member | **A** | `WorkRun.routeOf_unanswered` (no cache word, no class) |
| L180 | the route key OFF: no registry is read, no cache member | **C** | the switch is retired |

**D1, the "route record" rows (L105, L125, L134, L136, L152, L154, L156: seven rows, class C).** The shell claim wrote a `route` member into the item's finish event (class, level, model, reasoning and where each came from). The live finish event is built by `lung-serve`/`DispatchRunCli` from the worker's report and carries no such member (`DispatchRunCliCheck` pins its fields: outcome, kind, `landedSha`, sha, calls, project, host, what). I found no reader of the `route*` fields in `impl/`, `spec/` or the skill, so I class these as retired by omission, not as a feature to port. **This is a loss of information (which model ran an item is no longer in the store); if anyone wants it, it is a new feature (put the route in the worker's report), not a port**: the captain's call.

## 3. Rows for the three scripts that stay

### 3.1 `scripts/test_task.sh` (22 rows, all `A†`)

| case | what it checks | class | covered by / what replaces it |
|---|---|---|---|
| L19 | the mock model server is ready (harness precondition of `crew`, runs twice) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. Mock-server precondition, not a feature.  |
| L22 | `scripts/task <id> <prompt>` runs the mock crew through the real jail and exits 0 | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L26 | with no verifier configured the result is said to be NOT verified | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. `Lung.TaskVerifyCheck` covers the verify-command choice.  |
| L27 | branch `agent/7-t1` exists | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L28 | the crew's edit is committed on `agent/7-t1` | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L29 | the commit carries `Task-ID: 7-t1` | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L30 | main did not move | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L32 | a second ask with the same task number (`8-t1`) gets its own branch | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L33 | the two `t1`s have two worktrees | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L37 | an unsafe task id (`../x`, `a/b`, `..`, `-x`, `a..b`, empty) is refused (six executions) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L39 | an unsafe id made no worktree | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L47 | `scripts/task` with a launcher prefix (`LUNG_TASK_LAUNCH`) runs | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L48 | the launcher wrapped the agent command | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L55 | the mock server is ready (`fast`, runs twice) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. Mock-server precondition, not a feature.  |
| L61 | the repository's own fast checks (`LAND_GATES_CMD`) verify a good change (exit 0) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. `Lung.TaskVerifyCheck` covers the verify-command choice.  |
| L62 | the fast-checked change is committed | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. `Lung.TaskVerifyCheck` covers the verify-command choice.  |
| L64 | a change failing the repository's own fast checks is NOT verified (exit 1) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. `Lung.TaskVerifyCheck` covers the verify-command choice.  |
| L74 | the mock server is ready (`gate`, runs three times) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. Mock-server precondition, not a feature.  |
| L82 | under `LUNG_TASK_OUTCOME=1` a `done` run is committed (exit 0) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L84 | `scripts/task` wrote the journal `<LUNG_TASK_JOURNALS>/task-<id>.journal`, the exact name the shell claim read the typed outcome from (the live reader is `WorkRun.journalPath`: see B6) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays. Writer half of B6.  |
| L87 | a `blocked(missingInput)` run exits 2 and names its typed kind | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |
| L89 | a blocked run is committed NOTHING and its work stays in the worktree (issue #143) | **A†** | `scripts/task` is the live agent step (`Lung.OrchestrateTaskAgent` runs it; `test_work.sh` stubs it): this test is its only cover and stays.  |

### 3.2 `scripts/test_provider_stall.sh` (5 rows, all `A†`)

| case | what it checks | class | covered by / what replaces it |
|---|---|---|---|
| L24 | A: a route that never answers ends `providerStall` after two calls, quickly | **A†** | the agent binary's call deadline (`LUNG_TIMEOUT_MS`, `Agent` maps a timeout to `providerStall`, `Outcome` types it); the pool end of it is `WorkOutcome` (a typed `blocked` keeps its kind). Stays. |
| L28 | B: with `LUNG_OUTCOMES=1` the end is `blocked(providerStall)` with the words of what to do | **A†** | the agent binary's call deadline (`LUNG_TIMEOUT_MS`, `Agent` maps a timeout to `providerStall`, `Outcome` types it); the pool end of it is `WorkOutcome` (a typed `blocked` keeps its kind). Stays. |
| L32 | C: a slow stream that keeps sending data is NOT cut | **A†** | the agent binary's call deadline (`LUNG_TIMEOUT_MS`, `Agent` maps a timeout to `providerStall`, `Outcome` types it); the pool end of it is `WorkOutcome` (a typed `blocked` keeps its kind). Stays. |
| L37 | D: an SSE keepalive-only stream is no progress: two calls, `providerStall` | **A†** | the agent binary's call deadline (`LUNG_TIMEOUT_MS`, `Agent` maps a timeout to `providerStall`, `Outcome` types it); the pool end of it is `WorkOutcome` (a typed `blocked` keeps its kind). Stays. |
| L41 | E: keepalives then a slow data stream is not cut | **A†** | the agent binary's call deadline (`LUNG_TIMEOUT_MS`, `Agent` maps a timeout to `providerStall`, `Outcome` types it); the pool end of it is `WorkOutcome` (a typed `blocked` keeps its kind). Stays. |

### 3.3 `scripts/test_session.sh` (29 rows, all `A†`)

| case | what it checks | class | covered by / what replaces it |
|---|---|---|---|
| L30 | A: round 1 of a session runs (exit 0, 2 calls, the edit made) | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L31 | A: round 1 records a round end | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L32 | A: round 1 writes no run end | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L33 | A: the round's report is the outcome's words | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L34 | A: the round end is announced `[session] round ended:` | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L35 | A: `outcome JOURNAL` at a round end says `none` | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L40 | A2: `--recover` of a round end is not refused | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L41 | A2: `--recover` does not treat a round end as the run's end | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L49 | B: `--continue JOURNAL --message` runs round 2 (mock requires the key) | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L50 | B: round 2 records a second round end | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L51 | B: round 2 writes no run end | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L52 | B: round 2's report is its outcome | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L53 | B: the first request's messages are a byte prefix of round 2's; same tools; the message is in the history | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L65 | B2: the continuation's message is admitted exactly once | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L68 | C: `close JOURNAL JSON` appends the run end | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L69 | C: exactly one run end | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L70 | C: `outcome JOURNAL` reads what `close` wrote | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L74 | C1b: `round-end JOURNAL` reads the LAST round end's payload (the one claim-related comment: `pool/claim`'s `sessions` key, L73) | **A†** | the only claim-related rows (they name `pool/claim`'s `sessions` key in a comment): the verb is live (`scripts/task` reads it, `OrchestrateEnd` reads the same record). `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L77 | C1b: a journal with no round end says `none` | **A†** | the only claim-related rows (they name `pool/claim`'s `sessions` key in a comment): the verb is live (`scripts/task` reads it, `OrchestrateEnd` reads the same record). `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L81 | C2: `close` of a closed journal is refused and writes nothing | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L84 | C3: a bad outcome JSON on a closed journal is refused | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L86 | C3: an outcome JSON that does not decode is refused | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L92 | D: `--continue` of a closed journal is refused with the reason | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L93 | D: the refusal says no model call was made | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L94 | D: no model was called | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L101 | E: `--continue` of a journal with a call in flight is refused | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L105 | E2: `--continue` of a journal that never ran is refused | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L110 | F: switch off, `finish` ends the run as before | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |
| L112 | F: `close` of a journal that already has a run end is refused | **A†** | `lung-agent --continue/close/round-end` are live verbs (`--continue` is what `OrchestrateTaskAgent` runs through `scripts/task --continue`); `close` has no live caller but is pinned here and in `test_cli_golden.sh`. Stays. |

## 4. The (B) rows: what a replacement test must check (six tests, all in files that already exist)

| id | rows | the replacement |
|---|---|---|
| B1 | claim L174, L178 | in `test_task.sh`: run `scripts/task ID prompt` under `LUNG_TASK_SESSION=1` on the mock model with a `finish`, then `scripts/task --continue ID MSGFILE`; assert the mock's second request starts with the first request's messages (as `test_session.sh` B does, but through the script), carries the file's text whole, and the ONE journal holds two `roundEnd` records |
| B2 | claim L204 | in `test_task.sh`, `gate()` with `LUNG_TASK_SESSION=1`: a `blocked` round end exits 2 and commits nothing, a `done` one commits (the script then reads `round-end`, not `outcome`, task L123; today `gate()` runs with the session OFF and the live launch sets it ON) |
| B3 | claim L104 | the profile's `tmp` key is applied today by the SHELL `pool/loop` (it exports `TMPDIR`), not by `lung-serve`. Decide: move it into `lung-serve` (the worker's `TMPDIR` is a function of the profile: a spec function and a `test_serve.sh` case where the fake `lung-work` records `TMPDIR`), or leave it in `pool/loop` as an untested line. This is the one B that needs a decision, not just a test |
| B4 | claim L171, L206 | in `test_work.sh`: a stub orchestrator that leaves `<scratch>/journals/task-<id>.journal`; assert `kept/<id>/journals/task-<id>.journal` exists after a run and after `reap` (today L36 checks only `orch-spec.json`, `orch-report.json`, `change.patch`) |
| B5 | route L118, L141 | in `test_work.sh`: the stub `lung-agent route` records its argument file and a call count; assert the file holds the item's `intent`, `route_class` and `route_reasoning` and that it ran once |
| B6 | claim L102 | the writer (`scripts/task`: `<dir>/task-<id>.journal`, test_task L84) and the reader (`WorkRun.journalPath scratch tid`, `LUNG_TASK_JOURNALS=<scratch>/journals` from `WorkLaunch.seams`) must be one string: a theorem `WorkRun.journalPath s t = LungSpec.PoolSession.journalName (s ++ "/journals") t` (with its non-vacuity example), or a `test_work.sh` case where the stub `scripts/task` writes under `$LUNG_TASK_JOURNALS` and the stub orchestrator checks that the spec's journal path is that file |

B1, B2, B4, B5 and B6 are small. After B1 to B6 and the decision of B3, every (B) row is covered.

## 5. What can be deleted

**Tests (delete with the claim):** `scripts/test_pool_claim.sh`, `scripts/test_pool_route.sh`, and their lines in `scripts/tests-map.txt` (generated: `scripts/regen-maps.sh`).

**Shell the tests exercise, deletable once B1 to B6 are covered AND the prerequisites hold:**

| file | prerequisite before deleting it |
|---|---|
| `pool/claim` | `Lung.WorkLaunchCheck.wrapperInClaim` reads the file `pool/claim` (the only suite that does: the other `Work*Check` suites carry copies of the shell text): drop that function and its call in `selfTest`. `pool/loop`'s `else` branch calls `$HERE/claim --run`: every host must have `serve` = 1 first (docs/pool-hosts.md), then the branch goes. `impl/Lung/AffectsCheck.lean` names `"pool/claim"` only as a path string in its corpus: harmless. Update `docs/temporary.md` (two rows name it), `docs/heuristic-audit-claim.md`, `pool/README.md`, the comments of `scripts/task`, `scripts/build-all.sh`, `scripts/test_task.sh` L85 |
| `pool/lung-q-git` | used by the two tests, and by `pool/conformance.sh` (the `git` leg, L4, L101): drop the `git` leg of `conformance.sh` in the same change |
| `pool/git/queue-git` | used by `pool/lung-q-git` and by `test_pool_claim.sh` L39 only |
| `pool/git/fold` (and the directory `pool/git/`) | used by `pool/lung-q-git` AND LOADED BY `pool/pool-fold` (it imports it by path): see the next row |
| `pool/pool-fold` | **NOT yet deletable**: `pool/enqueue status` (L87) calls `pool-fold table`; and `Lung.PoolChooseCheck` (Registry, run by `lung-check` in Tier 1) runs `pool/pool-fold choose` as the differential against `VbmDispatcher.Pool.choose`. Before deleting: (i) remove the `status` verb of `pool/enqueue` (`pool/task --status` is its replacement: it builds its own table with `jq` and is the documented command, and `test_route.sh` does not test `status`), (ii) retire `PoolChooseCheck` (its Python twin is gone; `PoolRowsCheck` keeps the Lean side) or keep it against a frozen copy of the corpus |

So the exact deletion list, in the order of the changes: (1) after B1 to B6: `scripts/test_pool_claim.sh`, `scripts/test_pool_route.sh`, `pool/claim`, `pool/lung-q-git`, `pool/git/queue-git` (with the `git` leg of `pool/conformance.sh` and the `else` branch of `pool/loop`); (2) after `enqueue status` and `PoolChooseCheck` are retired: `pool/pool-fold`, `pool/git/fold` and the then-empty `pool/git/`. Seven files in all.

**Not to delete (they stay):** `pool/lung-q`, `pool/enqueue`, `pool/task`, `pool/inbox`, `pool/repo-cache`, `pool/conformance.sh` (edited), `pool/loop` (edited), `pool/dump`, `pool/sql/*`, `pool/PGIMAGE`, `pool/PGIMAGE.plain`, `pool/README.md` (edited), `scripts/test_task.sh`, `scripts/test_provider_stall.sh`, `scripts/test_session.sh`, `scripts/test_serve.sh`, `scripts/test_work.sh`, `scripts/test_route.sh`, `scripts/test_cache_mark.sh`.

## 6. What still calls the shell `pool/lung-q` (the store's command-line port; `lung-queue` is the Lean one)

`lung-serve` and `lung-dispatch` do NOT call it: the Lean side talks to `psql` itself (`Lung.PoolQueue`, `LungSpec.QueueCli`). The shell port is what everything else in `pool/` uses:

| caller | how | verbs |
|---|---|---|
| `pool/enqueue` | `Q=${LUNG_Q:-$HERE/lung-q}` (L19) | `send`, `cancel`, `release` (reclaim), `snapshot`, `outcomes` |
| `pool/task` | `Q=${LUNG_Q:-$HERE/lung-q}` (L15), and through `enqueue` | `snapshot`, `outcomes` (`--status`), `send` (via enqueue) |
| `pool/inbox` | `Q=${LUNG_Q:-$HERE/lung-q}` (L13) | `open`, `send`, `claim`, `finish`, `snapshot`, `close` (the agent inboxes: no Lean twin is used) |
| `pool/conformance.sh` | `LUNG_Q=${LUNG_Q:-$HERE/lung-q}` (L95), the pgmq leg; the Tier 2 law suite. `LUNG_Q=lung-queue pool/conformance.sh` runs the same laws against the Lean port (lakefile comment) | all verbs |
| operators | `.agents/skills/lung/SKILL.md` L102 (`pool/lung-q outcomes pool | jq ...`), `pool/README.md`, `docs/pool-hosts.md` | `outcomes`, `snapshot` |
| `pool/dump` | names its connection variables only; it runs `pg_dump`, not `lung-q` | none |
| `pool/loop` | does not call it; it starts `lung-serve` (or `claim`) | none |
| `scripts/test_route.sh` | a STUB named `lung-q` handed to `pool/enqueue`/`pool/task` through `LUNG_Q` | (stub) |
| `pool/claim`, `scripts/test_pool_route.sh` | deleted with the claim | |

`pool/repo-cache` is called by `lung-work` (`WorkMain`: `<tool>/pool/repo-cache`) and by `pool/enqueue` (L53); `pool/sql/*` by `pool/conformance.sh` and by the store's own setup. None of them calls `lung-q`. **Therefore `pool/lung-q` must stay** while `enqueue`, `task`, `inbox` and `conformance.sh` stay; it can go only when those four use `lung-queue` (set `LUNG_Q` default to the Lean binary), a separate change.

## 7. What I doubt or did not check

- I did not build or run anything: every "covered by" is from reading the covering case or suite, not from running it. The theorem names were checked to exist (`grep`) in `spec/LungSpec/`.
- `test_serve.sh` and `test_work.sh` give 32 and 35 `ran_case` sites by `grep -c` (their headers say 32 and 37 cases: the printed counts include loops, e.g. `for f in ...` at test_work L36).
- A row marked A through a `...Check` suite means the suite compares the spec with the shell's behaviour as it was; I did not re-read the whole suite, only the part named.
- Host profile keys `route`, `sessions`, `repair_rounds`, `review_enforce`, `mock` become inert once `pool/claim` is gone; `docs/pool-hosts.md` and `pool/README.md` still describe them. `review_enforce` has no test here at all (no row of the five scripts mentions a review), so that retired feature is deleted with no test to remove.
- `pool/loop` still has the `claim` fallback; deleting `pool/claim` is only safe when every pool host has `"serve": 1` and `lung-serve` on its `PATH` (roger, x, chef, et, mcfeely: I did not look at their profiles).
