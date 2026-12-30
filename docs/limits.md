# Limits in lung

## Value and authority

**Target contract, not a claim about deployed behavior.** [Story 2.2.2](../USER_STORIES.md#governing-principle-value-not-volume) governs continuation. The [handoff](outcome-progress-handoff.md#value-of-the-next-action) gives the decision and acceptance controls. The inventory below describes existing mechanisms, not permission to retain them. No protection is disabled by this document.

A built-in hard stop must name a concrete harm, the resource at risk, the evidence of danger, the smallest affected scope and why containment is necessary. Protect against runaway expenditure, recursion and resource exhaustion. Enforce explicit owner boundaries, security requirements and real external contracts independently. An operator setting is not evidence of actual capacity, and making an arbitrary number configurable does not justify it.

For every restriction trace the effective value and source through the actual caller, including overrides, retries and recovery. Record who imposed it, who shares it, what fires, what the recipient sees, how pending work survives and what permits resumption. A timer can schedule a check; it cannot establish lack of value. A lease can expire without proving an effect did not happen. Report local containment separately from provider refusal and financial exhaustion. Never present omitted information as absent.

## Existing mechanisms and required disposition

Source inventory baseline `c8275fea` (read-only; not a deployment census). Confirm each active path against the built revision and effective configuration. These are design obligations, not a second backlog.

| Mechanism at baseline | Required disposition |
|---|---|
| `Breaker.logPathOf`, shared 300 calls/hour | First isolate independent consumers. Bind real quotas to the entitlement, not a home directory. Preserve aggregate runaway protection across retries, children and hosts sharing liability. Prove isolation and containment before retiring the blanket denial. |
| `RunLimits`, `scripts/task`: 5M/1.5M synthetic units; validator budgets | Measure usage; do not turn synthetic units into authority. Enforce real grants and holds, including subscription and unpriced routes. Unavailable pricing cannot silently authorize paid work. |
| `LlmWatch`, `Agent.maxAttempts`: 90 s silence, three attempts | Distinguish transport failure, quiet computation and provider throttling. Honor provider pacing, reconcile ambiguous dispatch, and justify retry. No blind indefinite loop. |
| `WorkSteps`, `PyStrike`, task and verification deadlines (600/900 s) | Supervise the actual process tree and resource exposure. Separate caller timeout, child termination, pipe closure and recipient effect. Preserve recoverable work. |
| `RoleGuard`, orchestrator, steward and queue retry/round circuits | Replace fixed repair counts with evidence of convergence and value. Unavailable judgment is uncertainty. Activity-only `AgentProgress` is not a substitute. Keep deployment and release verification mandatory. |
| Pool slots, host floors, scope caps, cloud instance defaults | Check actual deployment entitlement and workload headroom, including the target filesystem. Separate safe reservations from arbitrary serialization. Queue or relocate without double-claiming. |
| `edge-gateway.ts` 12,000-character snapshot; gateway, channel, SQL and history cuts | Preserve structured data and completeness. Expose authorized continuation or a retrievable pointer, with provenance and explicit omissions. Test beyond the first page. |
| Context elision, parser buffers, transport payloads, retention and display | Distinguish physical or protocol bounds from presentation. Keep recoverable evidence within its authorized lifetime. Report unavailable, expired or rejected content; never silently substitute a partial document. |
| Heartbeats, leases, polling, backoff, credentials, authentication and build tooling | Keep coordination and security semantics separate from outcome judgment. Document the concrete failure prevented, renewal or recovery and scope. Do not relax an authentication control to improve throughput. |

**Transition:** reproduce the denial or loss and its legitimate safety control first. Specify the replacement, wire it through the actual boundary and retire the superseded path together. Verify the affected consumer and an unrelated control, including crash recovery. Do not simply enable dormant progress switches, remove accounting or raise defaults. Report remaining exceptions against the same contract.

## Runtime reference

**Rule: lung does not limit what a model may read, produce or do.** The model's own context window is the ceiling and nothing is
derived below it by a typed number. What is too big to show becomes a **pointer**: the whole text is stored (write-ahead in the
journal, and as a file in the guest's own state dir) and the context shows a short excerpt and a handle; old results become
handles too. The agent follows a pointer with `recall(handle)` (the python helper) or the `recall` tool (chief, steward).

`lung-agent limits` prints the effective values and where each came from; the journal's first record stores them.

**Checkpoint evidence.** With worker evidence retention enabled, finish and reap copy the agent's scratch `home/judgments.jsonl`, when present, to `kept/<id>/judgments.jsonl` alongside the execution journal. Inspect the `spend` records for typed answers or failed judgments and reported judge costs. Continued execution is not proof of approval; a missing trail is not proof of zero cost. This best-effort copy is not a signed execution receipt.

**Calibration before expanding a fuse (LAN 7917, 7919, 7925).** On 7925 four live checkpoints extended; all had typed answers, yet the run ended at the fuse without a patch. The alternative in `8e5f7462` compared assistant calls before and since the previous checkpoint. It was withdrawn before wiring. A retrospective probe used the first delivered task and ordered assistant requests from journal events, without tool results, human summaries or terminal outcomes. Reconstructing $0.15 checkpoints does not reproduce the original runtime or prove a worker was stuck.

At the existing 0.70 confidence boundary, chronological state (`task`, `prior`, `current`) appeared to separate both stalled runs from productive 7919. But with the Lean request's serialized state order (`current`, `prior`, `task`), neither stalled run reached 0.70 at any checkpoint. In a crossed order check, holding choice order fixed and placing current last instead of first moved drift from 0.65 to 0.78 on 7917, 0.60 to 0.82 on 7925, and **0.53 to 0.72 on productive 7885** before it constructed its candidate. These are individual observations, not calibrated error rates. Do not tune a stop threshold to these traces. A future change needs evidence of actual intermediate results, not only requests, and a check against premature stops using the deployed wire representation. A fuse stop by itself is not a label for drift.

**Worker budgets.** `WorkProfile.profileForTask` checks the requested allowance and fuse against the operator's routed class fuse (host fallback). An item can lower that fuse, not raise it. An explicit task budget uses the requested class or the project's default without a separate paid classifier call. The worker passes the same checked amounts to report and editing agents, and the hard fuse to the orchestrator and task broker. A restricted worker still reserves the full enrolled exposure required by migration 0072; a smaller execution fuse does not change that reservation.

**Money in the agent (decision 0032).** When dollar settings are supplied, the run's money is real dollars, exactly: the
sum, per call, of the cost the **provider reports** (`usage.cost`, read into picodollars by integer arithmetic on its own
digits and exponent, `LungSpec.Money.ofAmount`), else the call's usage times the **route's prices** (`LUNG_PRICE_IN`,
`LUNG_PRICE_CACHED`, `LUNG_PRICE_OUT`, dollars per million tokens), else an **error** — never zero and never a guess. The
three limits that exist, and the harm each prevents:

| Money | Value | Harm |
|---|---|---|
| Allowance (`LUNG_ALLOWANCE_USD`) | a dollar amount, DATA (per route, in the pool's registry, a later item) | not a limit on work: what a task is *expected* to need. A run that reaches it is **not** killed |
| The checkpoint's judgement | two typed questions to the decision model (`LungSpec.SpendQuestions`), a truth table in `spec/` (`LungSpec.Spend.resolve`) | a run that is stuck burning money on nothing. `stop noProgress` needs a **confidently low** answer, and a failed call **extends** (a failed judgement is an ERROR, and the fuse is the backstop) |
| Fuse (`LUNG_FUSE_USD`) | a dollar ceiling per run | a runaway. Nothing extends it, a judge least of all; a call may overshoot it by at most its own cost |
| Unpriceable call | — | a provider that reports no cost on a route with no prices **stops the run** (`blocked(unpriced)`): the fuse cannot be enforced over a number nobody knows |

A money setting that cannot be read is a **usage error** (exit 2, nothing asked): a dollar amount that is not a decimal, an
allowance of zero, an allowance above the fuse. That is not a limit either — it is a refusal to run under a number nobody
chose.

## What is derived from the window (no typed number)
| | |
|---|---|
| Working context (elision point) | the window (`LUNG_CTX_BUDGET` overrides) |
| Prompt limit | the window |
| Compaction | three quarters of the prompt limit; its note an eighth, the kept tail a quarter; latest `keepTurns = 4` turns kept unelided (`VbmContext.keepTurns`) |
| Admission cap per input | a quarter of the prompt limit. Tool results can spill to handles. An oversized initial `--message-file` delivery can fail before inference (`Agent.agentStep`, idle branch). Do not assume automatic excerpting of an initial message. |
| Excerpt of one result | the admission cap in bytes (`LUNG_EXCERPT_BYTES` overrides) |
| Output tokens | none sent (`LUNG_MAX_TOKENS` only if asked) |
| Reasoning effort | none sent: the model's own default (`LUNG_REASONING=low` etc.; the provider's model list says which words a model takes: deepseek-v4.1-flash lists max, high, low, none and defaults to high). With a host's router on (`pool/claim`'s `route` key, decisions 0030/0034) the level the decision model chose is sent as `LUNG_REASONING`, the word the host's `classes` registry spells for it — the spec maps nothing |
| Cache marker (`LUNG_CACHE`) | off (unset) unless the route needs it: `breakpoint` puts `cache_control: {"type":"ephemeral"}` on the last markable message of each request's HISTORY (never the closing tail nor the ephemeral notice), so the next call reads the prefix back from the provider's cache (`LungSpec.CacheMark`). Which route needs one is the host registry's `cache` value for the class (`pool/README.md`), never a model or provider name in code; any other value is a usage error (exit 2) — a SETTING, not a limit: it caps nothing |
| `cache_control` on one message | not a limit either: it makes the prompt's cached prefix bill at the cached price (docs/decisions/0002) |

## What remains, and the harm each prevents
| Limit | Value | Harm |
|---|---|---|
| HTTP silence deadline | 90 s per model call | a hung connection |
| psql call | 60 s (`timeout 60 psql`, `LungSpec.QueueCli.clientOf`) | a hung connection to the pool's store: psql's connect timeout covers only the connect, and a call takes about 10 ms; a killed call reads as the store being away (a tick ends `storeDown`, a renewal is retried at the next beat), never as a lost lease |
| Tick watchdog | 120 s (`LUNG_TICK_DEADLINE_S` for the test) | a tick that never ends: 165 ticks hung on roger from 15:25 to 16:20 UTC on 2026-11-17 (50 processes, 12 of them spinning), each started every 20 s by the loop; the watchdog writes what the process was doing to `<home>/hang.<pid>.txt` and kills the process (`kill -KILL`: a clean exit waits for the reader of the hung child's pipe) |
| Judge call silence deadline | 100 s of silence per judge call (`LUNG_JUDGE_TIMEOUT_MS`; a call takes about 0.3 s) | a hung connection to the decisions endpoint: the judge call ends as `failed` instead of holding the caller forever |
| Memory call silence deadline | `memory_timeout_ms` in the host profile (a positive whole number of milliseconds, at most 4294967295; **absent is 30000 ms** (`LungSpec.MemoryRun.defaultTimeoutMs`: owner, 2026-11-21, because the first live run showed a recall takes about 5 s, the provider running a query-writer model; this one key replaces the rule "absent is a refusal" the profile's other keys keep); a wrong value is still a refusal that names the key; `LungSpec.MemoryRun.settingsOf_timeout`, `defaultTimeoutMs_fits`) | a hung connection to the memory provider holding the run's start (the recall) or its end (the retain): the call ends as `unavailable timeout` (one fixed line in the context for a recall, `memory.unretained` in the journal for a retain) and the run goes on without memory. Wired behind `LUNG_MEMORY=1` (off by default; the profile is `LUNG_MEMORY_PROFILE`, `LungSpec.MemoryWiring`): the recall (slice 7) and the retain of the run's typed outcome (slice 8, `LungSpec.MemoryRetain`; only with `memory_write_bank` in the profile). A deadline of ours that is too short is a harm of its own, which is why the default is generous. **Sequential lookup:** `MemoryRun.ask` runs `qs.mapM` over the attached banks sequentially, so the worst-case silence wait across $k$ attached banks is $k \times \text{memory\_timeout\_ms}$ (not $1 \times \text{memory\_timeout\_ms}$) |
| Fleet publish silence deadline | `fleet_publish_timeout_ms` in the host profile (a positive whole number of milliseconds, at most 4294967295; absent is a refusal that names the key: no default of ours) | a hung connection to the console's edge ingest holding the timer's unit (the call ends as `unreachable`, nothing is stored and the next run sends again) |
| Telemetry sink shipping (`telemetry.sink` in the host profile; off when absent/`false`; no default of ours for any of the four numbers: missing or non-positive is a refusal naming the key, `LungSpec.TelemetryShip.SinkCfg.ofProfile`) | `timeout_ms` (positive ms ≤ 4294967295), `batch_rows` (positive), `max_attempts` (positive), `poll_ms` (positive) | `timeout_ms`: a hung connection to the analytical sink holding `lung-telemetry ship`; `batch_rows`: unbounded memory and HTTP payload per insert batch (nor tiny 1-row inserts flooding parts); `max_attempts`: spinning forever on a dead or refusing sink within one pass (retries use `LungSpec.Agent.retryDelay`: `500 ms .. 10 s`, `Retry-After` up to `120 s`); `poll_ms`: busy-looping the CPU and disk between passes of the spool directory |
| HTTP response size | 64 MiB (`substrate/http.c`) | memory |
| Python strike timeout | 600 s (`LUNG_PY_TIMEOUT_MS`) | a runaway process |
| Retries | 3 attempts (ends the run after 3), backoff up to 10 s, `Retry-After` up to 120 s | a dead provider |
| Call breaker | 300 model calls per hour, machine-wide (`LUNG_CALLS_PER_HOUR`) | runaway spend |
| Cost budget | 5,000,000 cost units, a tenth reserved for the last call (`LUNG_BUDGET`). Per task across `--session` repairs; per user round for `chat` without dollar accounting. `session.chatBudget` records renewal before delivery using the journal's original amount. Recovery alone never renews. Dollar fuses and the host call breaker are unchanged | runaway spend |
| **Money fuse** (`LUNG_FUSE_USD`, with `LUNG_SPEND=1`) | a dollar ceiling per run, nothing extends it (`LungSpec.Spend.resolve_fuse`) | runaway spend in real dollars. The **allowance** (`LUNG_ALLOWANCE_USD`) is not a limit: at each checkpoint the decision model is asked whether the run is making progress, and anything but a confidently low answer **extends** it by one more allowance, up to the fuse. **A call may overshoot the fuse by at most its own cost** (decision 0032, `LungSpec.Spend.runSpend_le`): the account is checked after each reply, and a reply's cost is not known before it is made. With `LUNG_SPEND=1` the cost-unit budget is **not** enforced (one limit, not two): the two are never both on. |
| Follow-up ring | 16 at once (`LUNG_FOLLOW_CAP`, under review: slice 11) | an unbounded queue |
| Fleet depth (`LUNG_MAX_TASKS`, `LUNG_DEPTH`) | `LUNG_MAX_TASKS` default 8 (pool sets 1), steward depth 0 or 1 | a fork bomb of agents |
| Gate rounds | per profile | a verifier that never passes |
| Heartbeat | dead after 30 s, stalled after 600 s | a lost process |
| Resubmission of an infrastructure block | **once per original item** (`LungSpec.Requeue.plan_never_twice`: an item whose id ends `-retry`, or `~retry` (the first spelling, which git forbids in a branch name, still recognised), is never resubmitted; `lung-queue blocks --requeue`) | a poison item bouncing for ever, spending money and machine time |
| Feeding circuit | the newest **two** outcomes blocked with the same typed kind stop the feeding of that kind of work until the cause is understood (`LungSpec.Pace.circuit`, decision 0053; the steward reads it) | feeding the same failure again and again: money and machine time spent on items that will block for the same cause. A landing at the head resets it |
| Pool | `wall_s`, `verify_rounds` in the host profile | one item taking a host |
| Git fetch / clone | 60 s `git fetch` (`WorkCalls`); 900 s clone, 120 s fetch (`pool/repo-cache`) | a hung git remote |
| Evidence retention | `evidence_keep` in the host profile (60 runs) | unbounded disk use |
| Claim reserve | `claim_reserve_gb` in the host profile (GiB; optional, absent = no reserve): a claim is admitted only if the slice's memory limit minus the larger of its current use and (live items x reserve) still holds one more reserve (`LungSpec.DispatchHostRead.reserveOk`) | the machine: an OOM kill (systemd-oomd, 2026-11-18, twice in one morning) of a whole pool slice, which loses every worker's lease. A validation peaks near 5 GB minutes after it starts, so claims admitted in the same minute each saw an empty slice and peaked together. It limits how many items a host takes at once, never what a model reads or does |
| What a python helper shows | 2000 lines / 50 KB, the rest spilled to a file with its path | one print flooding the context |

**What a "silence deadline" is.** Both HTTP bounds are the substrate's one deadline (`substrate/http.c`): the clock restarts on
every byte received (in an event stream, only on a `data:` event), so it ends a connection that **stops answering**; it is not a
bound on the whole call. A route that trickles a byte at a time is therefore bounded only by the response size (64 MiB) and by its
own pace, not by `LUNG_JUDGE_TIMEOUT_MS`. Enforcing a whole-call deadline would need a deadline the substrate does not restart
(and the in-flight cancel handle, `Lung.Cancel`), which is a substrate change, not a number here. A `LUNG_JUDGE_TIMEOUT_MS` value
above `4294967295` (the substrate's 32-bit words of milliseconds) is a **usage error** — exit 2, nothing asked — never wrapped into
some other bound and never replaced by a default (`LungSpec.JudgeRun.deadlineOf_none`).

## Worker time settings (lung-work)
`lung-work` (the pool's worker, decision 0043 slice 4) reads four SECONDS settings from the host profile through one function,
`Lung.WorkMain.secondsOr` (`impl/Lung/WorkMain.lean`): the profile's own number, else the default the shell's claim has always
used. Each exists to stop a process that has stopped answering from holding a worktree, the host's memory and the item for ever;
each is a timeout (`timeout`/deadlines around one command), never a limit on what a model reads or produces.

| Key | Default | The harm it prevents | Where it is read |
|---|---|---|---|
| `prep_s` | 900 s | the project's setup: the repository's own `.land/land.d/prepare` hook and the project's prep command (the profile's `prep.<project>`, an arbitrary shell line, run outside the jail in the fresh worktree) frozen or looping: without it the worker would sit on that process for ever, holding the worktree and whatever the prep built in memory, and never report — the item stays claimed and the host stops doing anything else. It also bounds prep's memory: a prep that never returns never frees what it took | `Lung.WorkMain.run` (`secondsOr c.prof "prep_s" 900`), the calls are `LungSpec.WorkCalls.hookCall` (`timeout --foreground <s> ./.land/land.d/prepare`) and `prepCall` (`timeout --foreground <s> bash -c <cmd>`) |
| `build_s` | 900 s | the prebuild (`mise exec --` the finish gate's build targets, run in the worktree before the agent starts) hanging: the same held worktree and memory, and a compile that never finishes is not a build failure the worker can record, so nothing would end it | `Lung.WorkMain.run` (`secondsOr c.prof "build_s" 900`), the call is `LungSpec.WorkCalls.buildCall`: `timeout --foreground <s> mise exec --` |
| `wall_s` | 900 s | the agent's own run inside `scripts/task` never returning (a streamed reply that never ends, a tool that blocks): it goes into the claim's wrapper as `$2`, so `timeout --kill-after=20` ends **that attempt** and a report still comes back for the orchestrator to judge and retry. It is not the item's wall (`orchestrate_wall_s`, below) and does not replace it: it makes one attempt bounded and reportable instead of spending the whole item silently | `Lung.WorkMain.run`, `let wall := toString (secondsOr c.prof "wall_s" 900)`, handed to `WorkLaunch.agentCommand toolDir wall` (the wrapper's `timeout --kill-after=20 "$2"`) |
| `orchestrate_wall_s` | 21600 s | the whole item — `lung-orchestrate` from plan through the agent's rounds to the landing — never finishing: it is the `timeout --kill-after=60` around the orchestrator AND the spec's `deadlineMs`, so the orchestrator stops itself with a typed report before the supervisor's group kill, and a worktree holding a 6-hour compile cannot outlive the item | `Lung.WorkMain.run`: `secondsOr c.prof "orchestrate_wall_s" 21600` feeds `deadlineMs` (`WorkPlan.Facts`) and the spawn's `timeout --kill-after=60 <owall> lung-orchestrate` |

All four prevent a harm, so all four are documented; none is deleted. The number is read as a JSON natural in the host profile: a
value written any other way (a string `"900"`) is not read and the default stands, silently.

## Deleted
The guest helper's 2,000-line / 50 KB cut (see `impl/Lung/guest.py` `read`).
`max_tokens` 4096; a fixed 40,000-token working context (80,000 prompt limit); a typed 8,192-byte excerpt cut in the middle;
`recall` paging of 2000 characters; `grep` 100, `find` 1000, `ls` 500, `par` 8 calls / 100 s / 200 KB, `sh` default 120 s; the 60-handle
list in a compaction request; the driver's 1000 rounds; the behavioural sentences of the solo coder's prompt ("keep each call small"); `doomLimit` 2 (`CallGuard.doomLimit`, `Turn.doomLimit`, replaced by `CallGuard.repeated` and `Turn.isRepeated` over typed history with state-changing reset).
