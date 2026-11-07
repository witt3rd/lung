# Every limit in lung, where it lives, and why

**Principle (decided): lung does not limit what a model may produce or read.** No `max_tokens` is sent unless one is asked for;
the context window is the *model's*, discovered from the provider (OpenRouter `context_length`, Copilot
`max_context_window_tokens`); nothing is refused for being big, it is excerpted (head and tail) while the whole is kept
and can be read back. What remains are *safety* limits (a hung connection, a runaway process, runaway spend), generous,
named and printed.

All of them now live in **one record, `Lung.Limits`** (`impl/Lung/Limits.lean`):
`lung-agent limits` prints the effective values and where each came from (environment, the provider, a fallback); the
journal's **record 1** stores them, so a replay or a recovery uses the limits the run had; derived values are computed from
the value they depend on (`excerpt_fits` is a theorem), never typed twice.

```
$ LUNG_PROVIDER=github-copilot lung-agent limits
model: claude-sonnet-5.5 (github-copilot)
max output tokens : none sent: the model decides
context window    : 1000000 tokens (the provider's model list)
admission cap     : 250000 tokens per input (a quarter of the window; larger inputs are excerpted, the whole is kept)
excerpt size      : 749700 bytes (derived from the admission cap; cut by UTF-8 bytes, whole characters)
budget            : 5000000 cost units, reserve 500000 for the final call
http deadline     : 90 s of silence per model call
python strike     : 600 s
model calls/hour  : 300 on this machine (the breaker)
follow-up queue   : 16 at once, a fixed ring (a full queue refuses with queueFull, journaled; steers have their own bound; at most 4000000 tokens held)
```

## What changed from the audit below (2026-11-01)
| Was | Now |
|---|---|
| `max_tokens` 4096 | **none sent** (`LUNG_MAX_TOKENS` only if you ask) |
| prompt window 20000 | **the model's window** (`LUNG_WINDOW`, alias `LUNG_LIMIT`, overrides) |
| admission cap 4000 tokens (inputs over it refused as `oversized`) | **a quarter of the window**, and anything over it is **excerpted, never refused**; every text steered into an agent (tool results, verifier output, messages, the commission) goes through it |
| python output hand-capped at 10000 chars | `excerptBytes`, **derived** from the admission cap; the whole output is saved to a file the agent can `read()` |
| token budget 20000 | 5,000,000 (`LUNG_BUDGET`); still the thing that bounds a loop |
| HTTP deadline 120 s | 1800 s (it is a hung-connection guard, not a cap on answer length), then 90 s of silence: every byte received restarts it, in an event stream only a `data:` event (SSE comment keepalives such as `: OPENROUTER PROCESSING` do not), a route that never answers is a `providerStall` after one retry (the run ends in about 3 minutes) |
| python strike 120 s | 600 s |
| driver loop `for _ in [0:1000]` | **removed**: the budget, the call breaker and the timeouts are the bounds |
| handoff note capped at `min 11997 ..` chars | `3 * (window / 8)` (derived) |

Still limits, on purpose: the call breaker (300/hour, machine-wide), the fleet depth guard, tasks per steward (8),
retries (3, backoff up to 10 s), the HTTP response size (8 MiB, memory safety), the **follow-up queue** (`LUNG_FOLLOW_CAP`, default 16, a fixed ring; decision 0009: its own bound, a full ring refuses the next follow-up with the typed `queueFull`, journaled, and never blocks a steer; memory is at most the cap times the admission cap; the other queues get their own bounds in later slices), the doom-loop and
repeated-call guards, and the compaction thresholds (3/4, 1/8, 1/4 of the *actual* window).

Found while checking Copilot's model list (`LUNG_LIMITS_DEBUG=1 lung-agent limits`): the *prompt* limit is smaller than the
context window (sonnet-5.5: 936k of 1M; haiku-4.5: 136k of 200k; gpt-5.3-codex: 272k of 400k), so the window we use is
the smaller of `max_context_window_tokens` and `max_prompt_tokens`. The list also says `max_non_streaming_output_tokens:
16000` for the Claude models: **lung does not stream**, so a provider-side cap on a non-streaming reply may apply even
though we send no `max_tokens`. **Streaming is now built** (below).

Done: a provider **context overflow** no longer fails the turn. The agent lowers its own limit to 3/4 of the context it just sent and re-issues (which elides or asks for a handoff); each correction costs an attempt, so it ends after at most 3 (`overflowRecover`, `overflowRecover_uses_attempt`, `stepH_wf`). Tested offline against a mock model (`scripts/test_overflow.sh`, in Tier 1): the 9th request was refused, the agent elided (epoch 1) and finished.

# The audit this replaced (what was scattered where)
There is **no single place**: limits are scattered across the spec, the driver, the guest, the C substrate and the scripts.
This is the inventory (audited from the source, not from memory). Columns: *kind* = **proved** (a theorem relates it to
something), **safety** (stops a runaway or protects the machine), **fit** (keeps a request inside what a provider or
the context window can take), **policy** (a default someone chose); *knob* = how to change it.

## Model and context
| Limit | Value | Where | Kind | Knob |
|---|---|---|---|---|
| `max_tokens` per reply | 4096 | no longer sent: `maxTokens` is the environment's or none (`spec/LungSpec/RunLimits.lean`, `fromEnv_maxTokens`) | fit (reasoning models burn output on thinking; 1024 gave empty replies) | `LUNG_MAX_TOKENS` |
| Prompt limit (context window) | 20000 tokens | no longer typed in: `window` is the provider's, `LUNG_WINDOW` or its alias `LUNG_LIMIT` (`windowEnv`, `spec/LungSpec/RunLimits.lean`) | fit | `LUNG_LIMIT` |
| Handoff high-water mark | 3/4 of the limit | `Agent.issue` (`spec/LungSpec/Agent.lean`: the high-water test `f.limit * 3 / 4 < ctxSize f.ctx`) | proved (`issue_handoff_shrinks`) | none (spec) |
| Compaction note / verbatim tail | 1/8 and 1/4 of the limit | `Agent.rebase` (`spec/LungSpec/Agent.lean`, the tail is `tailOf (s.limit / 4) rest`) over `tailOf` (`spec/LungSpec/Context.lean`); the note's words are `noteWords` (`spec/LungSpec/Reply.lean`) | proved (`rebase_size_le` (`spec/LungSpec/Agent.lean`), `handoff_shrinks` (`spec/LungSpec/Handoff.lean`)) | none |
| Admission cap per input block | 4000 tokens | `admitCapOf` (`spec/LungSpec/Policy.lean`), carried as `admitCap` (`spec/LungSpec/RunLimits.lean`) and handed to the machine by `agentInit` (`spec/LungSpec/AgentCore.lean`) | proved (`deliver_accounted`) | none |
| Protected elision | first and last block | `elideMid`/`elideFirst` (`spec/LungSpec/Context.lean`) | proved | none |
| Handles listed in a compaction request | 60 | `LungSpec.ModelPlan.handleIndex` (`hs.take 60`, `spec/LungSpec/Reply.lean`) | policy | none |

## Budget, calls and loops
**What the spend cap bounds (stated plainly).** The budget and `spendCap` (`= budget + 1`, `Env.lean`) bound **ISSUED CALLS**, not real spend: no new model call is
issued once the accounted budget and the one grace call are gone. The spec's `Agent.spent` is the amount *remaining*, not the amount spent (`left_step`: it never
rises), and a call already in flight is not bounded (its reported cost saturates at 0, and no `max_tokens` is sent). The second guard is the call breaker
below (calls per hour, per `LUNG_HOME`). A bound on cost would need a per-call ceiling, which is the owner's call (it conflicts with "no invented `max_tokens`").
Renaming `Agent.spent` to `left` in `spec/` is the honest fix of the name (about 50 sites in 6 spec files; a spec change, so the owner's).

| Limit | Value | Where | Kind | Knob |
|---|---|---|---|---|
| Token budget per agent | 20000 cost units (cost-weighted: uncached 1, cached 1/10, output 4) | `Limits.budget` (a field of the record `LungSpec.RunLimits.Limits`, `spec/LungSpec/RunLimits.lean`), from `LUNG_BUDGET` in `fromEnv` (`spec/LungSpec/RunLimits.lean`); the weights are `weightedCost` (`spec/LungSpec/Policy.lean`) | policy (**too small for coding**) | `LUNG_BUDGET` |
| Final-call reserve | budget / 10 | `reserveOf` (`spec/LungSpec/Policy.lean`), carried as `Limits.reserve` (`spec/LungSpec/RunLimits.lean`, the definition `Limits.reserve`) | policy | none |
| Retry attempts per call | 3 | `maxAttempts` (`spec/LungSpec/Agent.lean`), stamped on `Agent.attempts` by `Agent.issue` (`spec/LungSpec/Agent.lean`) | proved (`retry_step`, `spec/LungSpec/Agent.lean`) | none |
| Retry backoff | 500 ms doubling, at most 10 s; the server's `Retry-After` honoured up to 120 s | `jexp` and `retryDelay` (`spec/LungSpec/Agent.lean`); no `impl/` module computes a retry wait | proved (`retryDelay_le`, `retryDelay_honours_server`, `spec/LungSpec/Agent.lean`) | none |
| **Model calls per hour, machine-wide** | 300 | `defaultCap`/`capOf` and the decision `permit` (`spec/LungSpec/Breaker.lean`), carried out by `Lung.Breaker` (`impl/Lung/Breaker.lean`) | safety (proved: `allow_bounded` (`spec/LungSpec/Policy.lean`), `permit_ok_iff` and `permit_bounded` (`spec/LungSpec/Breaker.lean`)) | `LUNG_CALLS_PER_HOUR` |
| Same python call repeated | refused on the 3rd | no longer Python's own: every tool call is guarded (`doomLimit` = 2, `timesSeen`, `spec/LungSpec/CallGuard.lean`; `refusal`, `spec/LungSpec/Turn.lean`) | safety | none |
| Same tool call repeated (doom loop) | refused on the 4th | `dispatchGuarded` (limit 3, `spec/LungSpec/Tools.lean`); no `impl/` module calls it | proved (`guarded_no_run`, `guarded_ok_sound`, `spec/LungSpec/Tools.lean`) | none |
| **Scheduling rounds of the driver loop** | **1000** per supervision round | removed: the loop no longer exists, no iteration-cap constant remains in `impl/` or `substrate/`; the driver is `Lung.Interp.drive` (`impl/Lung/Interp.lean`), run from the entry point (`runPrompt`, `impl/Lung/CoreMain.lean`) and the step it repeats is `hostStep` (`spec/LungSpec/Host.lean`), with no round cap (the budget is the bound) | **artificial** (an iteration cap in a design that has none: the budget is the bound) | none |
| Supervision rounds / restarts | 8 rounds, 2 restarts | no longer exists in the binary: `supervise` (`spec/LungSpec/Supervisor.lean`) is a **specified, proved standing design, not wired into the binary** (its file header: "standing design, not wired into System or lung-agent"; no `impl/` module imports `LungSpec.Supervisor`) | proved (`restart_bounded`, `spec/LungSpec/Supervisor.lean`) | none |
| Verifier / pattern / change rounds | 5 (6 in `scripts/task`, 4 in `scripts/validate`) | `LungSpec.RoleGuard.gateRounds` (`spec/LungSpec/RoleGuard.lean`), read by `gateFromEnv` (`impl/Lung/Roles.lean`) into the profile's `gateRounds` (the `Profile` record of `spec/LungSpec/RoleGuard.lean`, field `gateRounds`) | policy | `LUNG_VERIFY_ROUNDS` |
| Steward "may not finish" nudges | 6 | no longer exists: the finish gate is bounded by the profile's `gateRounds` (`LungSpec.RoleGuard.gateRounds`, `spec/LungSpec/RoleGuard.lean`; the bound is `gate_stops`, `spec/LungSpec/Verifier.lean`), there is no nudge counter (the only `nudges` in the tree is `LungSpec.Watchdog`'s, also a standing design) | policy | none |

## Time and size at the edges
| Limit | Value | Where | Kind | Knob |
|---|---|---|---|---|
| HTTP deadline per call | 90 s of silence (every byte received restarts it, in an event stream only a `data:` event; a stalled route gets one retry, then the run ends `providerStall`) | `httpMs` (`spec/LungSpec/RunLimits.lean`: a field of the record `Limits`, taken from `LUNG_TIMEOUT_MS` in `fromEnv`), passed by `Lung.httpRequest` (`impl/Lung/Http.lean`) into `substrate/http.c`, where the passed `timeout_ms` becomes the connection's `idle_ms`, the silence deadline | safety | `LUNG_TIMEOUT_MS` |
| HTTP response size | 8 MiB | `MAX_RESPONSE` (`substrate/http.c`) | safety | none (C) |
| Python strike timeout | 120 s | `Config.timeoutMs` (`Lung.Py.Config`, `impl/Lung/Python.lean`), set from `pyMs` (`spec/LungSpec/RunLimits.lean`, from `LUNG_PY_TIMEOUT_MS` in `fromEnv`) by `setupFor` (`impl/Lung/Roles.lean`) | safety | `LUNG_PY_TIMEOUT_MS` |
| Python helper output | 2000 lines / 50 KB (tail kept, full text spilled to a file) | `MAX_LINES`/`MAX_BYTES` (`impl/Lung/guest.py`; `PAR_TOTAL_BYTES` is a multiple of `MAX_BYTES` there) | fit | none |
| `par([...])` (the guest's concurrent helper) | at most 8 calls at once (the rest are reported as not run), 100 s for the whole par (a slower call is one error record), 200 KB for all results together (a longer one is cut at its share, the full text spilled to a file) | `PAR_WIDTH`/`PAR_TIMEOUT`/`PAR_TOTAL_BYTES` (`impl/Lung/guest.py`) | fit / safety | none (constants) |
| Python output steered back | 10000 chars (head and tail) | no longer a number of its own: `Limits.excerptBytes` (`spec/LungSpec/RunLimits.lean`, the definition `Limits.excerptBytes`) over `excerptBytesOf` (`spec/LungSpec/Policy.lean`), applied by `excerpt` (`impl/Lung/Store.lean`, over `LungSpec.Excerpt.excerpt`) | fit (**derived by hand from the 4000-token admission cap; the two must move together**) | none |
| `read_file` / `recall` page | 2000 chars | `pages`/`readBack` (`spec/LungSpec/ToolPorts.lean`), served by `recallPort` (`impl/Lung/Ports.lean`) | fit | none |
| Async job wait | 600 s | no longer exists: the job table (`LungSpec.Jobs`, `spec/LungSpec/Async.lean`) is a standing design, named by no `impl/` module and by no scheduling call (the old handler's async-wait path is gone too): nothing waits on a job | safety | none |
| Mailbox | 8 messages per actor | the `cap` argument of `perform` (`LungSpec.perform`, `spec/LungSpec/Actor.lean`), carried by the runtime's `perform`/`runOne` (`impl/Lung/Runtime.lean`) whose only caller is the skeleton (`impl/Lung/Skeleton.lean`, which passes 8; the binary's own loop does not perform sends); the binary's own loop queues `Host` events (`hostStep`, `spec/LungSpec/Host.lean`) | proved (`perform_send_all_or_nothing`, `spec/LungSpec/Actor.lean`) | none |
| Verifier output shown to the agent | 6000 chars | no longer a number of its own: gate feedback is excerpted like every steered text (`runGate`, `impl/Lung/Interp.lean`; `excerpt`, `impl/Lung/Store.lean`) | fit | none |
| Copilot bearer renewal | 5 min before expiry | `parseMint` (`spec/LungSpec/CopilotLogin.lean`: it takes `exp * 1000 - 5 * 60 * 1000`), stored through `Login.renew` (`spec/LungSpec/CopilotLogin.lean`) and read by `storedBearer` (`spec/LungSpec/CopilotLogin.lean`) from `bearer` (`impl/Lung/Copilot.lean`) | policy | none |

## Fleet
| Limit | Value | Where | Kind | Knob |
|---|---|---|---|---|
| Tasks per steward | 8 | the default is `parseNat (e.get "LUNG_MAX_TASKS") 8` in `stewardOf` (`spec/LungSpec/RoleSetup.lean`, the plan of `Roles.setupFor`), carried by `Fleet.maxTasks` (`impl/Lung/Fleet.lean`) | safety (proved `LungSpec.Steward.verb_cap`: no verb takes a steward above `maxTasks` slots) | `LUNG_MAX_TASKS` |
| Fleet depth | chief at depth 0 only, steward at depth 0 or 1 | the `LUNG_DEPTH` check: `Roles.setupFor` (`impl/Lung/Roles.lean`) refuses through `LungSpec.RoleGuard.refusal` (`spec/LungSpec/RoleGuard.lean`), reached by `LungSpec.RoleSetup.plan` | safety (proved `admit_iff_depth_rule`, `no_fourth_level` about the guard the binary runs; Tier 1 pins it byte for byte and checks it end to end). `spawn_depth_bounded` (`spec/LungSpec/Mandate.lean`) is a model theorem about the fleet model's `Fleet.spawn`, not the binary's guard | `LUNG_DEPTH` (set by the parent) |
| Validator budget | 300000 | `scripts/validate` | policy | `LUNG_BUDGET` |
| Crew budget | 1500000 | `scripts/task` | policy | `LUNG_BUDGET` |

## What is wrong with this
1. **Scattered.** Defaults live in six files; the only list of knobs is a README line. Nothing prints the *effective* limits of
   a run, and the journal does not record them, so a replay cannot say what limits a run had.
2. **One real artificial cap**: the `[0:1000]` driver rounds. It contradicts the "no iteration cap" decision; it should be
   removed (the budget, the breaker and the timeouts are the bounds) or made explicit.
3. **Hand-coupled values**: the python output cap (10000 chars) is correct only because the admission cap is 4000 tokens; a
   crash once came from exactly that coupling. Derived limits should be computed from the one they depend on.
4. **Silent defaults that bite**: `LUNG_BUDGET=20000` and `LUNG_MAX_TOKENS=4096` are wrong for some jobs and nothing says so
   until a run stops.

## Proposed fix (not done)
One `Limits` record in the implementation: every number above as a named field with its default, its kind, and any
*derived-from* relation computed rather than typed; env overrides parsed in one place; `lung-agent limits` prints the
effective values and where each came from; the journal's first record stores them (so replay and recovery use the limits the
run had); a Tier 1 check that the derived values are consistent.
