# 0020 The per-call numbers: the instrument of the efficiency work

Status: slice (a), the core fields. Built on branch `fm/lung-percall`; protected parts wait for the owner's approval pair (0019).

## Rulings (main, msg 229)
* **Records ON by default, no feature flag: the ONE exception to the flag-off rule.** An instrument that is off measures nothing; the records are observation only (nothing reads them but `usage`, rebuild skips them).
* **The footprint baseline rise `m4_allocs_turn0` 2696 -> 3002 (+11%, budget 3600) is approved WITH A TARGET: back to <= 2900 by 2026-12-02**, recorded in `scripts/footprint-baseline.txt` beside the number. **The planned fix (slice a2 or sooner): fold the numbers into the existing per-call record**, the `llm_reply` event the machine already journals (and the gate time into the gate's own event), so a model call costs ONE journal append, not two. That is a change of the event codec (`LungSpec.Codec`, `sevent_roundtrip`), hence its own protected slice.

## Why
The journal kept `u` (weighted cost units) per model call and nothing else. The prompt/cached split lived on stderr, the reasoning tokens nowhere, and no clock at all, so "how much of a run is the model thinking and how much is the harness" could not be answered from a run. The captain's goal is that nearly all wall time is model inference; this is the measurement of it, and it is a product (comparable across runs and across agents), not a debug aid.

## What is recorded (about 200 bytes a call, with the chain, never expired)
Two kinds of `Entry.record` (an agent's own records; queue readers pick their own kinds and `rebuild` skips records, so nothing replays them). **One journal append a call** (each append is fsynced and signed: it is the instrument's own cost, measured by the footprint gate):

| record | when | fields |
|---|---|---|
| `usage` | each model call, when its response is complete (a failed call too: `ok=false`, no tokens) | `p` prompt, `c` cached, `o` completion, `r` reasoning (null when the provider does not report it), `u` cost units, `m` model latency ms (request sent to response complete), `h` harness ms, `w` retry-wait ms, `n` tool calls in the reply, `at` the wall clock at the response (ms since the Unix epoch: the journal's only date), `mo` the monotonic clock at the response (ms; differences are exact, so the request was sent at `mo - m`), `pv` the route: the backend that served the call (OpenRouter names it in every chunk as `"provider":"..."`; read from the first 2048 characters of the answer by `WireReply.providerOf`, proved to be one clean word; null where the provider names none), `t` the tools that ran **before** this call, since the previous response: `{ms wall, conc ran concurrently, per [(tool, ms)]}` (today `conc` is false: the interpreter runs a batch one after another) |
| `gatetime` | each verifier (finish gate) run | `ms` wall; it belongs to the call that finished |

A record is one **step** of the run: the interval between the previous response and this one = tools + harness + wait + model latency, so the rows add up to the wall time of the run (plus the gates). All times are whole ms of the harness's monotonic clock. **Harness time** = (request sent) minus (previous response complete) minus the tool and gate ms in between minus the retry wait: the prompt build, the journal append of the previous record, the parse. For the first call it is 0 (no earlier response to measure from; the start of the process is not timed here). The tools that ran after the last call of a run, if any, are not recorded.

`lung-agent usage JOURNAL` prints a table (one row per call), the totals, **the one number, the share of wall time in model inference**, and the split of the rest. Each row also shows `t_s` (seconds since the first response) and the route. The reading, the fold, the share and the table are the spec's (`LungSpec.CallNumbers`, `LungSpec.CallTotals`); the handler opens the journal read-only and prints.

## Comparable across agents (design for the comparator export, slice a2)
The same fields, taken from pi, codex or opencode by their own logs or a thin wrapper with the same task, model and budget:

| field | a comparator can fill | ours only |
|---|---|---|
| prompt, cached, completion, reasoning tokens | yes (provider usage in every agent's log) | |
| model latency `m` | yes (request/response timestamps in the log, or a wrapper at the HTTP edge) | |
| retry wait `w`, tool calls `n`, per-tool wall ms, `conc` | yes where the log carries tool start/end times | |
| wall of the run, share in model inference | yes (derived from the above) | |
| `u` (our weighing: uncached 1, cached 1/10, output 4) | derivable from the token counts | the weighing is ours |
| `h` harness ms | only with the agent's own clocks; a wrapper sees it as "everything that is not model or tool" | exact split |
| footprint (RSS, bytes per agent), startup, jail start, determinism (same input, same bytes), crash-free rate, proof share | | ours (the gates measure them) |

Planned next, each its own slice: (a2) a TSV/JSON export of the rows that a comparator writes and `usage` reads; per-call and per-tool CPU time and peak memory (from the process's own accounting), bytes in/out of each request and response, jail and process start cost as a phase record; parallel width as a measured number once the interpreter runs a batch concurrently (today `conc` is false and `n` is the offered width).

## Evidence
* Proofs (`spec/LungSpec/CallNumbers.lean`, `CallTotals.lean`): the codec round trip of each record (at the level of JSON values, and through the text given the toolchain's parse); an unknown kind is not a number; the numbers weigh to the units charged (`ofReply_weighs`); the attach keeps every call, in order, and invents none (`rows_calls`); the totals fold adds up (`totals_append`); the share is at most 100% (`share_le`); `WireReply.read_usage`: the reply carries the provider's usage whole.
* One boundary check: `scripts/test_percall.sh`, the real binary against the mock model at the HTTP edge with real clocks: a row for each call, the route the mock names (`"provider"` in the mock's script) on each, model latency at least the mock's 200 ms delay and under a minute, the tool calls counted, the two tools that ran between the calls named on the second row with their time, a share between 1% and 100%, the chain still verifying.

## Admission statements (test discipline)
* `scripts/test_percall.sh` catches a handler that does not write the records, writes them with a unit mistake (ns for ms, a missing clock) or breaks the chain, none of which a proof about the codec can see. The oracle is the mock model's own delay (200 ms, set by the test, not by the code under test) and the count of tool calls it scripted; the bounds on the other numbers are only "not absurd". It asserts no exact figure.
* The pin `usage` in `impl/Lung/CliPlanCheck.lean` catches a verb that is not parsed as the grammar says; the oracle is the grammar's own round trip (`parse_render`).
* `scripts/golden/cli.txt` (regenerated with `scripts/test_cli_golden.sh --write`, the one way it is changed): every journal of a run gains one record, so the record counts in `recover`, `verify-journal` and `watch` move by one, and two `usage` cases are added (a journal without numbers). The times inside a `usage` record are replaced by `<N>` in the transcript (they are clocks). Oracle: the grammar and the old transcript; nothing else in it changed.
* No existing test is deleted.

## Stated limits
The route is read from the head of the answer; a provider that names its backend only in a header (not in the body) gives none: the adapter does not read response headers yet. The clocks are a boundary: the numbers are as right as `IO.monoNanosNow`. A provider that omits `completion_tokens` gives 0 there (the units then fall back to its total). Reasoning tokens exist only where the provider reports them (null otherwise, shown as `?`). The first call's harness time is 0. A refused call (prompt too large) makes no record: it never left the harness, and its time is in the next call's harness time.
