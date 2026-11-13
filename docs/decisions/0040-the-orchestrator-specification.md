# 0040: `vbm-orchestrator`: the specification, as an outline

Status: outline 2026-11-12, to become the first specification of the repository. Implements 0039 (the contract) on 0037 (`vbm-work` v0.2.0) and 0038 (the decomposition).
It is deliberately close to Lean: when it holds, writing the specification is transcription, and the open questions at the end are the only things left to settle.

## What the machine is

A pure function `step : Config → State → Event → State × List Action`, total, with no input or output. `Config` is the task and the policy (below), constant for a run.
The interpreter (a binding) turns each action into a call of a port and each port's answer into the next event. The machine never sees a clock, a file or a model.

## The data

- **Policy**: `maxRounds` (worker turns, at least 1), `maxRevalidations` (how often a moved base may make it validate again), `reviewers` (the names of the reviewer definitions the lander supplies, possibly none). Each bound is named with the harm it prevents: `maxRounds` a runaway spend, `maxRevalidations` a run that never settles.
- **Feedback**, always whole, never a digest: `checks (report)`, `conflict (report)`, `findings (the fix findings of every reviewer)`.
- **ValidateResult** (what the lander's `validate` returns): `passed (commit)` (the rebased commit it tested), `failed (report)`, `conflict (report)`, `refused` (a protected path: never repairable).
- **PushResult** (the lander's `push` of exactly that commit): `landed (sha)`, `baseMoved`, `refused`.
- **Phase**: `preparing`, `working (round) (pending feedback)`, `validating (round) (revalidations)`, `reviewing (round) (commit)`, `pushing (round) (commit) (revalidations)`, `closing (outcome? , landed?)`, `closed`.
  `closing` carries `none` as its outcome when the run is ABANDONED (the lease was lost: another host owns the task, so this machine cleans up and reports nothing).
- **State** = the phase and the worker's last typed outcome.

## The events (typed data only) and the actions

Events: `started`, `prepared (ok | failed)`, `agentFinished (outcome, committed)`, `validated (ValidateResult)`, `reviewed (one answer per reviewer: findings, or "could not be decoded")`, `pushed (PushResult)`, `cleaned`, `leaseLost`.
Actions: `prepare`, `runAgent (round, first | continue feedback)`, `validate (commit)`, `review (commit)` (the reviewers run read-only, given the diff and the changed files up front), `push (commit)`, `cleanup`, `report (outcome, landed?)`.

## The transitions (the whole table; an event that does not fit the phase changes nothing and emits nothing)

| phase, event | next | actions |
|---|---|---|
| `preparing`, `prepared ok` | `working 1 none` | `runAgent 1 first` |
| `preparing`, `prepared failed` | `closing (blocked runFailed)` | `cleanup` |
| `working r`, `agentFinished o true` with `o` = `done` or `doneWithAssumptions` | `validating r 0` | `validate commit` |
| `working r`, `agentFinished o false` with `o` done | `closing (blocked noProgress "done, but nothing changed")` | `cleanup` |
| `working r`, `agentFinished o _` with `o` = `blocked` or `needsClarification` | `closing o` (the worker's own typed outcome, passed through, nothing lands) | `cleanup` |
| `validating r v`, `validated (passed c)` | `reviewing r c` (or `pushing r c v` when there are no reviewers) | `review c` (or `push c`) |
| `validating r v`, `validated (failed rep)` | if `r < maxRounds`: `working (r+1)` with `checks rep`; else `closing (blocked checksFailed rep)` | `runAgent (r+1) (continue …)`; else `cleanup` |
| `validating r v`, `validated (conflict rep)` | likewise with `conflict rep`; exhausted: `blocked conflictUnresolved` | as above |
| `validating r v`, `validated refused` | `closing (blocked protectedPath)`: never repaired | `cleanup` |
| `reviewing r c`, `reviewed rs` with ANY answer undecodable | `closing (blocked unableToReview)`: never repaired, never landed | `cleanup` |
| `reviewing r c`, `reviewed rs`, all decoded, at least one `fix` | if `r < maxRounds`: `working (r+1)` with `findings` (every `fix` finding of every reviewer, whole); else `closing (blocked reviewFindings …)` | `runAgent (r+1) (continue …)`; else `cleanup` |
| `reviewing r c`, `reviewed rs`, all decoded, no `fix` | `pushing r c 0` | `push c` |
| `pushing r c v`, `pushed (landed s)` | `closing (the worker's outcome, landed s)` | `cleanup` |
| `pushing r c v`, `pushed baseMoved` | if `v < maxRevalidations`: `validating r (v+1)`; else closes (kind: open question 1) | `validate c'` ; else `cleanup` |
| `pushing r c v`, `pushed refused` | `closing (blocked runFailed)` | `cleanup` |
| any phase before `closing`, `leaseLost` | `closing none` (abandoned) | `cleanup` |
| `closing o l`, `cleaned` | `closed` | `report (o, l)` when `o` is some; nothing when abandoned |
| `closed`, any event | `closed` | nothing |

A repair round is `continue` of the SAME session carrying the feedback whole (0030); a re-validation after a moved base costs no worker round.

## The properties, in the form they will be proved

Each carries a witness that its hypothesis can hold (the family rule).
1. **It ends within a bound computed from the policy**: along any sequence of events the ports can produce, the phase is `closed` after at most `B(maxRounds, maxRevalidations, reviewers)` events that change the state. (A measure: rounds left, revalidations left, phase rank, decreasing on every state-changing event.)
2. **Exactly one report, and none after `closed`**: for every run, the actions contain `report` once when the run was not abandoned and never when it was; `step` of `closed` is the identity with no actions.
3. **It lands only when it must**: `push` is emitted only by `reviewing` on a `reviewed` answer that decoded every reviewer and found no `fix`, after `validated (passed c)`, and the worker's outcome was `done` or `doneWithAssumptions`. A worker's `blocked` or `needsClarification` never reaches `validate`.
4. **Criticism goes back to the same session**: every `runAgent r (continue f)` has `r ≥ 2` and `f` is the whole feedback of the failure that caused it; `runAgent r first` has `r = 1`.
5. **An unreachable reviewer never approves**: a `reviewed` answer with any undecodable reviewer emits no `runAgent` and no `push` and closes as `blocked unableToReview`.
6. **Cleanup exactly once on every path**: every run that reaches `closed` emitted `cleanup` exactly once, including the abandoned and the failed-to-prepare ones.
7. **Control never depends on prose (non-interference)**: replacing every text payload of an event by the empty string (a report, a reason, a finding's words) leaves the next phase and the kinds of the actions unchanged. The machine copies text, it never reads it.
8. **Rounds are never skipped and never exceed the bound**: the round in `working r` satisfies `1 ≤ r ≤ maxRounds`, and a repair round is exactly the previous one plus one.

## The ports (the orchestrator owns them: it calls them) and their laws

`Workspace` (`prepare`, `cleanup`; cleanup is idempotent and safe after a failed prepare), `Agent` (`start`, `continue (feedback)`; returns the typed outcome and whether it committed; the final outcome is typed even when the agent died: the harness derives `blocked noFinish`), `Lander` (`validate`, `push`; `push` takes only a commit `validate` returned and never runs a check; a moved base answers `baseMoved`, it never pushes), `Reviewers` (one answer per supplied definition, read-only, order-independent). The lander's definitions (the reviewers, the checks, the principles) are DATA it supplies (0035).

## The reference model and the conformance vectors

A reference interpreter with in-memory ports whose answers are scripted. The vectors are language-neutral scenarios: a sequence of events with the expected sequence of actions and the final phase, covering each row of the table, a full success, a repair through checks, through a conflict and through findings, the round bound reached on each, an unreviewable reviewer, a moved base and its bound, an abandoned run, and a failed preparation. Any binding runs them in its own tests.

## Open questions (the captain's)

1. **The kind when the base keeps moving past `maxRevalidations`.** The eighteen kinds name no such failure (it is neither a conflict nor red checks): a fifth new word (`baseMoving`?) or reuse `runFailed`.
2. **The kind of a refused push** (a ruleset of the remote refuses the commit): proposed `runFailed`, with the remote's words whole in the reason; or a new word.
3. **Reviewers with no definitions**: proposed: the machine skips `reviewing`, as in the table. Or a project must define at least one.
4. **Where `report`'s landed commit lives**: the outcome has only tool-call citations; the landed sha is carried beside it. Fine as proposed, or a field of the outcome?

## Order

Settle 1 to 4; create `vbm-orchestrator` (the policy, the data, `step`, the properties, the reference model, the vectors: specification first); release; then the two-step lander in vbm-land; then the orchestrator's interpreter and lung's bindings, which delete the worker, repair and landing parts of `pool/claim` and `scripts/task`.
