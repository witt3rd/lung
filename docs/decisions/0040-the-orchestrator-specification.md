# 0040: `vbm-orchestrator`: the specification, as an outline

Status: the specification is complete and released (`vbm-orchestrator` v0.6.0: the machine, 12 proved claims, the reference model, 28 conformance vectors, the wire). The interpreter's slices so far, all unwired: the ports, the loop and the suite that runs the loop over all 29 vectors with mutants that must fail (`Lung.Orchestrate`, `Lung.OrchestrateCheck`); and the lander port, `land-direct --validate` and `--push` read through their typed summary, checked against the lander's real summaries (`Lung.OrchestrateLander`, `Lung.OrchestrateLanderCheck`). It found a gap in the specification: the lander can answer that it could not validate at all (held, the base kept moving, a fetch failed), which the machine did not model; `vbm-orchestrator` v0.7.0 adds `unavailable`. The workspace port (`Lung.OrchestrateWorkspace`, checked against real git in a scratch repository, with mutants) makes the worktree and its teardown: the scratch directory IS the kept evidence directory, so nothing is copied at the end, `change.patch` is the one thing made at cleanup, a branch of work that did not land is kept, and the prebuild is a command the host profile names whose exit code alone decides. Evidence pruning (the newest sixty kept runs) stays in `pool/claim` until its own slice. Next: the agent, reviewer and judge ports, then the wiring behind a flag. Outline 2026-11-12, REVISED the same day: the first draft had a hard cap on rounds and on revalidations, which is the numeric threshold standing in for understanding that 0032 and the principles forbid. Progress is the Judge's; the fuse and a wall deadline are the only hard stops. To become the first specification of the repository. Implements 0039 (the contract) on 0037 (`vbm-work` v0.2.0) and 0038 (the decomposition).
It is deliberately close to Lean: when it holds, writing the specification is transcription, and the open questions at the end are the only things left to settle.

## What the machine is

A pure function `step : Config → State → Event → State × List Action`, total, with no input or output. `Config` is the task and the policy (below), constant for a run.
The interpreter (a binding) turns each action into a call of a port and each port's answer into the next event. The machine never sees a clock, a file or a model.

## The data

- **Policy**: `fuse` (an absolute dollar ceiling for the whole task, summed across every round: a money-safety limit named with the harm it prevents, a runaway spend; nothing extends it, 0032) and `reviewers` (the names of the reviewer definitions the lander supplies, possibly none). **There is no cap on rounds and none on revalidations**: whether a task that keeps failing is still converging is JUDGMENT, a decision model's (0026), and the fuse and the wall deadline are the only hard stops (the deadline is an event the interpreter supplies from its clock: the only stop of time, for a hung or livelocked run).
- **Feedback**, always whole, never a digest: `checks (report)`, `conflict (report)`, `findings (the fix findings of every reviewer)`.
- **ValidateResult** (what the lander's `validate` returns): `passed (commit)` (the rebased commit it tested), `failed (report)`, `conflict (report)`, `refused` (a protected path: never repairable).
- **PushResult** (the lander's `push` of exactly that commit): `landed (sha)`, `baseMoved`, `refused`.
- **Phase**: `preparing`, `working (round)`, `validating (round)`, `judging (round) (feedback)`, `reviewing (round) (commit)`, `pushing (round) (commit)`, `closing (outcome?, landed?)`, `closed`.
  `closing` carries `none` as its outcome when the run is ABANDONED (the lease was lost: another host owns the task, so this machine cleans up and reports nothing).
- **State** = the phase, the worker's last typed outcome and `spent`, the sum of what every round reported it cost (picodollars: exact, as 0032).
- **JudgeAnswer** (what the Judge port returns for the question "is this task converging?", asked with TYPED facts: the round, the kind and whole text of each failure so far, the spend): `progressing`, `stuck`, or `unavailable` (the judge could not be reached or its reply did not decode). The truth table fails closed: `unavailable` is treated as `stuck`, never as permission.

## The events (typed data only) and the actions

Events: `started`, `prepared (ok | failed)`, `agentFinished (outcome, committed, cost)`, `validated (ValidateResult)`, `reviewed (one answer per reviewer: findings, or "could not be decoded")`, `judged (JudgeAnswer)`, `pushed (PushResult)`, `cleaned`, `leaseLost`, `deadline`.
Actions: `prepare`, `runAgent (round, first | continue feedback)`, `askJudge (the typed facts)`, `validate (commit)`, `review (commit)` (the reviewers run read-only, given the diff and the changed files up front), `push (commit)`, `cleanup`, `report (outcome, landed?)`.

## The transitions (the whole table; an event that does not fit the phase changes nothing and emits nothing)

| phase, event | next | actions |
|---|---|---|
| `preparing`, `prepared ok` | `working 1 none` | `runAgent 1 first` |
| `preparing`, `prepared failed` | `closing (blocked runFailed)` | `cleanup` |
| `working r`, `agentFinished o true c` with `o` = `done` or `doneWithAssumptions`, spent' = spent + c below the fuse | `validating r` | `validate commit` |
| `working r`, `agentFinished o _ c`, spent' = spent + c at or above the fuse | `closing (blocked fuse)` | `cleanup` |
| `working r`, `agentFinished o false c` with `o` done | `closing (blocked noProgress "done, but nothing changed")` | `cleanup` |
| `working r`, `agentFinished o _ c` with `o` = `blocked` or `needsClarification` | `closing o` (the worker's own typed outcome, passed through, nothing lands) | `cleanup` |
| `validating r`, `validated (passed c)` | `reviewing r c` (or `pushing r c` when there are no reviewers) | `review c` (or `push c`) |
| `validating r`, `validated (failed rep)` | `judging r (checks rep)` | `askJudge …` |
| `validating r`, `validated (conflict rep)` | `judging r (conflict rep)` | `askJudge …` |
| `validating r`, `validated refused` | `closing (blocked protectedPath)`: never repaired | `cleanup` |
| `reviewing r c`, `reviewed rs` with ANY answer undecodable | `closing (blocked unableToReview)`: never repaired, never landed, no judge | `cleanup` |
| `reviewing r c`, `reviewed rs`, all decoded, at least one `fix` | `judging r (findings: every fix finding of every reviewer, whole)` | `askJudge …` |
| `reviewing r c`, `reviewed rs`, all decoded, no `fix` | `pushing r c` | `push c` |
| `judging r fb`, `judged progressing`, spent below the fuse | `working (r+1)` | `runAgent (r+1) (continue fb)` (the SAME session, the feedback whole) |
| `judging r fb`, `judged stuck` or `judged unavailable` | `closing (blocked K)` where K is the kind of the last failure (`checksFailed`, `conflictUnresolved` or `reviewFindings`) and the reason is the failure whole | `cleanup` |
| `pushing r c`, `pushed (landed s)` | `closing (the worker's outcome, landed s)` | `cleanup` |
| `pushing r c`, `pushed baseMoved` | `validating r` (a re-validation costs no worker round and has no counter: another landing moved the base, so the system advanced) | `validate c'` |
| `pushing r c`, `pushed refused` | `closing (blocked runFailed)` | `cleanup` |
| any phase before `closing`, `leaseLost` | `closing none` (abandoned) | `cleanup` |
| any phase before `closing`, `deadline` | `closing (blocked K)` with K the open question 1's kind: the wall deadline, a machine protection, not a judgment | `cleanup` |
| `closing o l`, `cleaned` | `closed` | `report (o, l)` when `o` is some; nothing when abandoned |
| `closed`, any event | `closed` | nothing |

A repair round is `continue` of the SAME session carrying the feedback whole (0030); a re-validation after a moved base costs no worker round. Reaching the fuse inside a repair is the agent's own `blocked fuse` (the run's money is enforced where it is spent); this machine enforces the SUM across rounds.

## The properties, in the form they will be proved

Each carries a witness that its hypothesis can hold (the family rule).
1. **It ends because money and time end, with no count of rounds in it**: every round reports a cost of at least one picodollar (a law of the `Agent` port: a call that cannot be priced stops the run, 0032), the sum is monotone, and `runAgent` is emitted only while the sum is below the fuse; so the rounds are bounded by the fuse, whatever the Judge answers. The wall `deadline` bounds the time. **The Judge can end a task early, never extend it past the fuse.**
2. **Exactly one report, and none after `closed`**: for every run, the actions contain `report` once when the run was not abandoned and never when it was; `step` of `closed` is the identity with no actions.
3. **It lands only when it must**: `push` is emitted only by `reviewing` on a `reviewed` answer that decoded every reviewer and found no `fix`, after `validated (passed c)`, and the worker's outcome was `done` or `doneWithAssumptions`. A worker's `blocked` or `needsClarification` never reaches `validate`.
4. **Criticism goes back to the same session**: every `runAgent r (continue f)` has `r ≥ 2` and `f` is the whole feedback of the failure that caused it; `runAgent r first` has `r = 1`.
5. **An unreachable reviewer never approves**: a `reviewed` answer with any undecodable reviewer emits no `runAgent` and no `push` and closes as `blocked unableToReview`.
6. **Cleanup exactly once on every path**: every run that reaches `closed` emitted `cleanup` exactly once, including the abandoned and the failed-to-prepare ones.
7. **Control never depends on prose (non-interference)**: replacing every text payload of an event by the empty string (a report, a reason, a finding's words) leaves the next phase and the kinds of the actions unchanged. The machine copies text, it never reads it.
8. **Rounds are consecutive and the Judge is asked before every repair**: the round in `working r` is the previous one plus one, and every `runAgent (r+1) (continue …)` was preceded by `askJudge` and a `judged progressing`; a repair is never started without the judgment and never after `stuck` or `unavailable`.

## The ports (the orchestrator owns them: it calls them) and their laws

`Workspace` (`prepare`, `cleanup`; cleanup is idempotent and safe after a failed prepare), `Agent` (`start`, `continue (feedback)`; returns the typed outcome and whether it committed; the final outcome is typed even when the agent died: the harness derives `blocked noFinish`), `Lander` (`validate`, `push`; `push` takes only a commit `validate` returned and never runs a check; a moved base answers `baseMoved`, it never pushes), `Reviewers` (one answer per supplied definition, read-only, order-independent), `Judge` (the typed question and its three answers; an unreachable or undecodable judge is `unavailable`, which the table reads as `stuck`: the decision fails closed). The lander's definitions (the reviewers, the checks, the principles) are DATA it supplies (0035).

## The reference model and the conformance vectors

A reference interpreter with in-memory ports whose answers are scripted. The vectors are language-neutral scenarios: a sequence of events with the expected sequence of actions and the final phase, covering each row of the table, a full success, a repair through checks, through a conflict and through findings, the fuse reached inside a repair, a Judge that says `stuck` and one that is `unavailable`, an unreviewable reviewer, a moved base re-validated more than once, the deadline, an abandoned run, and a failed preparation. Any binding runs them in its own tests.

## Open questions (the captain's)

1. **The kind when the wall deadline fires.** It is neither a conflict nor red checks: a new word (`timeout` was one of the pool's own words) or reuse `runFailed`. I would add the word: a requester acts on it differently (retry, or look for a hang).
2. **The kind of a refused push** (a ruleset of the remote refuses the commit): proposed `runFailed`, with the remote's words whole in the reason; or a new word.
3. **Reviewers with no definitions**: proposed: the machine skips `reviewing`, as in the table. Or a project must define at least one.
4. **Where `report`'s landed commit lives**: the outcome has only tool-call citations; the landed sha is carried beside it. Fine as proposed, or a field of the outcome?
5. **What the Judge sees** at a repair checkpoint: the typed facts above plus the failures' whole texts (a model may read prose; the machine never does). Which exact facts and how the question is worded is the Judge port's contract, to be calibrated on our history as 0032 does for the agent's checkpoint. And: the money and the judge are now needed by BOTH the agent and the orchestrator, which is the second consumer 0035 waits for: should `vbm-money` and `vbm-judge` be extracted before the orchestrator's specification, or after it?

## Order

Settle 1 to 5; create `vbm-orchestrator` (the policy, the data, `step`, the properties, the reference model, the vectors: specification first); release; then the two-step lander in vbm-land; then the orchestrator's interpreter and lung's bindings, which delete the worker, repair and landing parts of `pool/claim` and `scripts/task`.
