# 0039: the task and the orchestrator's contract

Status: decided 2026-11-12 (captain: "as you recommend", on the six questions below, whose answers are recorded in "Decided"). Builds on 0035 (the two machines), 0037 (`vbm-work`),
0038 (the decomposition), 0031 (reviewers), 0030 (sessions), 0020 (typed outcomes).

## What exists today (read from `pool/claim` and `scripts/task`, not from memory)

One claim runs these steps in one 575-line script and a 164-line one: (1) the host guard; (2) re-attach a dead run of this host and destroy its worktree;
(3) choose from the snapshot and claim by id; (4) lease a worktree of the project's clone; (5) the router, ONCE after the claim: the decision model picks the
model class and reasoning level; (6) run the worker agent in the jail (the lander's own files read-only), then the finish check outside the jail;
(7) the harness, not the agent, commits a run whose typed outcome is `done` or `doneWithAssumptions`, and only that; (8) land through the project's own
lander (Tier 1 on the rebased tree, then a fast-forward push); (9) on exit 13 (Tier 1 failed) or 11 (conflict) a repair round: the SAME session continues
with the failure whole, up to `repair_rounds`; exit 12 (a protected path) is never repaired; (10) report the typed outcome; (11) destroy the worktree, on every path.

## The task: the orchestrator's input

The item the pool holds mixes two things. **What is asked** (the orchestrator's input) and **how it is scheduled** (the dispatcher's):

| field | belongs to | note |
|---|---|---|
| `id`, `project`, `intent` (the brief), `doneWhen` (how it is checked), `files` (hints) | the task (`vbm-work`) | what a worker is told |
| the change class (which gates the diff must pass: docs, impl, spec, tightening, ...) | the task (`vbm-work`) | an upper bound the diff must stay under |
| `priority`, serialisation `keys`, `deps`, `needs` (labels), `retries`, the enqueue tick | the dispatcher's entry around the task | the orchestrator never reads them |
| the model class and the reasoning level | NOT the task: the worker's profile, chosen by the router (a port) | role data (0006) |

So `Task = {id, project, intent, doneWhen, files, changeClass}` and the queue's `Entry = Task + scheduling facts`. Two different things are called "class" today
(the change class of `Pool.Class`, and the model class of `pool/task --class`); the vocabulary names the first `ChangeClass` and the second belongs to the profile.

## The cycle as a sans-I/O machine

State: `preparing`, `working(round)`, `checking`, `reviewing`, `landing`, `closed(outcome)`.
Events (each typed data, never a log line): `prepared`, `agentFinished(outcome)`, `checked(passed | failed report)`, `reviewed(verdict, findings)`,
`landed(sha) | refused(why)`, `leaseLost`. Actions: `prepare`, `runAgent(first | continue with the whole feedback)`, `runChecks`, `runReviewers(definitions)`, `land`,
`cleanup`, `report(outcome)`.

The properties to prove (each with a witness that its hypothesis can hold):
1. **It ends**: every sequence of events reaches `closed` or is cut by `leaseLost`, and the rounds are bounded by a policy value named with the harm it prevents (a runaway spend).
2. **Exactly one outcome**, typed (`vbm-work`'s `Outcome`), and no action after `closed`.
3. **It lands only when it must**: `land` is an action only after the checks passed AND the review is not `blocked` AND the worker's outcome is `done` or `doneWithAssumptions`; a worker's `blocked` or `needsClarification` ends the task without landing.
4. **Criticism goes back to the same session**: a `fix` finding or a failed check returns to the worker as a `continue`, never a new session, carrying the finding whole (0030).
5. **An unreachable reviewer never approves**: `unreviewed` closes as `blocked(unableToReview)`, never lands, never repairs (0031).
6. **Cleanup happens exactly once on every path**, including `leaseLost`.
7. **No decision from prose**: the machine reads only the typed fields of events.

## The orchestrator's ports (it owns them: it calls them)

`Workspace` (prepare, cleanup), `Agent` (start a session, continue it with a message, return the typed outcome and a handle to its evidence), `Checks`
(run the checks the lander defines, return a typed result), `Reviewers` (run each reviewer definition read-only, given the diff and the changed files UP FRONT,
return typed findings), `Landing` (land the validated tree, return `landed(sha)` or a typed refusal). The lander (vbm-land) DEFINES the principles, the reviewer
definitions and the checks as data and performs the landing; it runs nothing agentic (0035).

## Decided (the captain, 2026-11-12: the recommendations below)

1. **Checks run once, on the rebased tree: a two-step lander.** vbm-land gets `validate` (rebase, run every check, no push; returns the rebased commit it tested) and `push` (a fast-forward of exactly that commit; if the base moved, validate again). Reviewers see the validated rebased tree, a repair re-validates, and nothing runs twice. Lands in vbm-land before the orchestrator's interpreter.
2. **Names:** `ChangeClass` in the task (docs, impl, spec, tightening, loosening, trustedC, infra, scout; the words are the constructor names, `impl` the default the pool already stores); the model class and the reasoning level belong to the worker's profile.
3. **New kinds of block, new words only, four:** `checksFailed`, `reviewFindings`, `unableToReview`, `conflictUnresolved`. Running out of rounds is NOT a kind: a task that exhausts its rounds closes as the kind of its LAST failure (what the requester can act on). `reviewFindings` and `unableToReview` are already the pool's words (0031). All four are the harness's own: a model may never claim them (`byModel` is false). No existing word changes; an old journal decodes as before.
4. **The round bound** is a policy value of the host profile (it protects spend: a runaway repair loop), named with that harm; a project's lander definitions may override it later.
5. **Reviewer definitions** are data files the lander owns (in `.land/`); the first set (correctness, the repository's own rules, security) is written after the machine exists.
6. **Preparation and cleanup are the orchestrator's `Workspace` port** (the clone cache, the worktree, the prebuild, the destroy); the dispatcher only hands over a task and takes back an outcome.

## Order after the answers

The task and `ChangeClass` and the new kinds into `vbm-work` (a release); then `vbm-orchestrator`'s specification, its proofs, its reference model; then, only then, its
interpreter; the two-step lander lands in vbm-land first if the answer to 1 is yes.
