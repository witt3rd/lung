# 0050. The first round's failure is feedback, not a verdict

Status: accepted (2026-11-17). Amends 0040 (the orchestrator specification); vbm-orchestrator 0.10.0.

## What was measured

Every pool item whose first round the lander rejected ended `blocked(checksFailed)` after ONE round, and had to be rescued by hand (seven items between 2026-11-16 and 2026-11-17: a forbidden word used as a function name, two stale trust-ledger citations after a refactor, a changed test expectation, a generated file). The orchestrator's cost was visible in its own trace: after `validated(failed)` came `askJudge`, then `cleanup`, then `report blocked`, with no second round. The Judge was not broken: it answered every time (four recorded verdicts: 12%, 18%, 19% and 22% "converging"), because the machine asked it after the first failure, when there is exactly one round and nothing to judge convergence from, and the spec closes the task unless the Judge is confidently high.

## Decision

A failure of the first round (failed checks, a conflict, a reviewer's finding) resumes the worker at once, in the same session, with the whole feedback. The money ceiling still applies (`resumeOrFuse`). From the second failure on the Judge is asked, exactly as before. No number is introduced: it is not a count of rounds allowed, it is that one data point cannot show non-convergence. Money (the fuse) and the Judge's confident verdict still end a task that is going nowhere.

## What it costs and what it buys

One more round for a first failure that the Judge would have closed (about $0.1 to $0.5 on the frontier class, against $0.4 to $1.3 already spent on an item that then ended blocked), and the manual rescue disappears for the failures that are a minute's repair. The proofs: `resume_origin` is restated (a resume follows the Judge's `progressing` or the first round's failure, and in both cases only while the money is below the fuse), `first_failure_resumes` and `later_failure_asks` pin the two behaviours; ten of the thirty conformance vectors change shape.

## Not done here

The Judge is still given only the LAST failure, not the history of earlier rounds, so from the second failure on it still cannot tell a repeated failure from a new one. Passing the history (a change to `LungSpec.OrchJudge.stateKeys` and the machine's state) is the next change if second-round closures turn out to be premature; measure them first.
