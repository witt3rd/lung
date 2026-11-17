# 0052: a red gate is the worker's to resolve; "unchanged" on a resume is a retry

Status: decided (2026-11-17). Amends 0050.

## Observed
Of the pool's last 53 outcomes, 17 were blocked, and the newest cluster of `noProgress` blocks (MemoryPort, Verifier, Gateway, Interp, DispatchRunCli) were all good changes. Each had been refused by a Tier 1 failure the change did not cause (a supervisor race under load, a test that read the host's real load). The worker, resumed with the lander's raw report, correctly said "this is unrelated" and finished without a new commit; the orchestrator read "done, nothing changed" as a verdict and closed the task `noProgress`.

Two faults, both ours:
1. **The worker got the lander's report and nothing else.** Nothing told it that an unrelated failure is still its to resolve, which is the lung rule ("the worker owns its change").
2. **A resumed round that changed nothing was reported as `none`**, so the machine could not tell "never delivered anything" from "judged the failure not mine".

## Decided
- `LungSpec.OrchestrateAgentRead.framed`: a preamble chosen by the failure's TYPED kind (checks, conflict, findings) precedes the report, which stays whole at the end (`framed_ends_with_report`). For checks: it does not land until green whoever caused it; repair your change, or fix the cause of an unrelated failure (tests, scripts and generated files are ordinary code), or re-run and, if it does not reproduce, finish unchanged and the same commit is validated again; never finish by saying it is not yours.
- `LungSpec.OrchestrateAgentRead.roundCommit`: a round that changed nothing reports none when it was the FIRST (still `noProgress`: nothing was delivered) but the branch head when it was a RESUME. The machine (vbm-orchestrator, unchanged) then validates that commit again; a second failure asks the Judge as before, so a change that really is broken still ends.

## Not done
No cap and no flake list: whether a failure is a flake is never decided by code or by reading the report; the second validation decides it.
