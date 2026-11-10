# 0031 — The reviewer: a lung agent in a read-only jail, run by the lander's post-tier1 hook

Status: the design decided 2026-11-10 (captain: "get the reviewer working ASAP"; workers and reviewers are lung agents, 0030); the evidence below was measured the same day; "Order" is proposed. Amends 0026 in one place (see "Where it runs").

## Why
Four kinds of defect passed the prover, Tier 1 and the pool, and were found only by reading: a theorem proved under an unsatisfiable hypothesis (the Inbox steer rule), a theorem stated about the wrong operation (`no_identity_lock`, about `send` not `claim`), a name claiming more than the statement (`delivery_reopens`, then `liveMark`), and a restated theorem that reused one variable for two things (`cost_cached_mono`). Separately, 2 of 5 pool outcomes contradicted what the agent itself said (a run that wrote "I am not landing it" was landed; a run that wrote "No change landed" landed a scratch file).

## Measured (2026-11-10)
One file and a "semantic fidelity" viewpoint (does each theorem say what its name and docstring claim? is a hypothesis unsatisfiable? does a docstring name something that does not exist?), 8 known defects over 4 files, graded by the decision model (Jev) per defect, 6 files per row:

| reviewer | found | per file | cost (6 files) |
|---|---|---|---|
| deepseek, reasoning off (what workers run) | 6/8 | 11 s | $0.010 |
| haiku, reasoning on | 5/8 | 12 s | $0.010 |
| deepseek, reasoning on | 8/8 | 147 s | $0.141 |
| deepseek, high | 7/8 | 164 s | $0.125 |
| **sonnet 5.5, reasoning on** | **8/8** | **12 s** | **$0.137** |

Reasoning matters for judgement work (deepseek 6/8 to 8/8). Findings on two files taken to be clean were TRUE (a theorem weaker than its header; a docstring that says "else" where the code has no fallback), so a finding needs a severity. A single call sees only one file: cross-file contracts, callers and "does this exist elsewhere" need a loop with tools.

## Decided
1. **The reviewer is a lung agent** (one core, 0006), a profile whose instructions are a viewpoint, class `frontier` with reasoning on (0030's classes).
2. **Read-only, enforced by the kernel**, not by a prompt: the lander's scratch worktree is the combination Tier 1 just validated, and a reviewer must not be able to change it. Tested: with the whole workspace in the jail's protect list, a new file and an append both failed with `EROFS`, the file was unchanged, reads worked. The reviewer's own journal lives OUTSIDE the worktree.
3. **A typed result.** The reviewer ends by calling `report_findings`, whose arguments are `ReviewWire` (`{declaration, severity: fix|note, why}`); the harness reads that call from the journal. Nothing is parsed from prose. A reply that cannot be decoded is `unreviewed`, never an approval. Only `fix` blocks.
4. **Where it runs.** As lung's `post-tier1` hook in `.land/land.d/` (vbm-land 6.4): run from `origin/main`, in the lander's scratch worktree, after Tier 1 passed; a non-zero exit refuses the landing. It judges the exact combination, and a change cannot rewrite its own reviewer. **This amends 0026**, which allowed a judge only in runtime layers and "never in Tier 1": the reviewer runs AFTER Tier 1, may only refuse a landing, can never make main red, and Tier 1 stays deterministic and model-free.
5. **The pool reads the verdict as typed JSON** at a path it names in the environment, never from text, and gives the worker the findings WHOLE (this deletes the `grep`/`head`/`cut` repair feedback in `pool/claim`).
6. **Sessions** (0030) come with `--continue`: each reviewer then keeps its session across rounds. Until then each round is a fresh instance.
7. **An unreachable reviewer** (decided 2026-11-10, captain). First a **fallback ladder by class**, which is configuration: `frontier`, then `everyday` with reasoning on, then `fast`. A weaker review beats none, and the verdict records, as typed data, WHICH class reviewed, so a weak review is never mistaken for a full one. Measured recall behind the order: 8/8, 8/8 (slow), 5/8. If every rung fails, the item ends `blocked(unableToReview)`: a typed terminal outcome and a message to the requester (0029), who decides to retry or waive. There is NO hold (a held item's state is a worktree on one host and would be redone from scratch elsewhere), NO debt trailer and NO sweeper: no pending state to recover. The work is not lost (`change.patch` is kept on the host; the event names the host and the run). `unableToReview` is never repairable: the repair loop must not re-run the worker, because nothing in its work is wrong (`blocked(reviewFindings)`, a reviewer that answered, is repairable). A true provider outage stops the workers too, so this is expected to be exceedingly rare.

## Open
- Which viewpoints beyond fidelity (Architect, Warden), and whether findings cite numbered principles.
- The cost of an agent reviewer per landing (measured for one call: about $0.02 a file; a loop costs more).
- Whether Jev should confirm a `fix` is a real defect and not wording before it blocks.

## Order (proposed)
(1) `ReviewWire` (the typed contract); (2) typed outcomes in the pool; (3) the `report_findings` tool and a reader of its result; (4) the reviewer profile and viewpoint file, the hook, and the pool reading the verdict; (5) replay the known-defect set through the agent reviewer as the acceptance evidence.
