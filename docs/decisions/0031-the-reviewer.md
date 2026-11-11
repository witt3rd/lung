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

## Built (order item 3): the `report_findings` tool and the reader of its result

Landed: `spec/LungSpec/ReviewTool.lean` (the tool, its declaration, and the journal reader), `Lung.Ports.reportPort`, the `LUNG_REVIEWER=1` profile switch
(`Lung.Roles`, solo agents only, off by default), `lung-agent review JOURNAL` (`LungSpec.Cli`, `LungSpec.CliPlan`, `Lung.CoreMain`), and
`scripts/test_review.sh`. Not in this item: the read-only jail profile, the viewpoint text, the lander hook, the pool wiring (order items 4-5).

What the run does. With the switch on, the profile's tools are the solo coder's `python` and `recall` and then `report_findings` (`ReviewTool.toolsFor`;
`toolsFor_third`: the third tool, `reportNumber`), and the system text gains `ReviewTool.reviewerNote`. `Profile.finishTool` is that number (`ReviewTool.endSlot`), so the machine
ends the run by its own rule (`Turn.endsRun`: that tool ran and its result is a success), and the tool ran exactly when its arguments decoded
(`ReviewTool.reportRun_ran`) — "a valid report ends the run" is one decision, not two. An invalid report does not end it: it is refused **by the tool** with
the reason the wire named (`DecodeError.detail`) and the advice to call again, and the run goes on. So the port is `valid := true` and the spec's answer is
what the model reads (a machine refusal would replace it with the generic bad-arguments line); arguments that are no JSON at all never reach the port (the
reply's reader stores no handle, the machine refuses the call).

What the reader reads, and what it does NOT. `ReviewTool.verdictOfJournal` is the verdict of the journal's reports, the last one deciding
(`verdict_last`, `superseded_by_later_reports`). A report is a call to `report_findings` in the reply's stored envelope (`Stored.decodeAssistant`) **paired
with the call the machine recorded at the same place** (`ReplyCall`, `isReport`): the name must be the tool's and the recorded tool number must not be 0. That
second half is not decoration. The first version read the envelope alone, and `scripts/test_review.sh` caught it: a run with the switch OFF whose model calls
`report_findings` anyway has that name and those arguments in the journal, and the reader counted it — a verdict from a tool the run did not have. The machine's
tool number is the typed fact that the run's profile had it (`LungSpec.Reply.toolNumber` is 0 for a name the list does not hold); `reportsIn_not_report` and
`witness_not_a_report` state it, and case F2 of the test runs it against the real binary. Nothing else of the journal is read: no text of the model's is
searched, cut or compared.

Admission statement. **Proofs**: (a) an invalid call is refused and is no report (`invalid_refused_no_report`, `reportRun_ran`); (b) a journal with no valid
call is `unreviewed` (`no_report_unreviewed`); (c) a journal's verdict is its last valid report's, an earlier one superseded (`verdict_last`,
`superseded_by_later_reports`); (d) `validArgs` holds exactly when `decode` is `ok` (`validArgs_iff`); (e) a journal whose only reports are invalid is
`unreviewed` (`only_invalid_unreviewed`), each with a witness that its hypothesis can hold (`witness_refusal`, `witness_empty_journal`, `witness_superseded` — which also shows a `fix`'s verdict
— `witness_only_invalid`, `witness_not_a_report`), plus (f) only a call the run's profile had the tool for is a report
(`isReport_tool`, `reportsIn_not_report`) and the switch adds exactly one tool and only its own note (`toolsFor_off`, `off_is_as_before`, `sysNote_off`,
`enabled_iff`). **Boundary checks**: `scripts/test_review.sh` (real binary, real jail, a stand-in at
the provider boundary) — one `fix` is `blocked` with the finding whole, notes only is `notes`, an empty list is `clean`, a malformed report is refused (its
reason in the journal) and the corrected one counts, a run that never reports is `unreviewed`, the switch off changes nothing, and the switch on adds exactly
the one tool after the base tools and the note after the system text — read from the request bodies the stand-in received. `scripts/test_cli_golden.sh`
pins `review`'s four command lines byte for byte. **Not proved**: that `Json.compress`/`Json.parse` are inverse and that a stored envelope reads back as the
calls it was written from (the toolchain and `Stored`; the witnesses take that as a hypothesis, as `Outcome.outcomeOf_record` does); that the handler asks the
switch only in a solo coder's branch and fills the tool list and the number with `toolsFor`/`toolCountFor`/`endSlot` (the driver's; `scripts/test_review.sh`
cases F, F2 and H run it against the real binary); that a provider honours the schema it is sent.

## Built (order item 4, the pool's half): the findings go back whole, and the reviewer can enforce

Landed in `pool/claim` behind ONE host-profile key, `review_enforce` (default 0, absent = the pool's outcomes and repairs exactly as they are today), with the
boundary checks in `scripts/test_pool_claim_review.sh`:

- **`LUNG_REVIEW_OUT` is always set** for a landing, to `review.json` in the run's scratch directory (outside the worktree, so a verdict is never part of the
  change), and the file is cleared before every attempt. With `review_enforce` 0 the lander is given nothing else about review (an ambient `LUNG_REVIEW_ENFORCE`
  in the caller's environment is removed from it), so the hook stays advisory and an exit 12 is the non-repairable `landRefused` it has always been: a
  worker whose landing the hook refuses today would lose its work, which is why enforcement is a host's decision and not a default.
- **With `review_enforce` 1** the lander also gets `LUNG_REVIEW_ENFORCE=1`, and after a refusal whose exit is 12 (the lander's "refused by a hook"; 13 is
  Tier 1, 11 the pool's own conflict markers, and those are repaired on their code as before, whatever the reviewer wrote) the verdict is read as TYPED data
  (exactly one JSON object in the file, `jq`; nothing decoded from the log's words): `blocked` -> `blocked(reviewFindings)`, repaired like any other failure (up to `repair_rounds`), its
  feedback the verdict JSON VERBATIM (the findings whole) plus the lander's COMPLETE output; `unreviewed` -> `blocked(unableToReview)`, never
  repaired and never landed, the work kept as `change.patch` (item 7). `clean`, `notes`, or a file with no verdict in it (another hook refused, or the lander
  has no reviewer) leaves the refusal the non-repairable `landRefused` it is today: a verdict is never inferred from an absent file, and an absent file is never
  an approval (item 3).
- **The verdict is recorded typed** in the item's outcome event (`review`, `reviewVerdict`) when the host enforces review and the file holds one, and the file is
  kept with the run's evidence, so a later calibration reads `clean` / `notes` / `blocked` / `unreviewed` from the record.
- **Not deleted yet: the old feedback construction.** The digest (`grep`/`tail`/`cut` of the lander's output, `pool/claim`'s `said`) is still the feedback for
  a Tier 1 failure (13), a conflicting change (11) and a failed project check (`finishCheckFailed`); the review path does NOT use it. It stays because
  sessions-off cannot use a whole-text path (there is no continued session to hand it to: decision 0030's Order (2), which makes the pool's repair rounds a
  session, is not landed), so deleting it now would leave those three failures with no feedback at all. Delete it in the contract step, with the sessions
  wiring.
- **Not in this item**: the fallback ladder by class and the class recorded in the verdict (item 7's ladder), and the sessions form of a repair round. A
  project whose lander has NO `post-tier1` hook writes no file, so with `review_enforce` 1 its exit-12 refusals stay `landRefused` (not `unreviewed`): the
  key is per host and off until a host's projects are known to run the hook.

## Status update (2026-11-11): the post-tier1 hook is removed

Decision 4 above put the reviewer in the landing tool as a `post-tier1` hook. It was built (advisory), measured (it found all five known defects in the Inbox spec), and then REMOVED, for these reasons, which are the reasons it was the wrong shape and not that reviewers are unwanted:
- It runs an AGENT inside a step the landing tool bounds at 600 s. A slow review was killed and the kill REFUSED a landing even though the hook was advisory.
- It adds minutes and real money to every landing, and it ran on a route that did not cache its prompt (about 18 times too dear).
- It was hand-written shell, outside the spec -> code path, and it grew special cases (a model default, a timeout, an environment seam) each time it hit a limit.

The reviewer itself is unchanged and wanted: a lung agent in a read-only jail, ending with a typed `report_findings` (`ReviewWire`, `ReviewTool`, `lung-agent review`, landed and tested), whose findings go back to the worker. What is NOT yet designed is WHERE it runs and who starts it. That is to be SPECIFIED before it is built again (who starts a review, what it reads, how long it may run under the money design of 0032, what a refusal means), not scripted. `review/review.md` (the viewpoint, data) stays.

