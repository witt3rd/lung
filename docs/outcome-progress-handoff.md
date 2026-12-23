# Handoff: did the work advance the delegated outcome?

**Design proposal, not a dispatch order.** The product requirement lives in [2.2.2, Stop at value](../USER_STORIES.md#epic-22-run-a-project-without-feeding-its-queue-c-i-0608-i-2425). Preserve the historical verdict. No new service, gate, schema, agent role, paid experiment or rollout is approved here. Start review at `d539c01c`; recheck current callers before implementation.

## The decision to design

A person asks for an outcome and supplies the evidence that would count. At each consequential continuation the same agent core must be able to answer: **what changed for that outcome, what remains unresolved, and why is the next action warranted?** The answer can be “we do not know yet.” A failed experiment that rules out an approach can advance the work; publishing an irrelevant change need not. Acceptance belongs to the authorized recipient or verifier, never to the worker's account of its own effort.

Start with the [paired recipient failure](mission-reconciliation.md#stop-at-value-222). The worker did not get the stored criterion and opposite recipient results produced the same planning decision. Restore that correspondence first. A better judge cannot recover an omitted objective. Compare with direct completion, the existing continuation and doing nothing. If preserving the criterion and reconciling the result suffice for a case, do not add a model call.

## Evidence and limits

- Worker `lung-in-a-fresh-scripts-wt-worktree-50a8b6`, generation 1, landed `b0d5debc`. Use the authorized retained journal, usage records, recipient commit and report; do not commit raw prompts or depend on a particular host. Join tool calls to results by ID and resolve stored payloads before comparing content. Preserve missing/undecodable observations. The run spent $18.23 over 642 model calls and 5,967 seconds including build and validation. The first observed `edit()` attempt at call 591 failed; this is not proof of no earlier work. Calls 336–413 repeated one operation and identical displayed output. The next request contracted from 474,633 to 49,456 reported prompt tokens and recalled the assignment. Correlation, not proof that contraction broke the loop. Two separate roughly 900-second stalls had a reproduced orphan-pipe mechanism (`695b3fef`), not an observed historical process tree.
- `Turn.lean:isRepeated` compares handles; `RoleGuard.lean:profileOf` inherits the non-read-only registry default. Do not mark arbitrary Python as pure. `RepeatObservation.lean` and `WireRequest.lean` (`ba609db5`, `d539c01c`) reference equal adjacent displayed results **after** execution. An offline scripted replay reached 78 executions vs 56 before budget exhaustion on the earlier build. Different completion lengths and a scripted model preclude claiming fewer live calls, lower real spend or a cured loop. Smaller requests might prolong repetition.
- `Heartbeat.lean:mkBeat` tracks journal movement. `AgentProgress.lean:wire/stateOf` calls activity progress; `InstancesRead.lean:progressVerdictM` supplies only some fields for instance observation. `WorkCalls.lean:watchKindOf` covers setup. Trace actual worker wiring rather than assuming any judge ran. `CommandSettlement.lean` specifies observations, not OS enforcement. Preserve health monitoring; do not reinterpret its verdict as achievement.

## One outcome across the product

| Existing responsibility | Required correspondence |
|---|---|
| M1 authority, delivery, recovery | Carry the delegator, scope, criterion revision and authorized verifier from request to recipient. A retry cannot expand authority, reset spend or repeat an uncertain effect. |
| M2 conversation, stewardship, specialists, operations | A question, a background assignment and a project deliverable use the same facts. Child results are evidence for a specific parent obligation, not acceptance of the parent. Show the requester the last evidenced change, remaining blocker, cost and next decision. |
| M3 operation and retirement | A slow live process can be waiting legitimately. Preserve ownership across interruption. A settled command is not an accepted outcome; pending cleanup remains visible even after acceptance. |
| M4 continuity and memory | Restore the current commission, evidence and open obligations from the journal and authorized records. Treat recalled lessons as attributed testimony, not proof or permission. A new genuine turn can revise the commission; internal messages cannot. |
| M5 embedded applications | Consumers supply criteria, authority and recipient evidence via existing ports. Demonstrate a non-code outcome as well as a repository change. No Git, database vendor, host or chat-specific core policy. |

## Proposed contract and sources of truth

These are logical views, not proposed tables. Map each field to existing types, producer, reader and replay key before adding anything. Durable factory decisions belong in shared Postgres; use the existing execution journal for ordered observations and out-of-line evidence. Telemetry is not authoritative. No sidecar state files.

1. **Commission:** scoped outcome ID, revision, beneficiary, deliverable and parent links where applicable, actual criterion and required evidence, authority and spend policy, return address. Preserve free text verbatim where it is the user's criterion; never parse it for policy. Missing required criteria block consequential dispatch; a simple question does not require a project plan.
2. **Observation:** attempt/generation, ordered event and operation IDs, source and revision, result reference, observed effects and recipient acknowledgments, failures, outstanding ownership and spend. Separate `unknown`, `not observed` and `observed absent`. Fresh handles do not establish fresh content. Equal content does not establish equal effects. Preserve conflicting evidence, invalidations and negative findings.
3. **Comparison:** same commission revision, previous accepted evidence checkpoint and current event boundary, obligation affected, evidence added or invalidated, outstanding uncertainty, attempted approach and proposed next action with rationale. First look establishes a baseline, not a stall. A changed criterion starts a new comparison and retains the previous history. Reject stale, cross-tenant or unrelated evidence; do not transfer private evidence to an unauthorized judge.
4. **Disposition:** record inputs by reference, decision and reason, unresolved effects, next authorized owner/action, and observed recipient result separately. Bind each decision to commission revision, generation and evidence boundary. Duplicate wakes replay the existing decision, not its side effects. Concurrent results must re-read current authority and revision before dispatch.

## Decision semantics

Keep liveness, activity, advancement and acceptance independent. The first two report execution health only. Use deterministic port facts for acknowledged effects and criterion checks where available. For semantic comparisons use the existing Judge port, with the criterion, attributed before/after evidence and outstanding obligations, not raw counters. Require a typed answer: `advanced` (what changed and supporting references), `waiting` (specific external dependency and wake condition), `revisit` (what is unresolved and a materially different approach), `blocked` (missing authority, evidence or decision and who can supply it), or `unknown`. Validate referenced evidence and scope mechanically. A judge may dispute an argument without refuting its conclusion. Never let prose, output similarity, token volume, elapsed time, model spend or a repetition count decide advancement.

Apply the following precedence in the existing continuation and acceptance paths. A progress verdict never grants permission, declares acceptance or abandons cleanup.

| Condition | Required behavior |
|---|---|
| Cancellation, authority loss, safety or money stop | No new unauthorized effect. Preserve evidence, settle owned work and report unresolved effects under existing policy. |
| Effect sent, acknowledgment missing or contradictory | Query the recipient using the original operation identity before retry. If unresolved, retain `unknown` and identify the reconciliation owner. |
| Current authorized acceptance evidenced | Close the covered obligations once; return evidence to the requester. No extra planning on the same wake. Retain outstanding delivery or retirement duties. |
| Candidate ready but not accepted | Submit to the existing verifier once. On rejection retain the objection and reopen only affected obligations. A commit, tool exit or model finish alone is insufficient. |
| Work outstanding and `advanced` | Continue only the remaining authorized work. Preserve the delta and the evidence that would resolve the next uncertainty. |
| `waiting` with a real pending dependency | Preserve the pending operation and resume on its typed change; do not resubmit or spend calls polling an unchanged state. |
| `revisit` | Restore purpose and prior evidence. Continue only for a justified next action; if no different approach or changed premise is available, return a concrete blocker rather than recursively reorienting. |
| `blocked`, unavailable judge, invalid answer or insufficient evidence | Record the distinction. Do not infer success, failure or permission. Allow independently authorized observation/reconciliation; otherwise pause with the missing fact and a resumable next step. Do not kill a healthy process merely because judgment is unavailable. |

**Where to compare:** at the existing decision to continue after a tool batch, before retry or replanning, on restoration and before closure. Reuse an applicable decision for the same evidence boundary. Exact recurrence can identify a comparison opportunity, not prove a stall. Do not invoke a paid judge on every tool call. Before wiring, demonstrate how both exact repeats and overlapping reads reach a comparison, and how an unchanged comparison avoids another paid decision. If existing boundaries cannot do this economically, bring that specific tradeoff back for review. No new fixed cadence, cap, feature switch or unbounded judge-on-judge loop.

## Value of the next action

Progress describes what changed. Value addresses what to do **next**. A useful discovery can make further work unnecessary. An unsuccessful experiment can justify a different one. The owner defines the benefit, including nonfinancial benefits such as understanding, companionship or exploration. Do not manufacture a score or require an open conversation to have a project deliverable.

At a continuation decision compare the proposed action with the best available alternative, including waiting, returning a partial answer and doing nothing. Identify the remaining need, plausible benefit, new evidence expected, changed premise or recovery condition, incremental exposure (including uncertain charges), delay, shared capacity, risk and owner attention. Ignore sunk cost as a reason to continue. Record the reason and supporting references in the existing disposition. Distinguish unknown cost from free and a reservation from a settled charge. Reuse deterministic facts first; request judgment only for unresolved meaning. No per-turn toll or additional planning loop.

Authority and safety precede value. Never infer permission from expected benefit. If a worthwhile action cannot run, name the actual constraint, its owner and the event that permits resumption. If no worthwhile action remains, return what is known and unmet without claiming acceptance. If judgment is unavailable, preserve the pending decision; neither spend indefinitely nor label the objective failed. Apply the [limits contract](limits.md#value-and-authority) before removing a fallback.

**Paired controls for 2.2.2:**

- Give two consumers independent entitlements on one host. Exhaust one; the other must still work. Repeat with a genuine shared provider quota: respect the aggregate, expose contention and resume eligible work fairly. Reassignment must not reset liability.
- Contrast a long converging repair and a short loop with no changed premise. Reverse the durations. Neither elapsed time nor call count may decide. Contrast a quiet live build with a lost transport and a confirmed runaway; preserve, reconcile or contain respectively.
- Compare an expensive action with a cheaper equally effective alternative, then change the owner's need so the expensive action provides unique value. Verify the rationale changes, but permission never expands. Repeat with unknown metering and with a subscription rather than token pricing.
- Place decisive evidence beyond the former snapshot cut and last visible page. Verify complete retrieval and identical acceptance to the unsliced control. Remove access to the continuation: the answer must disclose what is missing, not conclude absence.

## Recovery and context

Reconstruct from the authoritative commission and ordered evidence, not an unverified model summary. Keep the criterion, completed and rejected approaches, pending operations, uncertainties, last supported change and next justified action available across elision, handoff, crash and reassignment. Use attributed references with recall for large evidence. Do not rewrite prior admitted messages or advance the human-turn media boundary. Preserve conflicting evidence and failures even after a successful retry. Reconcile a lost response before dispatching again; never treat an interrupted child as known retired. A restarted agent should be able to explain why it is continuing without repeating discovery to reconstruct its assignment.

## Acceptance replay

Use isolated fixtures and captured process-boundary requests first. Pin the source, built executable, configuration, input, journal range and independent recipient observations. Compare the current baseline with the proposed path on the same initial state. Separate scripted behavior from model behavior.

| Paired case | Observable pass condition |
|---|---|
| Same activity, opposite recipient outcomes | Criterion reaches worker and verifier unchanged. Accepted case stops before another plan; rejected case preserves the objection. Repeat wake causes no duplicate action. |
| Equal call counts and spend, different evidence | A ruled-out hypothesis can advance an obligation; unchanged rediscovery cannot be credited merely for activity. Explain each verdict from cited evidence. |
| Historical read loop and shifted ranges | Replay the 78 exact observations and the overlapping reads outside that sequence. Demonstrate a justified change of approach or specific stop **before** relying on context exhaustion. Do not claim a scripted responder changed its mind. |
| Legitimate repeated operation | Same command after source revision change obtains new evidence. Identical output from distinct authorized writes does not suppress either effect. Lost acknowledgment of the *same* write does not duplicate it. |
| Quiet productive job vs stalled execution | Preserve a live build or pending external reply. Recover a failed child through the execution owner, not a semantic verdict. Capture stdout/stderr completion and retirement separately. |
| Elision, crash, retry and concurrent wake | Restore the same revision and obligations; stale work cannot close a revised goal. A new human image replaces the old one; synthetic recovery preserves current evidence. |
| Missing judge, invalid citation, inaccessible evidence | No false acceptance, blind retry, leaked evidence or unfounded accusation of failure. Report what is unknown and how to resume. |
| Non-code request and specialist handoff | Return a verifiable answer to the originating conversation. A specialist's successful tool call cannot close an unanswered user request. |

Measure at equal accepted outcome quality: total elapsed and active time, model and judge calls and spend, tool time, evidence recovered, repeated work, owner interventions, false stalls, premature closures, duplicate effects and unresolved cleanup. Include failures and denominators. Report unavailable figures as unknown. Do not optimize for edit count, fewer reads, shorter prompts or lower cost by sacrificing correctness. A claim of improved live behavior needs an independently reviewed, authorized paired run; the historical trace alone cannot establish it.

## Implementation handoff and stop conditions

1. Trace one actual criterion through submission, queue, worker request, journal, verifier, recipient and next wake. Locate the first missing or changed field. Trace `AgentProgress` separately to its actual consumer. Record which decisions are wired, not merely proved. Reuse existing acceptance, recovery, Judge and context ports. Check Lean core and the VBM family before defining a new type.
2. Start with the opposite-recipient replay and an unchanged-evidence control. Fix the first broken correspondence. Propose the smallest necessary change to continuation only if the worker replay still fails. Name the superseded decision or machinery. No parallel planner, separate progress service or autonomous campaign.
3. Specify in Lean first, with witnesses: activity alone cannot imply advancement; valid acceptance prevents further planning for that revision; unknown effects forbid duplicate dispatch; changed evidence permits legitimate reconsideration; unsupported judgment cannot claim completion; replay preserves scope and pending ownership. State the port assumptions. Prove the positive path as well as refusals.
4. Wire the proved decision once, remove the superseded path, and verify actual requests and recipient effects through the product binary. Exercise interruption immediately before and after each effect. Use an independent reviewer for necessity and source-to-runtime correspondence. Revert wiring on unsafe behavior; preserve previous evidence and reconcile outstanding effects before resuming.
5. Stop when the agreed cases pass or a specific unresolved dependency prevents a decision. Return observed results, dissent, cost and remaining uncertainty to the owner. Do not expand the backlog, start live paid workers, migrate data or change authority as part of this handoff.
