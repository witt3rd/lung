# Composable multi-agent execution

**Plan of record for this initiative.** The [consolidated Lung roadmap](../../ROADMAP.md), introduced at `9c9b97f2`, remains the authority for product priorities and release criteria. This document neither changes its A–I order nor replaces its acceptance and recovery work. L01–L13 are local design references, not queue IDs. [PostgreSQL](../decisions/0080-state-lives-in-the-database.md) remains authoritative for live work, assignments, evidence and decisions. No dispatch, spending, publication or deployment is authorized by this document.

## The experience we want

> **Owner:** Here's the roadmap. Go do it.

The Captain reads the agreed source, identifies the first independent tasks, chooses specialists and placement, and gets work moving within delegated authority. The conversation stays usable. The owner can ask what changed, inspect a worker, redirect the effort or leave and return. The Captain reports accepted outcomes, material failures and decisions that genuinely require the owner. The owner need not transcribe an existing plan into a second planning system or keep a terminal alive.

**Coordination is the coordinating agent's job.** Require structure where correctness, safety or user intent demands it. Do not require the human to supply it twice. A short instruction inherits established constraints; it does not supply missing authority.

| Interaction | Example | What Lung does |
|---|---|---|
| Conversational | “Get an independent opinion on this finding.” | Delegate one question and return evidence without starting a planning campaign. |
| Directed | “Use two engineers and an independent reviewer. LAN only. No writes.” | Honor the roles, independence, placement and authority constraints or explain why it cannot proceed. |
| Structured | “Sustain this mission against these objectives.” | Run the existing steward, OKR, initiative, work-unit and case methodology. |

Move between these styles without losing ownership, decisions or evidence. The opinionated factory remains a first-class composition of Lung, not an entry requirement for every task. Do not add a second agent framework, scheduler, queue or memory service.

## Building blocks

- **Engagement:** a durable undertaking, from a single question to a multi-repository roadmap. Recover its intent, source revision, Captain, constraints, authority, resource policy, dependencies, acceptance evidence and unresolved decisions from existing Lung state wherever possible. Detect a changed roadmap rather than silently widening the assignment. The concept does not prescribe a new table or file format.
- **Captain:** a role responsible for accomplishing the undertaking. Decompose, assign, monitor the critical path, detect stalls, reconcile disagreement, replace ineffective approaches, arrange independent review and integrate accepted results. Resolve routine issues without asking the owner to manage workers. Escalate when evidence is inconclusive, authority is missing or the objective must change. A **Steward** sustains a mission over time and can commission an engagement. Neither requires a separate agent implementation.
- **Specialist:** a profile supplies skills, model preferences, tools and verification practice. An identity supplies continuity of experience. An assignment supplies purpose, acceptance conditions and narrower rights. Many fresh identities can use the same profile; a returning identity can bring authorized experience. Being a subordinate is a relationship for this assignment, not a permanent agent type.
- **Memory:** attach only authorized class, project/domain and individual Prospecta scopes. Select write destinations explicitly. Keep independent reviewers free of the author's conclusions and private memory when independence requires it. Scope and retraction checks apply on handoff, replay and recall. Memory is attributed experience, not proof of acceptance or authority to act. Git owns source revisions; Lung owns execution records.
- **Placement:** use existing local, LAN and elastic capacity under the applicable profile and policy. A preferred model or available cloud worker never overrides locality, privacy or spending constraints. Explain blocked placement instead of silently relaxing it.

Start with [one core](../decisions/0006-one-core.md), [ports](../decisions/0007-system-proof-architecture.md), [delegation](../../spec/LungSpec/Delegation.lean), [capacity](../../spec/LungSpec/Capacity.lean), [memory operations](../memory-operations.md) and [acceptance](../../spec/LungSpec/TaskAcceptance.lean). These are investigation points, not claims of end-to-end support. Reuse Lean and VBM components before adding product-specific behavior. Put decisions in executable Lean; exercise the actual port implementations.

### Compose behavior, not separate products

| Capability | Operations to account for, not a prescribed API |
|---|---|
| Lifecycle | Spawn or attach, assign, suspend, resume, cancel, retire |
| Communication | Send, request, publish, subscribe, hand off, escalate |
| Coordination | Claim, release, declare dependencies, await, collect, checkpoint, steer, replace |
| Verification | Inspect, challenge, verify, accept, reject, integrate |
| Knowledge | Recall, retain, cite and share within scope; interpretation and reflection stay with the agent |

A Captain can start with parallel investigations, collect competing explanations, run a paired implementation or a pipeline, and finish with independent challenges. Other compositions include a dependency graph, a shared claim pool, a hierarchy of team leads and continuous stewardship. Changing the topology must not duplicate claims, reset allowances, invalidate reviewer independence or lose outstanding work. Demonstrate a non-code assignment too: a literature comparison needs citations, not a branch or a commit.

## Capability milestones

Start with **L01 and the read-only L13 scenario**. For each gap, identify the smallest missing behavior and show its effect through the user's actual surface. If an existing capability works, use it. If the problem is discoverability, improve the interaction rather than rebuilding the mechanism. L10 applies from the first slice, not after delegation ships.

| Ref | Outcome | Decisive observation |
|---|---|---|
| L01 | Capability and usability audit | Trace a real request through the current revision. Classify each step as usable, hard to find, awkward, specified but unwired, partial or absent. Record the first failed boundary and a working control. |
| L02 | Composable execution primitives | Extract only missing common operations. One conversation and one existing factory path exercise the same transitions and ports without maintaining parallel implementations. |
| L03 | Lightweight engagements | Accept a question or existing roadmap without manual OKR entry. Recover the source, intent, constraints and completion criteria; ask only for material missing decisions. |
| L04 | Captain coordination | Derive ready work from dependencies. Detect a blocked assignment, redirect independent work, and surface a specific owner decision instead of spinning or inventing tasks. |
| L05 | Specialist profiles and identity | Run distinct specialists, reuse a profile with fresh identities, and resume an authorized returning specialist. Demonstrate a denied memory scope and an independently informed reviewer. |
| L06 | Background delegation | A second conversational turn succeeds while a child runs. Completion, refusal and failure reach the Captain without a human polling the queue. |
| L07 | Team inspection and control | Show owner, status, progress evidence, dependencies, cost, retries and decisions on demand. Inspect, message, steer, pause, resume, cancel or replace one worker without disrupting siblings. |
| L08 | Adaptive topologies | Recompose fan-out and synthesis into a pipeline with independent review. Demonstrate a competing-design comparison and a non-code task using the same machinery. |
| L09 | Durable continuity | Interrupt a coordinator and a worker separately. A resumed or replacement Captain reconciles assignments, late results and uncertain effects without blind retries or duplicated acceptance. |
| L10 | Authority and resources | Prove applicable safety properties on executed decisions and exercise refusals at the actual tool, memory, placement, spend and publication boundaries. Include stale ownership and cancellation races. |
| L11 | Fleet and model placement | Exercise eligible LAN and elastic execution separately. A LAN-only task remains local when capacity disappears. Reconcile actual usage, retries and charges; missing telemetry cannot authorize spending. |
| L12 | Preserve the factory | Demonstrate a structured steward undertaking on the shared primitives. Keep the consolidated roadmap's independent acceptance, recovery and publication criteria intact. |
| L13 | Prospecta reference engagement | Run the pilot below. Expand to separately authorized implementation and review only after the relevant safeguards work. Never infer permission to deploy. |

## First acceptance scenario: Prospecta P01

**First observation:** [L01 field test at `660a9a78`](first-contact.md) reached the chat boundary, not a specialist. Native chat did not expose the inbox pair in the tested configuration; steward research submission required a file. L13 remains open.

**First process control:** [reviewer boundary cases H–I](../../scripts/test_review.sh) exercise an evidence-only reviewer without the built-in Python port. An offline parent calls a second `lung-agent` via a test-only stdio adapter, reads `report_findings` from the child's journal and sees the same finding after a normal `chat --continue` without a second invocation. The model replies are scripted. This does not establish judgment quality, independent authority checks, queue delivery, concurrent turns or recovery from an interrupted submission. `LUNG_NO_PYTHON=1` removes one built-in tool, not every capability of a profile. Next bind report-only work to an authorized sender, revision and reply destination through the real inbox and test lost acknowledgments before fan-out. Do not relax the commit requirement for code.

Use the [Prospecta roadmap at `13d0471`](https://github.com/witt3rd/prospecta/blob/13d0471c9f251234ff1ef81a4fbbd2458db31699/docs/roadmap.md) as a reproducible input, not a second backlog. This scenario tests delegation, not the completion of P01. Use isolated fixtures, read-only repository access and authorized resources. No production credentials, live memories, service changes, code writes, landing or deployment. Workflow state belongs in the isolated Lung test environment.

1. In an ordinary conversation, ask the Captain to begin the roadmap with a read-only investigation. Do not pre-enter goals, initiatives or tasks. Observe the inferred dependency order and retained constraints.
2. Have the Captain dispatch four independent investigations: trace mutation callers; audit Lean proof obligations; examine PostgreSQL, rollback and target-bank effects; assess consumer compatibility and preservation of ongoing ingestion. Four is a scenario size, not a platform limit.
3. Continue the primary conversation. Inspect progress and steer one investigator. Interrupt the coordinator while work is in flight, resume and check ownership and delivered results against the durable record. A read-only worker must not obtain write authority by delegation.
4. Collect the four outcomes, distinguish evidence from inference and expose disagreement or missing evidence. Return a recommendation with source locators, the next permitted action and any decision reserved for the owner. Stop at the read-only boundary.

Compare with the current interaction: manual setup steps, time to first useful result, foreground responsiveness, interventions, duplicate work, recovery fidelity and cost per accepted finding. Retain the tested revision and observations. A dashboard, a proof or a completed worker alone does not establish the experience. If blocked, report the first reproducible failure rather than claiming parity.
