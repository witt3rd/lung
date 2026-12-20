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

Start with [one core](../decisions/0006-one-core.md), [ports](../decisions/0007-system-proof-architecture.md), [delegation](../../spec/LungSpec/Delegation.lean), [capacity](../../spec/LungSpec/Capacity.lean), [memory operations](../memory-operations.md) and [acceptance](../../spec/LungSpec/InlineAcceptance.lean). These are investigation points, not claims of end-to-end support. Reuse Lean and VBM components before adding product-specific behavior. Put decisions in executable Lean; exercise the actual port implementations.

### Compose behavior, not separate products

| Capability | Operations to account for, not a prescribed API |
|---|---|
| Lifecycle | Spawn or attach, assign, suspend, resume, cancel, retire |
| Communication | Send, request, publish, subscribe, hand off, escalate |
| Coordination | Claim, release, declare dependencies, await, collect, checkpoint, steer, replace |
| Verification | Inspect, challenge, verify, accept, reject, integrate |
| Knowledge | Recall, retain, cite and share within scope; interpretation and reflection stay with the agent |

A Captain can start with parallel investigations, collect competing explanations, run a paired implementation or a pipeline, and finish with independent challenges. Other compositions include a dependency graph, a shared claim pool, a hierarchy of team leads and continuous stewardship. Changing the topology must not duplicate claims, reset allowances, invalidate reviewer independence or lose outstanding work. Demonstrate a non-code assignment too: a literature comparison needs citations, not a branch or a commit.

## Implementation order

**Step 1, partial:** [one shell request](../../pool/README.md#ask-a-worker-for-a-text-reply) reached an already-polling ordinary worker on disposable PostgreSQL. It returned a revision-bound text answer and woke the requesting inbox with a scripted model. No manual worker invocation, commit or separate supervisor. The fixture used an enrolled task and trusted queue client. Next deliver the wake into the originating conversation without manual polling. An investigation is an example, not a separate lifecycle. The [project execution contract](#project-execution-contract) is a prerequisite for paid delegation and multi-Captain fan-out. The [first field test](first-contact.md) records the original gap. Use the read-only Prospecta scenario to guide development from the start; run the full pilot at step 7. The capacity audit in step 2 can proceed alongside step 1. L10 applies throughout.

| Step | Work | Evidence required to advance |
|---|---|---|
| 1 | Complete single-specialist, report-only delegation (L01–L06, L09) | Through Lung's real inbox in isolation, an authorized specialist returns a revision-bound finding to the originating conversation without a commit. A lost acknowledgment and restart do not duplicate the assignment. Code delivery still requires a candidate. |
| 2 | Audit capacity and allowance enforcement (L01, L10–L11) | Trace each LAN and elastic launch path, including stewards, retries and nested work, from request to physical start, metering and release. Identify where launches can proceed on a capacity read without an enforceable reservation. |
| 3 | Enforce shared admission and reservation (L02, L10–L11) | Each path requires a current grant covering applicable compute, provider and funding constraints before launch. Missing or stale authority prevents the effect. Reconcile partial reservations. |
| 4 | Race two independent Captains (L10–L11) | Exercise the last-slot and last-allowance races below with Pi and Agy clients. Count actual starts and charges. Also demonstrate simultaneous progress when both requests fit. |
| 5 | Demonstrate fair sharing and recovery (L07, L09–L11) | Complete the fairness, isolation and interruption exercises below. Verify that stewards still progress, new windows confer no entitlement and an uncertain remote effect cannot free a reservation prematurely. |
| 6 | Expand to multi-specialist fan-out (L04–L09) | Only after steps 1–5 pass, dispatch independent specialists concurrently in isolation. Continue chatting, steer one worker, and collect results without crossing conversation or authority boundaries. |
| 7 | Run the Prospecta reference engagement (L13) | Complete the four-investigator scenario below from one ordinary request. Retain the observations, disagreements and next permitted action. Stop at the read-only boundary. |
| 8 | Expand to simultaneous real engagements (L08, L11–L12) | With separate owner authorization, run independent engagements alongside structured factory work. Reconcile aggregate usage against recipient records and verify private result routing and continued factory acceptance guarantees. |

## Capability milestones

L01–L13 identify capabilities, not execution order. For each gap, identify the smallest missing behavior and show its effect through the user's actual surface. If an existing capability works, use it. If the problem is discoverability, improve the interaction rather than rebuilding the mechanism.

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

## Project execution contract

**Share compute, not project authority.** Every Captain instance is bound to an authenticated project. Every Lung specialist acting for that Captain uses **that project's budget, allowed models, provider routes, keys and credentials**, on LAN and cloud alike. This includes reviewers, validators, nested delegates, routing and judging calls, retries, fallback hops and resumed work. A specialist profile describes expertise and model requirements; it never supplies an independent spending account. Reusing a specialist identity across projects must not carry over a credential, route, private context or grant.

1. **Resolve from trusted state.** Bind the authenticated caller and session to a tenant, engagement and canonical project ID. An assignment's project must agree. Never infer authority from a repository name, prompt, working directory, model argument or ambient Pi/Agy login. A different project's work requires a separately authorized binding, even for the same owner. Preserve the original attribution for outstanding work after switching projects.
2. **Use the existing project provider profile.** Apply [decision 0072](../decisions/0072-per-project-provider-profile.md) through the [project provider registry](../../pool/sql/provider_config.sql) and [Lean profile](../../spec/LungSpec/ProviderProfile.lean). Resolve the requested class to an allowed model, reasoning settings, provider, endpoint, credential reference and corresponding allowance as one versioned decision. Hosts may decline; they cannot substitute their own defaults. Missing, stale, ambiguous or incompatible configuration means no launch. No legacy host fallback for engagements.
3. **Check both budgets.** A project must have its own authorized headroom. Its engagement, project, provider account, applicable ancestor and fleet limits must all permit the proposed exposure, in their respective units and periods. A shared parent balance is an additional ceiling, never permission to borrow another project's funds. Deduplicate identical constraints; record one actual charge attributed to the originating project and reflect it in every applicable limit without billing twice. No new money from another window or retry.
4. **Deliver only the selected authority.** A trusted launcher or broker resolves the project's credential reference just in time. Never put raw keys in a brief, tool arguments, journal, memory, queue, log or receipt. Keep inference credentials distinct from repository, deployment and publication rights. Reject a route change before use unless reauthorized, including its funding and disclosure rules. Reconcile any prior uncertain spend before switching. Recheck on resume and revoke temporary access on completion or withdrawal.
5. **Verify at the recipient.** Correlate the approved binding and policy revision with observed provider, model, account identity, reservation, usage and settlement. A correct environment variable or successful queue claim is not proof of correct routing. The owner's independent Pi and Agy inference, subscriptions and personal billing are **out of scope by design**. Govern the projects they orchestrate, not the clients. Never use a Captain's personal credentials as a fallback for project work.

**Acceptance exercise:** run two projects concurrently on one LAN host with the same specialist profile and deliberately different model IDs, provider endpoints, credential references and allowances. Use instrumented fake providers and synthetic identities. Repeat on elastic workers and after worker reuse. Check the account that actually received each request and the project charged. Exhaust project A with B and the fleet still funded; A must wait and B must progress. Reverse the projects. Then exhaust the shared parent with both projects funded. Try a missing key, a changed route, a revoked credential, a stale session, an unauthorized fallback and a nested delegation. Require zero calls on a disallowed route, no cross-project charge and no secret in recorded artifacts. A permitted same-project fallback must use its own authorized credential and allowance.

**Current evidence:** the [existing worker](../../impl/Lung/WorkMain.lean) consults project providers. [Worker broker checks](../../pool/README.md#worker-broker-exposure-and-deadline) carry fractional run exposure and bound expiry by the worker deadline. These are not proof of account ownership. The retired prototype used an explicitly invoked supervisor, not automatic fleet pickup. Its scripted rehearsal did not satisfy step 1.

## Shared fleet: many Captains, one resource policy (L10–L11)

**Required before concurrent fleet fan-out.** The owner can keep independent Pi, Agy and Lung conversations open, each with its own Captain, while stewards and other authorized workloads continue. Captains decide *what* to delegate. Lung decides *when and where* the fleet can run it. Connecting, reconnecting, forking a conversation or delegating to another Captain creates neither capacity nor spending authority. Keep chats responsive when work must wait.

- **Charge the undertaking, not the window.** Authenticate the caller and bind each request to its owner, engagement, applicable project/scope ancestors and funding pool. Track session, assignment and attempt separately for routing and audit. Children and retries inherit the applicable constraints. Two sessions on one engagement share its allocation; distinct engagements can still draw on the same parent. Do not give extra entitlement for opening more sessions.
- **Share LAN resources.** Account for running and reserved work on each eligible host, including non-Captain work. Match demand to available CPU, memory, accelerator and other declared resources, not interchangeable worker counts alone. Respect host headroom, heartbeat, drain and locality. Allow idle capacity to be borrowed. Under contention, give eligible peers a documented fair turn at subsequent releases; do not interrupt running work just because another Captain arrived. Show why an item cannot fit or is waiting. Expose starvation and distinguish it from ineligibility.
- **Scale cloud capacity against aggregate demand and aggregate authority.** A new Captain does not get a copy of the pool's instance ceiling, provider quota or spend allowance. Count pending starts as well as running instances. Enforce each applicable pool, provider, scope and engagement constraint in its own units and period. For a bounded allowance, settled charges plus outstanding commitments plus proposed exposure must fit within the owner's available grant after its reserve floor. Count model calls from LAN workers against shared provider allowances too. No implicit paid spillover from a busy LAN. A provider maximum is not permission to spend. Where exposure cannot be bounded, do not promise a hard ceiling or authorize a bounded-budget start on an estimate alone.
- **Reserve before starting.** A free-capacity read is advice, not a grant. At the last admission point coordinate competing schedulers through authoritative, fenced reservations for all applicable resources. Only a fully granted attempt may launch. Make retries idempotent and reconcile partial reservations. Cancellation, expired ownership or lost acknowledgment is not proof that a remote worker stopped or billing ended. Reconcile with the recipient before reusing capacity or retrying a consequential operation. Settle actual usage once, release only unused commitments, and retain uncertainty when evidence is missing.
- **Make the decision understandable.** Each Captain sees its own running, waiting and reserved work, the limiting constraint and next action. The owner sees aggregate capacity, pending starts, spend, commitments and attribution across engagements. Do not expose other conversations' private tasks or memories. Use owner-supplied policy, not hardcoded shares, budgets or new global defaults.

**Starting evidence at `c39223c7`, not proof of concurrent enforcement:** trace the [capacity projection](../../pool/sql/lung.sql) and [steward read](../../spec/LungSpec/StewardRun/Sql.lean), the [allowance ledger](../../spec/LungSpec/AllowanceLedger.lean) and [steward bindings](../../impl/Lung/Steward.lean), and [elastic dispatch](../../cloud/worker/src/index.ts). Follow both client paths through claim, physical start, metering and release. Reuse existing state and ports; do not add a separate scheduler per client. Distinguish Lung-managed work from independent client-side model calls that Lung cannot meter or control.

### Step 2: first admission observations (`b371408c`)

**Gate still open.** The observations below are reasons not to enable concurrent fan-out. Neither exercise used a live pool, a real cloud provider or a paid model.

- **LAN:** [ServeMain](../../impl/Lung/ServeMain.lean) reattaches running work, calls [DispatchTick](../../impl/Lung/DispatchTick.lean) and hands an accepted spec to `DispatchRunCli`. Host pressure and memory checks happen before launch. `lung.claim` fences one message, not a shared pool allocation. On disposable PG16 with plain pgmq, `pool/sql/lung.sql`, migration 0002 and one fresh fixed slot, two database sessions each read `available_slots=1` before claiming distinct IDs in parallel. Both claimed. The projection then reported `free_slots=1` (gross ceiling), `active_slots=2`, `available_slots=0`. This demonstrates two leases, **not** two physical LAN starts. Do not swap gross and net fields without checking where planning already subtracts work.
- **Elastic:** [dispatchReadyItems](../../cloud/worker/src/index.ts) limits a batch and addresses one container object per message. With `LUNG_MAX_INSTANCES=1`, call it twice with different ready IDs, keep the first fake container running, and count fake `container.start` calls through the real `LungWorkerContainer.fetch` handler. Observed two starts while each response reported `running_containers=1`. Repeating the same ID instead produced one start. Both controls held for direct reads and a simulated HTTP 406 followed by `lung_ready_queue`. This does not measure provider-side enforcement or billing. Include `/wake` as well as `/run` in the admission audit.
- **Allowance:** [StewardRun.Allowance](../../spec/LungSpec/StewardRun/Allowance.lean) distinguishes shadow logging from live compare-and-append. A successful ledger write for a steward wake is not yet evidence of a required, shared grant at every physical start. Next trace grant identity through retries, pending starts, active work and settlement. Refuse to count a dispatch response as measured utilization.

### Step 3: pool claim boundaries (partial)

[Fixed-host admission](../../pool/README.md#fixed-host-claim-admission-0059) covers competing sessions mapped to the same registered fixed host. [Shared project slots](../../pool/README.md#shared-project-slots-0060) constrain distinct projects on different logins under a common capped ancestor. See L24–L25 in [pool conformance](../../pool/conformance.sh). The Lean dispatcher defers refused pending IDs during one tick without losing held keys or landed prerequisites.

Neither guard closes the unscoped aggregate race above. Next establish authoritative scope attribution at submission and account for work outside tagged pool claims. Physical starts, resource and financial reservations, unknown-outcome reconciliation and sustained fairness remain open. Two database logins are not two authenticated Captain integrations. No rollout or fan-out authorization follows.

### Acceptance exercise: competing Captains

Use independent client processes, an isolated shared database and instrumented fake launch and billing recipients. Compare actual starts and charges with reservations, not just dashboard totals. These fixture quantities are not operating defaults.

1. **Last slot race:** Pi and Agy both observe one free slot. Race their grants with ordinary steward work. Observe exactly one eligible start; other work remains visible and queued. With capacity for two, demonstrate useful simultaneous execution. Test both directions of arrival, a draining host and a memory-heavy job that cannot fit.
2. **Fairness and isolation:** let one engagement keep submitting while another becomes ready. Show the newcomer makes progress under the declared sharing policy, idle resources are usable, and opening more sessions cannot increase a principal's share. Check result delivery to the right conversation after reconnect.
3. **Last allowance race:** with 100 units granted, 60 settled and 25 committed, two Captains each request 10. With no additional floor, exactly one may start. Repeat with spare money but one remaining cloud instance, with a LAN and cloud worker sharing a provider allowance, and with a LAN-only request when the LAN is full. No new window, retry or child resets the balance.
4. **Failure and recovery:** lose the acknowledgment after a provider starts work, restart the Captain and dispatcher, then replay and cancel. Check no duplicate start, premature release or double charge. Reconcile completion and show capacity becomes usable again. Withhold billing evidence and verify a visible hold, not invented headroom.

## First acceptance scenario: Prospecta P01

**First observation:** [L01 field test at `660a9a78`](first-contact.md) reached the chat boundary, not a specialist. Native chat did not expose the inbox pair in the tested configuration; steward research submission required a file. L13 remains open.

**Queue boundary:** [L22](../../pool/conformance.sh) checks that two finishes can produce one wake. Reconcile outstanding IDs against durable outcomes. The [ordinary worker exercise](../../scripts/test_cleanroom_db_bootstrap.sh) checks checkout access, write refusal, reply and inbox delivery. Neither establishes authenticated Pi/Agy delivery.

Use the [Prospecta roadmap at `13d0471`](https://github.com/witt3rd/prospecta/blob/13d0471c9f251234ff1ef81a4fbbd2458db31699/docs/roadmap.md) as a reproducible input, not a second backlog. This scenario tests delegation, not the completion of P01. Use isolated fixtures, read-only repository access and authorized resources. No production credentials, live memories, service changes, code writes, landing or deployment. Workflow state belongs in the isolated Lung test environment.

1. In an ordinary conversation, ask the Captain to begin the roadmap with a read-only investigation. Do not pre-enter goals, initiatives or tasks. Observe the inferred dependency order and retained constraints.
2. Have the Captain dispatch four independent investigations: trace mutation callers; audit Lean proof obligations; examine PostgreSQL, rollback and target-bank effects; assess consumer compatibility and preservation of ongoing ingestion. Four is a scenario size, not a platform limit.
3. Continue the primary conversation. Inspect progress and steer one investigator. Interrupt the coordinator while work is in flight, resume and check ownership and delivered results against the durable record. A read-only worker must not obtain write authority by delegation.
4. Collect the four outcomes, distinguish evidence from inference and expose disagreement or missing evidence. Return a recommendation with source locators, the next permitted action and any decision reserved for the owner. Stop at the read-only boundary.

Compare with the current interaction: manual setup steps, time to first useful result, foreground responsiveness, interventions, duplicate work, recovery fidelity and cost per accepted finding. Retain the tested revision and observations. A dashboard, a proof or a completed worker alone does not establish the experience. If blocked, report the first reproducible failure rather than claiming parity.
