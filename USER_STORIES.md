# Lung user stories and acceptance scorecard

**Start here for product work.** This is the working record of objectives, key results, epics, stories and acceptance evidence. The [reconciliation](docs/mission-reconciliation.md) preserves historical findings. The [roadmap](ROADMAP.md) describes engineering constraints and sequencing, not a second backlog.

[Acceptance scorecard](#acceptance-scorecard) · [Current delivery brief](#current-delivery-brief)

## Governing principle: value, not volume

Continue authorized work while its expected benefit justifies the next action's cost, risk and use of shared resources. Stop at acceptance or when no worthwhile path remains. A developer-chosen count, elapsed time or quantity of activity is neither success nor failure. Respect real capacity, provider terms and owner authority. Reserve Lung-imposed hard stops for containing demonstrated hazards such as runaway execution. Preserve work when constraints are temporary. [Limits contract](docs/limits.md#value-and-authority).

## Current delivery brief

**Owner review, not a dispatch order.** New features remain paused. The [story verdicts](#story-verdicts) below are the single current assessment. The [historical review](docs/mission-reconciliation.md#disposition-of-the-original-seven-corrections) explains earlier evidence, not a second backlog. No change to live plans until owner review.

**Recommended next outcome: stop at value (2.2.2).** An owner must be able to tell whether delegated work met the request. The [paired replay](docs/mission-reconciliation.md#stop-at-value-222) showed that a wrong result can be certified and a correct one can generate more work. That undermines trust (M1), autonomous stewardship (M2) and application improvement (M5). Carrying `done_when` to a worker does not itself establish that the result met it.

**Delivery no longer issues acceptance.** The [corrected replay](docs/mission-reconciliation.md#delivery-without-acceptance) preserved the gate link and left failed and absent cases open. **Bound assignments now carry the criterion:** [two different targets](docs/mission-reconciliation.md#bound-assignment-replay) reached the compiled worker with distinct instructions in isolation. **Legacy empty plans:** the steward and migration 0079 keep an unmet checklist or draft item from closing the initiative. With 0078 alone, the same compiled steward still saw the RPC close the unmet case. Apply 0079 before relying on the fix. A delayed pass can still close a revised checklist. The verifier must identify the criterion revision actually checked; the current mark contract does not require that fact. Preserve the original finish line: carry the criterion to the worker, accept only matching evidence, keep unmet work visible and commission no extra plan after acceptance. No generic acceptance engine, new planner or live dispatch.

The [outcome-relative progress handoff](docs/outcome-progress-handoff.md) connects this example to execution, recovery and acceptance. It does not expand this pass or authorize a standalone progress gate.

**Why not deepen the other tracks now?** The first 3.4.1 checkout repair passed in isolation; this does not authorize historical deletion. One installed 2.1.3 agent passed the chat-format replay, not every transport. M3 still lacks a full worker-image demonstration. For M4/M5 the [shared memory contract](docs/memory-wire.md) now defines joint obligations with Prospecta and Beings; preserve the holds, coordinate with the other owners and do not duplicate that work. Reconsider these alongside all other unmet stories after the next result, not as an automatic sequence.

Other gaps retain their original acceptance criteria. **Owner decisions:** confirm the priorities and later scope, particularly automatic learning versus shadow evaluation, automatic reflection versus intentional saving, and which application journeys must precede adoption. The operator must establish migration and customization history before any downstream upgrade. No deferral, deployment or permission change is implicit.

> **[Mission](MISSION.md): To let people and organizations delegate real, consequential work to autonomous agents they can trust - and verify what happened.**

The test is whether a person can entrust an outcome to Lung, get on with something else, and later tell what changed, why, at what cost and what remains uncertain. A developer asking a question, a steward pursuing an objective and a person returning to a continuing relationship should not need three different systems. Nor should asking a question require setting up a software factory.

## How to assess a story

Start with the user's alternative today. Could they do it directly, use an existing Lung path, or do nothing? Count coordination, waiting, maintenance, risk and owner attention as costs alongside inference. A mechanism earns its keep by improving a named outcome or preserving a necessary constraint. A cheap implementation that loses authority or evidence is not a saving. A proved implementation of a capability nobody needs is still a cost.

**Objective** names the benefit. **Key result** sets a target in a named setting. **KPI** says how to measure it. **Epic** groups related outcomes. Each numbered **story** below has a beneficiary, a result, an observable stop and a comparison with current evidence. IDs are local cross-references, not database keys. Epic and story are Lung's project vocabulary, not a requirement on other projects. If approved, use existing goals, key results, initiatives and deliverables. Do not add tables for this vocabulary.

Evidence labels: **Observed** means a named run or recipient was reported; **isolated** means fixtures or a controlled deployment; **source** means a path or proof was inspected, not that the path ran; **open** means evidence is missing, not necessarily code. A proposal in `docs/decisions` is evidence of intent, not a mandate to implement every mechanism. A reported finding is not an independently established conclusion. A passing retry does not erase a failure.

**Stop rule:** fix the example and its success evidence before starting. Try the existing path. Change only what the example cannot do without. Stop at the first demonstrated success or documented blocker. Do not broaden the example, count a precursor as the result, or turn an interesting follow-up into an assignment. A failed attempt remains in the denominator. Record limitations separately from release prerequisites. The cases below are proposed acceptance examples, not a request for a new test suite.

## Acceptance scorecard

Five questions organize the review: can I trust the work (M1), direct it (M2), operate Lung independently (M3), carry experience forward (M4), and build and run my own application without rebuilding the infrastructure (M5)? The last is a first-class objective, not a fifth system. The technical commitments apply across all five. The [historical database snapshot](docs/mission-reconciliation.md#scope-and-history) still describes four mission goals. The read-only check for this review found no active initiative.

| Objective | Key result for the first useful demonstration | KPI and evidence source | Baseline and qualification |
|---|---|---|---|
| M1. Trust consequential work | KR1.1 One authorized job reaches the intended recipient within its grant; the paired out-of-scope job has no effect. | Jobs with matching recipient evidence, authority and reconciled charge / attempted jobs; count unauthorized effects separately. Compare queue, recipient and meter. | Restricted local case demonstrated. No production ceiling established. |
| M1 | KR1.2 One lost acknowledgment resolves without a second effect; one required rejection prevents publication. | Duplicate effects, unresolved effects, rejected candidates published. Target zero for the named cases, not a fleet-wide guarantee. | Separate controls exist. Automatic resolution not established. |
| M1 | KR1.3 Feedback removes one avoidable escalation without losing a mandatory one. | Compare decisions on the same labelled cases before and after feedback. Count avoidable asks and missed mandatory asks separately. | Paired synthetic replay passed (1.3.2); a reduction in live owner interruptions is unmeasured. |
| M2. Direct people and agents without managing infrastructure | KR2.1 One question and one edit return to the originating conversation through shared workers. | Completed journeys / requests, manual interventions, time to first useful result, attributable cost. Use session, queue and recipient, not dispatch count. | Two findings and one landed edit in six attempts; separate wake failures and the repair are recorded under 2.2.3. |
| M2 | KR2.2 One bounded goal reaches acceptance and stops without manual queue management. | Accepted deliverables / agreed deliverables; unplanned owner interventions and extra tasks after completion, target zero in the example. | Paired replay: one unnecessary plan on success; the failed control also received a verified mark. |
| M2 | KR2.3 One operator can explain a busy worker, a blocked request and the project bill from the console. | Three answers reconciled with source records; count unmatched starts, outcomes and charges. | Fleet Health reconciled four priced and two unpriced assignments. This is neither a settled bill nor a complete activity census. |
| M3. Deploy and operate Lung independently | KR3.1 A new operator runs one job from public inputs without a host checkout. KR3.2 A second operator installs a verified release and restores a compatible prior version. | Successful clean reproductions / attempts, undocumented steps, time to first result and recovery. Compare manifest, actual process and recipient. | Container agent smoke only; full worker and signed recovery run not established. |
| M4. Preserve continuity and improve with experience | KR4.1 One resumed conversation uses the permitted corrected source, never another identity's private context. | Correct revisions cited / expected revisions, unauthorized disclosures, missing turns. Compare provider records, journal and next request. | Individual boundaries exercised; joined journey open. |
| M4 | KR4.2 One later task benefits from a retained lesson; a revoked lesson does not guide it. | Compare matched later tasks with and without the lesson. Count repeated errors, irrelevant injections and revoked uses, not notes stored. | An explicit note changed a scripted later action in isolation. Automatic learning and exclusion of withdrawn material are not established. |
| M5. Build and operate applications | KR5.1 A new application delivers a useful domain interaction on an unmodified release. | Time from clean start to first useful result, required manual steps and upstream edits. | Two existing consumers, no clean-start measurement. |
| M5 | KR5.2 An app inherits agent execution and one recurring responsibility without implementing a parallel runtime. | For each journey, identify which shared responsibilities the app reimplements, and why. Compare actual execution, permissions and charges. | Shared UI imports do not establish runtime reuse. |
| M5 | KR5.3 Two independent applications expose the same released capability through different domain experiences without app-specific branches in Lung. | Count independent consumers with an observed result on the same release, not package downloads. | Two source integrations at different pins; common-release behavior open. |
| M5 | KR5.4 An owner-directed improvement reaches an application user. | Accepted improvements / commissioned improvements, manual engineering interventions and observed change in the app's own outcome measure. | A delegated repository edit is not a deployed product improvement. |
| M5 | KR5.5 A consumer inherits a release improvement without losing state or local behavior. | Upgrade effort, local patches reapplied, failed compatibility cases, downtime and lost records. | [Vendor comparison](docs/mission-reconciliation.md#downstream-evidence-before-deciding-what-belongs-upstream) shows drift in one consumer; no upgrade run. |

For ongoing use, define the observation window and eligible population **before** claiming a rate. Keep blocked, unknown and unpriced results visible. For time, separate queue, setup, inference, verification and notification. For cost, distinguish measured, estimated, held and settled. No invented percentage targets or blended success score. A single successful example establishes feasibility, not reliability.

## Story verdicts

**Assessment at `fb5968b7`** against the existing `done_when` text below. Evidence starts at `4dcdc41d` and includes the later revisions cited here. This is a retrospective by a contributor familiar with the implementation, not independent discovery or self-certification. Downstream Captain reports and separate recipient checks are identified where available. No fresh external audit, beneficiary interviews, deployment census or new runtime experiments were conducted for this consolidation.

**Satisfied** means the named case worked in the indicated setting, not every deployment. **Partial** means a subset worked; **Missing** means the required behavior is absent on the inspected path; **Unverified** means the evidence does not decide it. **Deferred** requires an explicit owner decision. A recommendation to wait is not that decision. Each ID counts once. The engineering rows are separate from product stories.

| Objective | Satisfied | Partial | Missing | Unverified | Deferred | Total |
|---|---:|---:|---:|---:|---:|---:|
| M1 Trust | 4 | 4 | 0 | 2 | 0 | 10 |
| M2 Direction | 3 | 6 | 2 | 1 | 0 | 12 |
| M3 Operation | 0 | 4 | 0 | 2 | 0 | 6 |
| M4 Continuity | 0 | 3 | 1 | 2 | 0 | 6 |
| M5 Applications | 0 | 2 | 0 | 4 | 0 | 6 |
| Product | 7 | 19 | 3 | 11 | 0 | 40 |
| Engineering (3.3) | 2 | 0 | 0 | 1 | 0 | 3 |
| **All** | **9** | **19** | **3** | **12** | **0** | **43** |

These counts measure **acceptance evidence**, not percentage complete. **Product KPIs** concern actual beneficiaries over an agreed period; the first demonstrations above are not adoption or reliability estimates. **Engineering health** includes runtime footprint, gate latency and cleanup failures, not evidence of user benefit by itself. Population, window, acceptable thresholds and accountable owner for ongoing KPIs still need agreement. Until then report only the named cases.

| Story | Verdict | Decisive evidence and disposition |
|---|---|---|
| 1.1.1 | Satisfied | Isolated restricted job and foreign denial (`b95dae01`). Keep; not a LAN qualification. |
| 1.1.2 | Satisfied | Isolated reservation race, settlement and retained hold (`665711f4`, `0077f835`). Keep. Do not claim provider enforcement. |
| 1.1.3 | Unverified | [Assignment withdrawal](docs/mission-reconciliation.md#identity-adapter-disposition-5f10ff69) changed a directory result, not a demonstrated tool decision. Retain separate authorization checks. |
| 1.1.4 | Partial | Read-only checkout exercised (`1eba8231`). Keep jail controls; paired secret exclusion on the intended deployment is unconfirmed. |
| 1.2.1 | Partial | `82aae7d1` supplies the inline path; `25ae401` used exemption. Keep the gate. Exact-base approval and rejection on the same target remain unconfirmed here. |
| 1.2.2 | Partial | `0077f835` observed a commit after report loss. Keep interrupted-call protection; fixture reconciliation is not an autonomous retry decision. |
| 1.2.3 | Unverified | Revision metadata (`cb6b1ab0`) is not a selective reopening demonstration. Require the dependent and unrelated cases together. |
| 1.2.4 | Satisfied | Live Fleet Health changed after the `d7a100ae` rollout; browser and independent SQL agreed. Keep recipient observation distinct from a commit. |
| 1.3.1 | Partial | `test_steward_host_roll.sh` exercised escalation with a fake executor. Keep mandatory limits; a paired live explanation is unconfirmed. |
| 1.3.2 | Satisfied | [Isolated labelled replay](docs/mission-reconciliation.md#learned-autonomy-replay), including wrong-decision rejection (`9fdcf3d8`). Keep shadow evaluation; no automatic grants. |
| 2.1.1 | Satisfied | Downstream Captain reported automatic return (`ask-prospecta-c35aa1`). Keep ordinary reporting; no reconnect claim. |
| 2.1.2 | Satisfied | Downstream Captain compared `25ae401` with the two-file request. Keep ordinary publication. |
| 2.1.3 | Partial | **Failed on `cf067c48`**, passed 13 chat-format request captures on one installed `695b3fef` agent. Responses and recovery remain unverified in that replay. |
| 2.2.1 | Satisfied | [Four-item isolated replay](docs/mission-reconciliation.md#planning-learning-and-memory) passed after `4433bf98`. Keep scheduling; no wholesale validator import. |
| 2.2.2 | Missing | [Delivery no longer overwrites evidence](docs/mission-reconciliation.md#delivery-without-acceptance). With 0079, empty plans leave open checklists active. The steward still cannot establish which criterion was assessed or distinguish a stale pass. |
| 2.2.3 | Partial | `81e3fc9b`, `cf067c48` address misrouting. Keep real inboxes; missing-active-plan handling was not exercised in the same replay. |
| 2.2.4 | Partial | `test_steward_red_main.sh` exercised repair and duplicate delivery. Confirm preserved failure context and terminal escalation before claiming the whole case. |
| 2.3.1 | Unverified | Single-worker outcomes do not demonstrate steering and synthesis. No team runtime justified by this evidence. |
| 2.3.2 | Partial | Fixed-host and shared-scope admission (`0059`, `0060`) exist. Contended progress, privacy and no paid spillover together remain open. |
| 2.3.3 | Missing | Pi clears its in-memory pending map on shutdown. Durable lookup exists; automatic reattachment is missing. Reuse the existing result ID. |
| 2.4.1 | Partial | `d7a100ae` corrected the live health subtotal and wake population. Job-level UI-to-recipient trace and settlement remain separate. |
| 2.4.2 | Partial | Isolated drain plus four-host installed parity at `cf067c48`. No combined interrupted-job rollout observation. Retain rollback material. |
| 3.1.1 | Partial | `4dcdc41d` ran the agent, not a worker job. Correct the historical closure before qualifying deployment. |
| 3.1.2 | Partial | Signed `v0.2.0` exists. No clean compatible restore of the current path observed. Preserve prior releases. |
| 3.1.3 | Unverified | Local profile and symlink setup is not independent installation. Require a clean operator journey. |
| 3.2.1 | Partial | ACP and interrupted provider controls (`00461229`, `f2b4fdf5`) are separate. Keep ports; no joined external client replay. |
| 3.2.2 | Unverified | Gateway checks exist; no paired permit/deny result at both boundaries on the intended deployment. Keep actor scope. |
| 3.4.1 | Partial | [Interrupted checkout replay](docs/mission-reconciliation.md#resource-retirement-341) failed on the installed worker and passed on the corrected build. Dirty removal failed visibly and remained recoverable. `bff96786` and `78309307` concern separate PostgreSQL fixtures. |
| 3.3.1 | Satisfied | `c19b9b24` and `851fa65d`: one runner action, compiled CLI and one observed invocation for plain, JSON and error results. Keep this bounded claim only. |
| 3.3.2 | Unverified | Component extraction is not a paired resident-memory measurement. No general rewrite. |
| 3.3.3 | Satisfied | Consumer `b2d6da9` replayed the Markdown selection; changing the area map itself ran the full gate. Keep explicit dependencies. |
| 4.1.1 | Partial | `cb6b1ab0` and recovery fixtures cover revisions, not a resumed, identity-scoped conversation. Preserve historical context. |
| 4.1.2 | Unverified | Durable wake replay (`b7aef5de`) does not demonstrate per-round archival exactly once. Keep the existing journal. |
| 4.1.3 | Unverified | Presence adapters and `0055` do not demonstrate one due event reaching the right conversation. Do not activate channels. |
| 4.2.1 | Partial | [Memory replay](docs/mission-reconciliation.md#memory-selection) delivered the useful note but failed to exclude in-scope distractors. Keep the existing Lean selection logic. |
| 4.2.2 | Missing | The examined automatic path writes run artifacts, not a formulated lesson. Keep explicit saving, not a claim of automatic reflection. |
| 4.2.3 | Partial | `test_core_recover.sh` exercised unavailable recall and unretained notes. No complete operator recovery and privacy demonstration. |
| 5.1.1 | Unverified | Two existing consumers are not a clean start on a released pin. No generator implied. |
| 5.2.1 | Unverified | A repository scout is not an app specialist using an authorized domain tool. Require the application recipient. |
| 5.3.1 | Partial | [Two source traces](docs/mission-reconciliation.md#downstream-evidence-before-deciding-what-belongs-upstream) share a decision contract. No common-release delivery observed. Keep shared components. |
| 5.4.1 | Unverified | Steward wakes are not evidence of a recurring business responsibility. Do not build a second scheduler. |
| 5.5.1 | Partial | An owner-directed edit landed and was inspected. No measured application-user improvement followed in this evidence. |
| 5.6.1 | Unverified | One exact vendor match and one drifted tree. Preserve local changes; no upgrade or data continuity demonstrated. |

## M1. Trustworthy autonomous execution

### Epic 1.1. Give a worker just enough authority (K, M, E)

- **1.1.1 Restricted job.** As a project operator I can let a worker complete my task without administering the database or exposing another project. **Done when** the enrolled login claims, executes and reports one job, the recipient observes the result and an unrelated delivery stays untouched. **Isolated:** `b95dae01`, [cleanroom](scripts/test_cleanroom_db_bootstrap.sh). The project and policy were seeded. Not proof of automatic enrollment, every client path or signed deployment.
- **1.1.2 Money.** As the payer I can authorize a maximum exposure and distinguish a charge from a hold. **Done when** competing jobs cannot reserve the same funds, a completed job is charged once, and an interrupted job retains its hold until independently metered. **Isolated:** `665711f4`, `0077f835`. A ledger reservation is not a provider-enforced ceiling. Serial mock request order cannot attribute concurrent production use. Keep that distinction; do not build another ledger.
- **1.1.3 Consent.** As an owner I can withdraw a previously granted action. **Done when** the same caller succeeds before withdrawal and is refused afterward, with another authorized caller unaffected. **Open:** distinguish authentication, project association, scope, credential delivery and consent. Trace the actual gateway or worker action before deciding whether `GrantNarrowing` or another policy is needed. No new identity provider for this case.
- **1.1.4 Safe execution.** As a repository owner I can give a worker the tools it needs without giving the guest publication credentials or unrelated secrets. **Done when** an allowed tool reads the intended workspace and a paired guest cannot read a planted supervisor-only value. **Source:** task launcher, `lung-protected`, guest and jail controls. Check the actual deployment path, not just a host fixture. A read-only report must not need a commit or a publication assessor.

### Epic 1.2. Accept results and recover truthfully (A, B, N, O)

- **1.2.1 Publication.** As the owner I can require independent acceptance of the exact candidate or explicitly permit ordinary landing. **Done when** rejection blocks the candidate, approval permits only that candidate on the authorized base, and an ordinary exempt change still passes normal gates. **Source/observed:** inline gate `82aae7d1`; ordinary downstream edit `25ae401` after `f3d5094e`. The latter does not test independent approval. Compare file-profile and database delivery semantics; absence of policy is not permission. Remove residual coordinator machinery only after tracing its consumers.
- **1.2.2 Interrupted action.** As a returning operator I can resume without repeating publication. **Done when** a before-effect interruption permits legitimate completion and an after-effect retry finds the existing recipient commit without reissuing it. **Partial:** `0077f835` withheld the report; the queue blocked while the commit existed. Reconciliation by a fixture is not the agent making the retry decision. Unknown is not failure or permission to repeat.
- **1.2.3 Evidence and corrections.** As a reviewer I can see what justified a decision and which conclusion needs review after a correction. **Done when** changing one cited source reopens the dependent justification while an unrelated one stands. **Open:** source revision and journal evidence help; copying one report twice is not independent corroboration. No general provenance service presumed.
- **1.2.4 Delivery.** As a customer I can distinguish a landed change from a working result. **Done when** I can observe the requested behavior at one target and distinguish it from an undeployed commit. **Partial:** the downstream Captain inspected the actual two-file documentation change. A software rollout needs its own recipient observation; no inference from a green lander.

### Epic 1.3. Learn when to act and when to ask (I-09)

- **1.3.1 Consequence.** As the accountable owner I can see why an action was delegated, taken or escalated. **Done when** one routine action proceeds and one materially consequential action waits for the right authority, with the reasons recoverable. Silence is not consent. **Partial:** decisions, asks and outcome recording exist; the proposed [impact design](docs/decisions/0081-consequence-gated-autonomy.md) is not proof of universal enforcement.
- **1.3.2 Learning.** As that owner I do not repeatedly answer equivalent low-risk questions. **Done when** replaying a labelled example after authorized feedback changes the next eligible decision, a harmful result reduces autonomy, and fixed prohibitions remain fixed. **Isolated:** [the replay](docs/mission-reconciliation.md#learned-autonomy-replay) changed the next eligible route and preserved mandatory review. No evidence yet of a production decision consuming learned state.

## M2. Conversational delegation and sustained stewardship

### Epic 2.1. Ask one worker and keep talking (J)

- **2.1.1 Background question.** As a Captain I can ask about an enrolled repository and continue the conversation. **Done when** an existing worker examines the repository, another exchange is possible while it runs, and a cited, revision-bound answer or explicit failure returns automatically to the originating session without manual provisioning, polling or a commit. Require a successful answer to claim usability. **Observed:** `ask-prospecta-f817cf` and downstream `ask-prospecta-c35aa1`, revision `0e3f48f`; `fa627f` and `92bc75` were earlier failures. The Captain reported success. No independent transcript timing check. The Pi extension polls `pool/task --result`; the operator did not. Pending state is in memory, so reconnect is not established. Do not rebuild the ordinary report path (`1eba8231`, `ac0b22d4`).
- **2.1.2 Bounded edit.** As a Captain I can commission a change with a concrete acceptance condition and check what actually landed. **Done when** the intended files and no others change, the result returns and I independently compare it with the request. **Observed:** `prospecta-move-architecture-from-mission-md-to-a3c2ee` → `25ae401`. First attempt `4bceab` was refused. The client tool does not itself prove goal attribution or ledger settlement. Keep question and publication distinct, with one execution path.
- **2.1.3 Keep visual evidence available.** As someone asking about a photograph, I want the agent to retain it while gathering evidence. **Done when** captured requests from the installed binary show the current synthetic image survives escape-heavy tool output, internal failure and context elision. The excerpt fits after encoding and the full result remains retrievable. Verify both request formats (including Responses `input_image`) and recovery. A genuine new turn excludes the old image unless explicitly retrieved; any historical marker says the pixels are no longer present. **Partial:** the original incident was reconstructed. A separate isolated replay on one installed agent (SHA-256 `bd1a4c010f850b157ab503e44cc73e58834a5525d5c5c4d68a0d78c980fcf10f`, matching the `cf067c48` rollout manifest) captured both outgoing requests. Combined the JPEG fixture and escape-heavy case from `scripts/test_multimodal_image.sh` at `6beb8b60`: fresh chat, window 4000, Python printed 2500 double quotes. Request one had one image with identical decoded bytes. Request two retained its text label but had zero images, tool content `[no result]` and a synthetic `[LungSpec.FailureKind.oversized]` user message. No new user turn intervened. That run stopped at the mismatch. On one host, the installed replacement `695b3fef` (SHA-256 `aaa4ca20998dccbbe4f84a103d168519228e2e3326f6279a615b7d41adee226e`) preserved the expected bytes in all 13 chat-format requests, including elision and a synthetic failure. The stored envelope fit exactly 3,000 bytes, recall returned all 2,500 quotes, and the next turn carried only the replacement image. This does not cover Responses, crash recovery, historical marker wording or other installations.

### Epic 2.2. Run a project without feeding its queue (C, I-06–08, I-24–25)

- **2.2.1 Plan for a result.** As a steward I can choose an unmet deliverable, identify dependencies and avoid conflicting parallel work. **Done when** two independent slices can run together, a conflicting slice waits, and integration follows prerequisites on one actual plan. **Isolated:** the [four-item replay](docs/mission-reconciliation.md#planning-learning-and-memory) exposed early submission across wakes. Repeating it with the corrected snapshot reader passed both submission and claim order. The test supplied a plan, not a model-generated decomposition. It does not establish optimal scheduling.
- **2.2.2 Stop at value.** As an owner I can leave one objective with the steward and return to a result, a specific blocker or a decision only I can make. **Done when** the accepted deliverable closes with evidence and a further wake queues nothing unnecessary. **Missing on the tested path:** a pre-existing gate pass survived both wakes without more planning. Failed and absent cases stayed open but each commissioned a plan. The bound worker now receives the tested criteria, but a gate pass still does not identify which requirement revision it assessed. `WaveProgressGate` counts declared paths and prior plans, not acceptance.
  - **Within the same story, before the work finishes:** As the person delegating, I can tell what moved my outcome forward, what is still unknown and why another attempt is justified. I can leave the agent working without paying for it to rediscover the same evidence after interruption. **Acceptance extension (not assessed in the historical counts):** replay productive work and busy repetition with equal activity, then interrupt and resume. Preserve the criterion and evidence, reconcile effects before retry, protect legitimate waits and changed reads, and stop at independently confirmed acceptance or a specific blocker. Compare total cost, elapsed time and owner intervention at equivalent outcome quality. [Design, controls and failure cases](docs/outcome-progress-handoff.md#acceptance-replay).
- **2.2.3 Recover without erasing history.** As a steward I can process a new outcome despite historical plan formats. **Done when** a Captain's reply does not start a different project's plan import, a genuine steward wake advances the right work once, and a genuinely missing active plan is still reported. **Partial:** the [wake trace](docs/mission-reconciliation.md#why-four-replies-produced-four-steward-failures) identified a routing error, not a stale Prospecta plan. The supervisor guard and client fix passed isolated controls; do not discard historical outcomes.
- **2.2.4 Self-healing.** As an operator I can leave a recoverable failure to the factory. **Done when** one known mechanical fault is repaired once, prior failure evidence reaches the retry, and a repeated unresolved fault stops with an actionable explanation. **Partial:** existing blocked digest, red-main, retry and host controls. Identify overlap with `Incident`, `TriageWake` and investigation logic before extending them.

  - **Value of continuing (design extension, not a new verdict):** As a delegator I can authorize useful work without guessing how many calls it will take. **Done when** a long productive run continues, a short unproductive one reorients or stops with evidence, and neither consumes an unrelated party's allowance. A real shared constraint identifies its scope, affected work and resumption condition. Show the same behavior for a conversation and a background assignment, including incomplete evidence and a lost acknowledgment. See [paired controls](docs/outcome-progress-handoff.md#value-of-the-next-action).

### Epic 2.3. Coordinate specialists on shared resources (J, E)

- **2.3.1 Team.** As a Captain I can request two independent perspectives, redirect one specialist and receive a synthesis that preserves disagreement. **Done when** one isolated undertaking shows separate assignments and sources, live steering and one synthesis. **Open:** an inbox answer is not team coordination. Profiles supply expertise; identities supply continuity. A team, pipeline or hierarchy is a composition, not a new runtime.
- **2.3.2 Shared fleet.** As two Captains and a steward we can progress concurrently without multiplying slots or funds. **Done when** contention for the last slot admits one start, the waiting party progresses after release, results remain private and LAN-only work never spills into paid capacity. **Partial:** migrations 0059–0060 and pool claims. Not evidence of sustained fairness or elastic operation. Personal interactive inference sits outside delegated project spending.
- **2.3.3 Continuity and clients.** As a Captain I can reconnect and recover my outstanding assignment. **Done when** one disconnect across delivery yields one answer in the right conversation and no second assignment. **Open:** compare durable pool outcome with `.pi/extensions/lung-delegate.ts` pending map and shutdown behavior. Agy and native chat require separate demonstrations. The [original eight outcomes and read-only reference engagement](docs/composable-engagements/ROADMAP.md) remain acceptance context, not additional projects.

### Epic 2.4. See and steer operations (E, I-01, I-05, I-14)

- **2.4.1 Oversight.** As an operator I can see queued, running, blocked and landed work, causal history, owner decisions, model usage and cost. **Done when** one dashboard job matches its queue and recipient records and a failed follow-up wake is distinguishable from a failed assignment. **Partial:** the original dashboard mixed failed wakes with assignments. [Fleet Health now distinguishes them](docs/mission-reconciliation.md#disposition-of-the-original-seven-corrections); verify individual job visibility and settlement separately. A direct `scripts/task` run is not evidence of pool accounting.
- **2.4.2 Intervention.** As an operator I can drain a host or stop a job without losing accountability. **Done when** no new job starts on the drained host, the held job finishes or records uncertainty, and service resumes on the intended binary. **Partial:** the failed rollout was corrected at `cf067c48`. Installed parity and isolated drain controls are separate observations, not one interrupted-job recovery.

## M3. Independent deployment and operation

### Epic 3.1. Package, install and upgrade (L, I, F, I-15)

- **3.1.1 Portable worker.** As an operator I can run an isolated assignment from a clean public build without a host checkout. **Done when** the built image starts its worker path, runs one assignment and returns a typed outcome to an independent observer. **Partial, despite database closure:** `4dcdc41d` repaired the Dockerfile. The observed container ran `lung-agent` directly with a loopback mock and matched text. It did not exercise the worker entrypoint, queue, checkout or reporting. `--help` previously attempted a provider call and got 401. Check installed tools, including the task launcher, before claiming worker portability. No new cloud deployment necessary.
- **3.1.2 Release and recovery.** As an adopter I can verify, install and back out a compatible release. **Done when** an independent clean installation verifies the signed pin, runs the agreed case and restores a compatible prior version without losing outstanding evidence. **Partial:** `v0.2.0` predates these changes. Image availability is not reproducibility. Check actual tool hashes, dependencies, migration order and schema compatibility before rollout. No moving tags.
- **3.1.3 Operator setup.** As an independent operator I can configure the services required by my chosen deployment without access to the original fleet. **Done when** a clean operator environment starts Lung and completes one request using documented settings alone. **Partial:** a global symlink on one operator's machine is not community installation evidence. The application's first useful domain result belongs to 5.1.

### Epic 3.2. Operate client and channel connections (I-20, I-22, I-26)

- **3.2.1 Embedded agent.** As a client developer I can stream a turn, invoke an allowed tool and distinguish completion from interruption. **Done when** one external client observes consistent messages and effects across a normal and interrupted turn. **Partial:** ACP, NDJSON, MCP, gateway and jail surfaces exist. Check the actual client's chosen path, not just encoder fixtures. Preserve ordinary chat and provider compatibility.
- **3.2.2 Gateway operation.** As an operator I can connect a client to the intended project without exposing another project's data. **Done when** a permitted request and a denied cross-project request agree at the gateway and service. **Open across deployments:** compare `gateway/`, `ui/`, `cloud/` and downstream bindings. Whether two products can reuse the experience is a different question (5.3).

### Epic 3.4. Operate continuously without manual cleanup

- **3.4.1 Retire disposable resources.** As an operator I can keep workers running without periodic manual cleanup. **Done when** repeated success, failure, cancellation and recovery after a killed worker leave no abandoned worktrees, scratch directories, containers, volumes or experimental images. Show ownership and disposition for each resource, report failed cleanup, and demonstrate cache reclamation under storage pressure without disturbing concurrent jobs, unpublished changes, evidence or rollback material. **Partial:** normal exit and interruption during the first HEAD read now retire the owned checkout in isolation. Cancellation, storage pressure and the other resource classes remain unverified by this replay.

## Engineering objectives across M1–M5 (G, H, I-02–04, I-10–11, I-19, I-27)

**Lean owns behavior across all five objectives.** Use Core and `Std.*` first, prefer a verified VBM component where it supplies the better contract (notably `vbm-json`), and prove the missing behavior once in executable Lean. Shared behavior belongs in VBM. Lung composes it with Lung-specific rules. Generate C23 from the same definitions the proofs cover. Clients call that implementation directly or through a port; they do not translate its rules by hand.

For each disputed decision ask **which executable Lean definition controls the observed effect?** If a proof describes one function while another implementation makes the decision, record a gap even when their outputs match. If a necessary platform operation remains handwritten, identify its contract and the evidence that it performs the requested effect. For example, the database must enforce atomicity; that does not make it a second author of spending policy. A model supplies judgment, not the rules for acting on it.

These constraints apply to every relevant journey. Retain the original 3.3 references for traceability, not as a separate deployment epic. Compare the same user outcome before and after. Report proof coverage, footprint, speed and operational cost separately. No improvement in one compensates for loss of required correctness or authority.

- **3.3.1 Correspondence.** As an adopter I can tell which decisions are proved and actually run. **Done when** a claimed decision is traced from requirement through executable Lean, theorem, generated artifact, caller and observed effect, including a counterexample the implementation rejects. **Partial:** [verified map](docs/verified-map.md), [trust boundary](docs/trust-boundary.md) and proof ledger. Standalone proofs and generated files are not runtime evidence. Repeat only for claims in scope; do not create a target for proof counts.
- **3.3.2 Native efficiency.** As a fleet operator I can run the same workload with less resident memory and avoidable runtime machinery. **Done when** a before/after measurement on the same target shows improvement without behavior or assurance loss. **Partial:** isolated HTTP/SSE extraction does not make the hosted agent freestanding. Reconcile `substrate/`, guest Python, TypeScript, shell and SQL decisions with their actual consumers. Lean Core/Std first, then the verified family, then product code. Keep irreducible I/O. Track footprint and speed separately from correctness.
- **3.3.3 Proportionate validation.** As a contributor I can land a harmless edit quickly without skipping a check that depends on it. **Done when** replay of the edit selects only its real checks and a gate input still invalidates affected evidence. **Observed downstream:** 289 s validation versus 0.764 s selected checks after local mapping. Upstream `2bfdf4d` on main is not proof of a released or adopted default. No blanket exemption for gate-read Markdown. Full release checks remain.

## M4. Memory, identity and continuing beings

### Epic 4.1. Continue the right conversation (D, P, I-21, I-23)

- **4.1.1 Identity and correction.** As a returning user I can resume with the right being, history and permitted current context. **Done when** a resumed turn cites the corrected revision, preserves the prior exchange as history and excludes a private source belonging to someone else. **Partial:** session replay and dynamic document checks (`cb6b1ab0`, `scripts/test_core_recover.sh`). Missing or inaccessible is not retracted. Test the joined experience before claiming it.
- **4.1.2 Round continuity.** As a user I can resume after interruption without losing or duplicating a turn. **Done when** one completed round is archived once and a retried delivery does not repeat it. **Open:** distinguish run-end retention, session wake replay and per-round archival. No separate agent kind or independent journal per channel.
- **4.1.3 Presence and channels.** As a user I can receive a permitted response or scheduled message while away. **Done when** one due event reaches the intended conversation once and is reflected when I return. **Partial:** 0055, beats, mail, presence, attachments, voice and chat adapters are ingredients. No evidence here of a complete native path. Voice, text and other modalities share identity and context but require their own transport evidence; do not activate services for this review.

### Epic 4.2. Turn experience into useful memory (I-12, D)

- **4.2.1 Recall.** As an agent I receive relevant authorized evidence before deciding. **Done when** a useful source is available to the next decision, an irrelevant or revoked one is absent, and source, qualifications and scope are recoverable. **Partial:** `CoreMain.lean:105–115` calls `MemoryWiring.recallBlock` and an ambient probe. In the isolated replay the model received the useful note and both in-scope distractors. The separate judged filter excluded them with supplied judgments and revocation evidence; this is not a live provider failure.
- **4.2.2 Reflection.** As a future agent I can benefit from a lesson without inheriting raw logs as truth. **Done when** a completed experience yields a useful, attributed lesson in the authorized bank and a later task applies it; a correction changes subsequent use. **Missing on the automatic path:** `CoreMain.lean:151–161` reaches `MemoryRetain.retainEnd`; `MemoryRetain.lean:102–108` constructs brief, outcome and report notes. That is not reflective distillation. Compare [0076](docs/decisions/0076-memory-is-judged-and-reflective.md) with actual bank writes and recall. Prospecta preserves memory; Lung owns what it asks to remember and how it uses it.
- **4.2.3 Failure and privacy.** As an operator I can distinguish no relevant memory from an unavailable bank or a refused write. **Done when** an unavailable source produces an honest status, no unauthorized fallback and a recoverable disposition. **Partial:** the offline recovery suite exercises unavailable sources and refused writes. The complete operator experience remains open. Do not assume every proposed stage must ship.

**Lung commitments for 4.1–4.2 and 5.2.1.** Use the [shared memory wire](docs/memory-wire.md) as the sole contract, fixture and review record. Lung owns public CAS decoding (A), trusted authority propagation and live recall filtering (B/C), and journaled round delivery and reconciliation (D). Verify the compiled paths against the shared vectors and the Beings J1–J4 journey (E). A source review is not a pass. Keep the migration and scheduling holds in place.

## M5. Application development and operation

**Objective:** Enable people and organizations to create, operate and continuously improve intelligent applications by concentrating on what makes their application unique.

[Decision 0083](docs/decisions/0083-lung-is-an-application-framework.md) proposed two uses that must be judged separately. **Lung builds the application** when a steward takes an owner's objective through engineering and delivery. **Lung powers the application** when the application's users delegate their own work. A product can use either or both. A factory dashboard in a product does not prove the second use. The factory itself is one consumer, not a required user interface.

| Responsibility | Where it belongs |
|---|---|
| Mission, domain rules and data, user experience, specialist skills, business acceptance and choice of providers | Application. The app defines what success means and which actions it permits. |
| Common agent execution, scoped tools, delegation, continuity, spending controls and evidence | Lung, using the same M1, M2 and M4 capabilities. The framework exposes them; it does not implement them a second time. |
| Verified reusable components, integration machinery, storage, model inference, memory and channel transport | Existing libraries or configured providers behind contracts. M3 covers installation and operation. A provider's implementation is not application policy. |

**Dependency test:** a conversational app should not need a software factory, an interactive request should not require an epic, and a text app should not need voice provisioning. Apply mandatory authority and accounting where effects require them. If a setup procedure requires more, identify the consumer and actual dependency before retaining the requirement. Do not assume every extension point proposed in 0083 is necessary.

### Epic 5.1. Create an application (KR5.1)

**5.1.1 First useful interaction.** As an application creator I can express one domain rule and give a user a useful result without patching Lung. **Done when** a clean consumer on a released pin uses its own configuration and domain data to answer a real user request, and the domain owner recognizes the result. **Partial:** [quickstart](docs/framework/quickstart.md) and existing bindings supply examples. Record where a newcomer first needs undocumented knowledge. A running container, scaffold or generic chat response does not count. No generator or second deployment platform required.

### Epic 5.2. Inherit agent capabilities (KR5.2)

**5.2.1 Domain specialist.** As a developer I can give an agent domain expertise, allowed tools and a bounded grant without building a harness. **Done when** the app's user asks a specialist to inspect an authorized domain record, the shared runtime invokes the app's tool, and the result identifies its source. **Open:** follow the actual app request, profile, identity, tool, model route and cost. The repository scout in 2.1 established an engineering workflow, not this in-app capability. No separate specialist engine.

### Epic 5.3. Compose the experience (KR5.3)

**5.3.1 A decision in the product's own language.** As a user I can see what needs my judgment and submit a decision in the application I already use. **Done when** two distinct applications render their own domain context through a common released decision capability and the intended backend records each choice once. **Partial:** both clients import the shared drawer and gateway. Check actual command delivery and permissions before claiming parity. Neither identical navigation nor exposure of the factory console is required.

### Epic 5.4. Operate an autonomous application (KR5.2)

**5.4.1 Recurring responsibility.** As an application owner I can entrust a recurring domain duty to the product. **Done when** one due occurrence produces a useful recorded result within the user's authority and budget, with a decision returned to the user when outside that authority. **Second consumer (4.1.3, 5.2.1, KR5.2–3):** alongside Spire, use synthetic Beings to demonstrate the same released runtime without application branches or a parallel daemon. Trace a due `0055` duty through `BeatPolicy` and `ChannelRouter`, including quiet and rate rules. Distinguish silence, execution and confirmed delivery; verify one logged utterance and authorized recall on another surface. **Open:** trace the application's own duty, not a code maintenance wake. Compare scheduling, inbox and audit behavior with the existing steward path. Do not assume a second scheduler or general workflow engine.

### Epic 5.5. Improve the application (KR5.4)

**5.5.1 From objective to benefit.** As an application owner I can request an improvement without managing engineers or queues. **Done when** one agreed application outcome changes for a user after an authorized, independently checked delivery and the owner can compare it with the baseline. **Partial:** ordinary delegation and publication were observed separately. Reuse M2's stewardship and M1's acceptance evidence, then check the application result. No second planning system or presumption of unattended production authority.

### Epic 5.6. Upgrade without rebuilding (KR5.5)

**5.6.1 Inherit an improvement.** As a maintainer I can adopt a signed Lung update without reconstructing my application. **Done when** one existing app demonstrates the inherited improvement, preserves a representative domain interaction and existing state, and accounts for local customizations. **Open:** distinguish a changed `lung-app.json` from the code actually shipped. M3 checks the distribution, M5 checks the consumer. No promise of compatibility with every prior version.
