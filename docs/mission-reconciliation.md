# Lung: what we want, what we have, and what earns its keep

**Owner review draft. Baseline: `4dcdc41d` on main. No work authorized by this document.** This is the product definition and retrospective behind [the roadmap](../ROADMAP.md), not a second work queue. No new feature work during reconciliation. No database population, deletion, rollout or migration is implied. The previous cleanup closed a checklist, not this review.

> **[Mission](../MISSION.md): To let people and organizations delegate real, consequential work to autonomous agents they can trust - and verify what happened.**

The test is whether a person can entrust an outcome to Lung, get on with something else, and later tell what changed, why, at what cost and what remains uncertain. A developer asking a question, a steward pursuing an objective and a person returning to a continuing relationship should not need three different systems. Nor should asking a question require setting up a software factory.

## How to read and challenge this draft

Start with the user's alternative today. Could they do it directly, use an existing Lung path, or do nothing? Count coordination, waiting, maintenance, risk and owner attention as costs alongside inference. A mechanism earns its keep by improving a named outcome or preserving a necessary constraint. A cheap implementation that loses authority or evidence is not a saving. A proved implementation of a capability nobody needs is still a cost.

**Objective** names the benefit. **Key result** sets a target in a named setting. **KPI** says how to measure it. **Epic** groups related outcomes. Each numbered **story** below has a beneficiary, a result, an observable stop and a comparison with current evidence. IDs are local cross-references, not database keys. Epic and story are Lung's project vocabulary, not a requirement on other projects. If approved, use existing goals, key results, initiatives and deliverables. Do not add tables for this vocabulary.

Evidence labels: **Observed** means a named run or recipient was reported; **isolated** means fixtures or a controlled deployment; **source** means a path or proof was inspected, not that the path ran; **open** means evidence is missing, not necessarily code. A proposal in `docs/decisions` is evidence of intent, not a mandate to implement every mechanism. A reported finding is not an independently established conclusion. A passing retry does not erase a failure.

**Stop rule:** fix the example and its success evidence before starting. Try the existing path. Change only what the example cannot do without. Stop at the first demonstrated success or documented blocker. Do not broaden the example, count a precursor as the result, or turn an interesting follow-up into an assignment. A failed attempt remains in the denominator. Record limitations separately from release prerequisites. The cases below are proposed acceptance examples, not a request for a new test suite.

## The outcome scorecard

Five questions organize the review: can I trust the work (M1), direct it (M2), operate Lung independently (M3), carry experience forward (M4), and build and run my own application without rebuilding the infrastructure (M5)? The last is a first-class objective, not a fifth system. The technical commitments apply across all five. The historical database snapshot below still describes four goals.

| Objective | Key result for the first useful demonstration | KPI and evidence source | Baseline and qualification |
|---|---|---|---|
| M1. Trust consequential work | KR1.1 One authorized job reaches the intended recipient within its grant; the paired out-of-scope job has no effect. | Jobs with matching recipient evidence, authority and reconciled charge / attempted jobs; count unauthorized effects separately. Compare queue, recipient and meter. | Restricted local case demonstrated. No production ceiling established. |
| M1 | KR1.2 One lost acknowledgment resolves without a second effect; one required rejection prevents publication. | Duplicate effects, unresolved effects, rejected candidates published. Target zero for the named cases, not a fleet-wide guarantee. | Separate controls exist. Automatic resolution not established. |
| M1 | KR1.3 Feedback removes one avoidable escalation without losing a mandatory one. | Compare decisions on the same labelled cases before and after feedback. Count avoidable asks and missed mandatory asks separately. | No paired result established. |
| M2. Direct people and agents without managing infrastructure | KR2.1 One question and one edit return to the originating conversation through shared workers. | Completed journeys / requests, manual interventions, time to first useful result, attributable cost. Use session, queue and recipient, not dispatch count. | Downstream successes reported; earlier failures and steward errors remain. |
| M2 | KR2.2 One bounded goal reaches acceptance and stops without manual queue management. | Accepted deliverables / agreed deliverables; unplanned owner interventions and extra tasks after completion, target zero in the example. | Planning and dispatch exist; no complete trace supplied. |
| M2 | KR2.3 One operator can explain a busy worker, a blocked request and the project bill from the console. | Three answers reconciled with source records; count unmatched starts, outcomes and charges. | Partial visibility; direct execution and secondary failures need distinction. |
| M3. Deploy and operate Lung independently | KR3.1 A new operator runs one job from public inputs without a host checkout. KR3.2 A second operator installs a verified release and restores a compatible prior version. | Successful clean reproductions / attempts, undocumented steps, time to first result and recovery. Compare manifest, actual process and recipient. | Container agent smoke only; full worker and signed recovery run not established. |
| M4. Preserve continuity and improve with experience | KR4.1 One resumed conversation uses the permitted corrected source, never another identity's private context. | Correct revisions cited / expected revisions, unauthorized disclosures, missing turns. Compare provider records, journal and next request. | Individual boundaries exercised; joined journey open. |
| M4 | KR4.2 One later task benefits from a retained lesson; a revoked lesson does not guide it. | Compare matched later tasks with and without the lesson. Count repeated errors, irrelevant injections and revoked uses, not notes stored. | An explicit note changed a scripted later action in isolation. Automatic learning and exclusion of withdrawn material are not established. |
| M5. Build and operate applications | KR5.1 A new application delivers a useful domain interaction on an unmodified release. | Time from clean start to first useful result, required manual steps and upstream edits. | Two existing consumers, no clean-start measurement. |
| M5 | KR5.2 An app inherits agent execution and one recurring responsibility without implementing a parallel runtime. | For each journey, identify which shared responsibilities the app reimplements, and why. Compare actual execution, permissions and charges. | Shared UI imports do not establish runtime reuse. |
| M5 | KR5.3 Two independent applications expose the same released capability through different domain experiences without app-specific branches in Lung. | Count independent consumers with an observed result on the same release, not package downloads. | Two source integrations at different pins; common-release behavior open. |
| M5 | KR5.4 An owner-directed improvement reaches an application user. | Accepted improvements / commissioned improvements, manual engineering interventions and observed change in the app's own outcome measure. | A delegated repository edit is not a deployed product improvement. |
| M5 | KR5.5 A consumer inherits a release improvement without losing state or local behavior. | Upgrade effort, local patches reapplied, failed compatibility cases, downtime and lost records. | Source differences identified below; no upgrade run in this review. |

For ongoing use, define the observation window and eligible population **before** claiming a rate. Keep blocked, unknown and unpriced results visible. For time, separate queue, setup, inference, verification and notification. For cost, distinguish measured, estimated, held and settled. No invented percentage targets or blended success score. A single successful example establishes feasibility, not reliability.

## M1. Trustworthy autonomous execution

### Epic 1.1. Give a worker just enough authority (K, M, E)

- **1.1.1 Restricted job.** As a project operator I can let a worker complete my task without administering the database or exposing another project. **Done when** the enrolled login claims, executes and reports one job, the recipient observes the result and an unrelated delivery stays untouched. **Isolated:** `b95dae01`, [cleanroom](../scripts/test_cleanroom_db_bootstrap.sh). The project and policy were seeded. Not proof of automatic enrollment, every client path or signed deployment.
- **1.1.2 Money.** As the payer I can authorize a maximum exposure and distinguish a charge from a hold. **Done when** competing jobs cannot reserve the same funds, a completed job is charged once, and an interrupted job retains its hold until independently metered. **Isolated:** `665711f4`, `0077f835`. A ledger reservation is not a provider-enforced ceiling. Serial mock request order cannot attribute concurrent production use. Keep that distinction; do not build another ledger.
- **1.1.3 Consent.** As an owner I can withdraw a previously granted action. **Done when** the same caller succeeds before withdrawal and is refused afterward, with another authorized caller unaffected. **Open:** distinguish authentication, project association, scope, credential delivery and consent. Trace the actual gateway or worker action before deciding whether `GrantNarrowing` or another policy is needed. No new identity provider for this case.
- **1.1.4 Safe execution.** As a repository owner I can give a worker the tools it needs without giving the guest publication credentials or unrelated secrets. **Done when** an allowed tool reads the intended workspace and a paired guest cannot read a planted supervisor-only value. **Source:** task launcher, `lung-protected`, guest and jail controls. Check the actual deployment path, not just a host fixture. A read-only report must not need a commit or a publication assessor.

### Epic 1.2. Accept results and recover truthfully (A, B, N, O)

- **1.2.1 Publication.** As the owner I can require independent acceptance of the exact candidate or explicitly permit ordinary landing. **Done when** rejection blocks the candidate, approval permits only that candidate on the authorized base, and an ordinary exempt change still passes normal gates. **Source/observed:** inline gate `82aae7d1`; ordinary downstream edit `25ae401` after `f3d5094e`. The latter does not test independent approval. Compare file-profile and database delivery semantics; absence of policy is not permission. Remove residual coordinator machinery only after tracing its consumers.
- **1.2.2 Interrupted action.** As a returning operator I can resume without repeating publication. **Done when** a before-effect interruption permits legitimate completion and an after-effect retry finds the existing recipient commit without reissuing it. **Partial:** `0077f835` withheld the report; the queue blocked while the commit existed. Reconciliation by a fixture is not the agent making the retry decision. Unknown is not failure or permission to repeat.
- **1.2.3 Evidence and corrections.** As a reviewer I can see what justified a decision and which conclusion needs review after a correction. **Done when** changing one cited source reopens the dependent justification while an unrelated one stands. **Open:** source revision and journal evidence help; copying one report twice is not independent corroboration. No general provenance service presumed.
- **1.2.4 Delivery.** As a customer I can distinguish a landed change from a working result. **Done when** I can observe the requested behavior at one target and distinguish it from an undeployed commit. **Partial:** the downstream Captain inspected the actual two-file documentation change. A software rollout needs its own recipient observation; no inference from a green lander.

### Epic 1.3. Learn when to act and when to ask (I-09)

- **1.3.1 Consequence.** As the accountable owner I can see why an action was delegated, taken or escalated. **Done when** one routine action proceeds and one materially consequential action waits for the right authority, with the reasons recoverable. Silence is not consent. **Partial:** decisions, asks and outcome recording exist; the proposed [impact design](decisions/0081-consequence-gated-autonomy.md) is not proof of universal enforcement.
- **1.3.2 Learning.** As that owner I do not repeatedly answer equivalent low-risk questions. **Done when** replaying a labelled example after authorized feedback changes the next eligible decision, a harmful result reduces autonomy, and fixed prohibitions remain fixed. **Isolated:** [the replay](#learned-autonomy-replay) changed the next eligible route and preserved mandatory review. No evidence yet of a production decision consuming learned state.

## M2. Conversational delegation and sustained stewardship

### Epic 2.1. Ask one worker and keep talking (J)

- **2.1.1 Background question.** As a Captain I can ask about an enrolled repository and continue the conversation. **Done when** an existing worker examines the repository, another exchange is possible while it runs, and a cited, revision-bound answer or explicit failure returns automatically to the originating session without manual provisioning, polling or a commit. Require a successful answer to claim usability. **Observed:** `ask-prospecta-f817cf` and downstream `ask-prospecta-c35aa1`, revision `0e3f48f`; `fa627f` and `92bc75` were earlier failures. The Captain reported success. No independent transcript timing check. The Pi extension polls `pool/task --result`; the operator did not. Pending state is in memory, so reconnect is not established. Do not rebuild the ordinary report path (`1eba8231`, `ac0b22d4`).
- **2.1.2 Bounded edit.** As a Captain I can commission a change with a concrete acceptance condition and check what actually landed. **Done when** the intended files and no others change, the result returns and I independently compare it with the request. **Observed:** `prospecta-move-architecture-from-mission-md-to-a3c2ee` → `25ae401`. First attempt `4bceab` was refused. The client tool does not itself prove goal attribution or ledger settlement. Keep question and publication distinct, with one execution path.

### Epic 2.2. Run a project without feeding its queue (C, I-06–08, I-24–25)

- **2.2.1 Plan for a result.** As a steward I can choose an unmet deliverable, identify dependencies and avoid conflicting parallel work. **Done when** two independent slices can run together, a conflicting slice waits, and integration follows prerequisites on one actual plan. **Isolated:** the [four-item replay](#planning-learning-and-memory) exposed early submission across wakes. Repeating it with the corrected snapshot reader passed both submission and claim order. The test supplied a plan, not a model-generated decomposition. It does not establish optimal scheduling.
- **2.2.2 Stop at value.** As an owner I can leave one objective with the steward and return to a result, a specific blocker or a decision only I can make. **Done when** the accepted deliverable closes with evidence and a further wake queues nothing unnecessary. **Gap:** `StewardRun.lean:862–891` counts declared paths outside `spec/` and `docs/` as wiring. It checks aggregate counts and prior plan IDs, not whether a consumer ran or a KR moved. A root document can qualify; a single earlier wiring item can mask later drift. Do not treat `WaveProgressGate` as proof of mission progress.
- **2.2.3 Recover without erasing history.** As a steward I can process a new outcome despite historical plan formats. **Done when** a Captain's reply does not start a different project's plan import, a genuine steward wake advances the right work once, and a genuinely missing active plan is still reported. **Open incident:** the [wake trace](#why-four-replies-produced-four-steward-failures) identifies a routing error, not a stale Prospecta plan.
- **2.2.4 Self-healing.** As an operator I can leave a recoverable failure to the factory. **Done when** one known mechanical fault is repaired once, prior failure evidence reaches the retry, and a repeated unresolved fault stops with an actionable explanation. **Partial:** existing blocked digest, red-main, retry and host controls. Identify overlap with `Incident`, `TriageWake` and investigation logic before extending them.

### Epic 2.3. Coordinate specialists on shared resources (J, E)

- **2.3.1 Team.** As a Captain I can request two independent perspectives, redirect one specialist and receive a synthesis that preserves disagreement. **Done when** one isolated undertaking shows separate assignments and sources, live steering and one synthesis. **Open:** an inbox answer is not team coordination. Profiles supply expertise; identities supply continuity. A team, pipeline or hierarchy is a composition, not a new runtime.
- **2.3.2 Shared fleet.** As two Captains and a steward we can progress concurrently without multiplying slots or funds. **Done when** contention for the last slot admits one start, the waiting party progresses after release, results remain private and LAN-only work never spills into paid capacity. **Partial:** migrations 0059–0060 and pool claims. Not evidence of sustained fairness or elastic operation. Personal interactive inference sits outside delegated project spending.
- **2.3.3 Continuity and clients.** As a Captain I can reconnect and recover my outstanding assignment. **Done when** one disconnect across delivery yields one answer in the right conversation and no second assignment. **Open:** compare durable pool outcome with `.pi/extensions/lung-delegate.ts` pending map and shutdown behavior. Agy and native chat require separate demonstrations. The [original eight outcomes and read-only reference engagement](composable-engagements/ROADMAP.md) remain acceptance context, not additional projects.

### Epic 2.4. See and steer operations (E, I-01, I-05, I-14)

- **2.4.1 Oversight.** As an operator I can see queued, running, blocked and landed work, causal history, owner decisions, model usage and cost. **Done when** one dashboard job matches its queue and recipient records and a failed follow-up wake is distinguishable from a failed assignment. **Partial:** dashboard showed blocked wakes even after successful answers. Verify successful job visibility and exact project reconciliation separately. A direct `scripts/task` run is not evidence of pool accounting.
- **2.4.2 Intervention.** As an operator I can drain a host or stop a job without losing accountability. **Done when** no new job starts on the drained host, the held job finishes or records uncertainty, and service resumes on the intended binary. **Partial:** cleanroom drain controls exist. One rollout reported a Git failure amid three successes; checking checkout HEAD did not prove the installed binary on every host. No blanket fleet certification.

## M3. Independent deployment and operation

### Epic 3.1. Package, install and upgrade (L, I, F, I-15)

- **3.1.1 Portable worker.** As an operator I can run an isolated assignment from a clean public build without a host checkout. **Done when** the built image starts its worker path, runs one assignment and returns a typed outcome to an independent observer. **Partial, despite database closure:** `4dcdc41d` repaired the Dockerfile. The observed container ran `lung-agent` directly with a loopback mock and matched text. It did not exercise the worker entrypoint, queue, checkout or reporting. `--help` previously attempted a provider call and got 401. Check installed tools, including the task launcher, before claiming worker portability. No new cloud deployment necessary.
- **3.1.2 Release and recovery.** As an adopter I can verify, install and back out a compatible release. **Done when** an independent clean installation verifies the signed pin, runs the agreed case and restores a compatible prior version without losing outstanding evidence. **Partial:** `v0.2.0` predates these changes. Image availability is not reproducibility. Check actual tool hashes, dependencies, migration order and schema compatibility before rollout. No moving tags.
- **3.1.3 Operator setup.** As an independent operator I can configure the services required by my chosen deployment without access to the original fleet. **Done when** a clean operator environment starts Lung and completes one request using documented settings alone. **Partial:** a global symlink on one operator's machine is not community installation evidence. The application's first useful domain result belongs to 5.1.

### Epic 3.2. Operate client and channel connections (I-20, I-22, I-26)

- **3.2.1 Embedded agent.** As a client developer I can stream a turn, invoke an allowed tool and distinguish completion from interruption. **Done when** one external client observes consistent messages and effects across a normal and interrupted turn. **Partial:** ACP, NDJSON, MCP, gateway and jail surfaces exist. Check the actual client's chosen path, not just encoder fixtures. Preserve ordinary chat and provider compatibility.
- **3.2.2 Gateway operation.** As an operator I can connect a client to the intended project without exposing another project's data. **Done when** a permitted request and a denied cross-project request agree at the gateway and service. **Open across deployments:** compare `gateway/`, `ui/`, `cloud/` and downstream bindings. Whether two products can reuse the experience is a different question (5.3).

## Engineering objectives across M1–M5 (G, H, I-02–04, I-10–11, I-19, I-27)

**Lean owns behavior across all five objectives.** Use Core and `Std.*` first, prefer a verified VBM component where it supplies the better contract (notably `vbm-json`), and prove the missing behavior once in executable Lean. Shared behavior belongs in VBM. Lung composes it with Lung-specific rules. Generate C23 from the same definitions the proofs cover. Clients call that implementation directly or through a port; they do not translate its rules by hand.

For each disputed decision ask **which executable Lean definition controls the observed effect?** If a proof describes one function while another implementation makes the decision, record a gap even when their outputs match. If a necessary platform operation remains handwritten, identify its contract and the evidence that it performs the requested effect. For example, the database must enforce atomicity; that does not make it a second author of spending policy. A model supplies judgment, not the rules for acting on it.

These constraints apply to every relevant journey. Retain the original 3.3 references for traceability, not as a separate deployment epic. Compare the same user outcome before and after. Report proof coverage, footprint, speed and operational cost separately. No improvement in one compensates for loss of required correctness or authority.

- **3.3.1 Correspondence.** As an adopter I can tell which decisions are proved and actually run. **Done when** a claimed decision is traced from requirement through executable Lean, theorem, generated artifact, caller and observed effect, including a counterexample the implementation rejects. **Partial:** [verified map](verified-map.md), [trust boundary](trust-boundary.md) and proof ledger. Standalone proofs and generated files are not runtime evidence. Repeat only for claims in scope; do not create a target for proof counts.
- **3.3.2 Native efficiency.** As a fleet operator I can run the same workload with less resident memory and avoidable runtime machinery. **Done when** a before/after measurement on the same target shows improvement without behavior or assurance loss. **Partial:** isolated HTTP/SSE extraction does not make the hosted agent freestanding. Reconcile `substrate/`, guest Python, TypeScript, shell and SQL decisions with their actual consumers. Lean Core/Std first, then the verified family, then product code. Keep irreducible I/O. Track footprint and speed separately from correctness.
- **3.3.3 Proportionate validation.** As a contributor I can land a harmless edit quickly without skipping a check that depends on it. **Done when** replay of the edit selects only its real checks and a gate input still invalidates affected evidence. **Observed downstream:** 289 s validation versus 0.764 s selected checks after local mapping. Upstream `2bfdf4d` on main is not proof of a released or adopted default. No blanket exemption for gate-read Markdown. Full release checks remain.

## M4. Memory, identity and continuing beings

### Epic 4.1. Continue the right conversation (D, P, I-21, I-23)

- **4.1.1 Identity and correction.** As a returning user I can resume with the right being, history and permitted current context. **Done when** a resumed turn cites the corrected revision, preserves the prior exchange as history and excludes a private source belonging to someone else. **Partial:** session replay and dynamic document checks (`cb6b1ab0`, `scripts/test_core_recover.sh`). Missing or inaccessible is not retracted. Test the joined experience before claiming it.
- **4.1.2 Round continuity.** As a user I can resume after interruption without losing or duplicating a turn. **Done when** one completed round is archived once and a retried delivery does not repeat it. **Open:** distinguish run-end retention, session wake replay and per-round archival. No separate agent kind or independent journal per channel.
- **4.1.3 Presence and channels.** As a user I can receive a permitted response or scheduled message while away. **Done when** one due event reaches the intended conversation once and is reflected when I return. **Partial:** 0055, beats, mail, presence, attachments, voice and chat adapters are ingredients. No evidence here of a complete native path. Voice, text and other modalities share identity and context but require their own transport evidence; do not activate services for this review.

### Epic 4.2. Turn experience into useful memory (I-12, D)

- **4.2.1 Recall.** As an agent I receive relevant authorized evidence before deciding. **Done when** a useful source is available to the next decision, an irrelevant or revoked one is absent, and source, qualifications and scope are recoverable. **Source:** `CoreMain.lean:105–115` calls `MemoryWiring.recallBlock` and an ambient probe. Judged recall helpers exist separately. Demonstrate the judge's actual participation; an alias or a passing helper example is insufficient.
- **4.2.2 Reflection.** As a future agent I can benefit from a lesson without inheriting raw logs as truth. **Done when** a completed experience yields a useful, attributed lesson in the authorized bank and a later task applies it; a correction changes subsequent use. **Gap:** `CoreMain.lean:151–161` reaches `MemoryRetain.retainEnd`; `MemoryRetain.lean:102–108` constructs brief, outcome and report notes. That is not reflective distillation. Compare [0076](decisions/0076-memory-is-judged-and-reflective.md) with actual bank writes and recall. Prospecta preserves memory; Lung owns what it asks to remember and how it uses it.
- **4.2.3 Failure and privacy.** As an operator I can distinguish no relevant memory from an unavailable bank or a refused write. **Done when** an unavailable source produces an honest status, no unauthorized fallback and a recoverable disposition. **Open:** assess staging, health, promotion and shadow logic against this need. Do not assume every proposed stage must ship.

## M5. Application development and operation

**Objective:** Enable people and organizations to create, operate and continuously improve intelligent applications by concentrating on what makes their application unique.

[Decision 0083](decisions/0083-lung-is-an-application-framework.md) proposed two uses that must be judged separately. **Lung builds the application** when a steward takes an owner's objective through engineering and delivery. **Lung powers the application** when the application's users delegate their own work. A product can use either or both. A factory dashboard in a product does not prove the second use. The factory itself is one consumer, not a required user interface.

| Responsibility | Where it belongs |
|---|---|
| Mission, domain rules and data, user experience, specialist skills, business acceptance and choice of providers | Application. The app defines what success means and which actions it permits. |
| Common agent execution, scoped tools, delegation, continuity, spending controls and evidence | Lung, using the same M1, M2 and M4 capabilities. The framework exposes them; it does not implement them a second time. |
| Verified reusable components, integration machinery, storage, model inference, memory and channel transport | Existing libraries or configured providers behind contracts. M3 covers installation and operation. A provider's implementation is not application policy. |

**Dependency test:** a conversational app should not need a software factory, an interactive request should not require an epic, and a text app should not need voice provisioning. Apply mandatory authority and accounting where effects require them. If a setup procedure requires more, identify the consumer and actual dependency before retaining the requirement. Do not assume every extension point proposed in 0083 is necessary.

### Epic 5.1. Create an application (KR5.1)

**5.1.1 First useful interaction.** As an application creator I can express one domain rule and give a user a useful result without patching Lung. **Done when** a clean consumer on a released pin uses its own configuration and domain data to answer a real user request, and the domain owner recognizes the result. **Partial:** [quickstart](framework/quickstart.md) and existing bindings supply examples. Record where a newcomer first needs undocumented knowledge. A running container, scaffold or generic chat response does not count. No generator or second deployment platform required.

### Epic 5.2. Inherit agent capabilities (KR5.2)

**5.2.1 Domain specialist.** As a developer I can give an agent domain expertise, allowed tools and a bounded grant without building a harness. **Done when** the app's user asks a specialist to inspect an authorized domain record, the shared runtime invokes the app's tool, and the result identifies its source. **Open:** follow the actual app request, profile, identity, tool, model route and cost. The repository scout in 2.1 established an engineering workflow, not this in-app capability. No separate specialist engine.

### Epic 5.3. Compose the experience (KR5.3)

**5.3.1 A decision in the product's own language.** As a user I can see what needs my judgment and submit a decision in the application I already use. **Done when** two distinct applications render their own domain context through a common released decision capability and the intended backend records each choice once. **Partial:** both clients import the shared drawer and gateway. Check actual command delivery and permissions before claiming parity. Neither identical navigation nor exposure of the factory console is required.

### Epic 5.4. Operate an autonomous application (KR5.2)

**5.4.1 Recurring responsibility.** As an application owner I can entrust a recurring domain duty to the product. **Done when** one due occurrence produces a useful recorded result within the user's authority and budget, with a decision returned to the user when outside that authority. **Open:** trace the application's own duty, not a code maintenance wake. Compare scheduling, inbox and audit behavior with the existing steward path. Do not assume a second scheduler or general workflow engine.

### Epic 5.5. Improve the application (KR5.4)

**5.5.1 From objective to benefit.** As an application owner I can request an improvement without managing engineers or queues. **Done when** one agreed application outcome changes for a user after an authorized, independently checked delivery and the owner can compare it with the baseline. **Partial:** ordinary delegation and publication were observed separately. Reuse M2's stewardship and M1's acceptance evidence, then check the application result. No second planning system or presumption of unattended production authority.

### Epic 5.6. Upgrade without rebuilding (KR5.5)

**5.6.1 Inherit an improvement.** As a maintainer I can adopt a signed Lung update without reconstructing my application. **Done when** one existing app demonstrates the inherited improvement, preserves a representative domain interaction and existing state, and accounts for local customizations. **Open:** distinguish a changed `lung-app.json` from the code actually shipped. M3 checks the distribution, M5 checks the consumer. No promise of compatibility with every prior version.

### Downstream evidence before deciding what belongs upstream

Read-only comparison of committed consumer snapshots, not claims about deployed versions. Paths below are relative to each consumer. The snapshots can be reproduced from `lung-app.json`, `web/package.json`, the imports below and Git blob IDs. No downstream edits or live service calls.

| Consumer snapshot | Actual source use | Comparison with recorded `framework_sha` |
|---|---|---|
| Consumer A `63b5931` | `web/src/lib/features/lung-oversight/LiveAskPage.svelte` imports `DecisionDrawer` and `GatewayClient`; `web/src/routes/v1/[...path]/+server.ts` imports `handleLungGateway`. The product also imports voice and file surfaces. | Manifest ref `origin/main`, SHA `b9b56ade`. All three sampled vendor blobs differ from that SHA. The differences may be intentional; attribution is unresolved. |
| Consumer B `3019fde` | `web/src/routes/asks/[id]/+page.svelte` imports `DecisionDrawer` and `GatewayClient`; `web/src/routes/v1/[...path]/+server.ts` imports `handleLungGateway`. | Manifest ref `v0.1.7`, SHA `4c451272`. All three sampled vendor blobs match that SHA. This does not certify the rest of the package. |

Sample: `src/lib/DecisionDrawer.svelte`, `src/lib/gateway.ts` and `src/lib/server/edge-gateway.ts` under consumer `web/vendor/lung-ui/` versus Lung `ui/`. [The upgrade command](../scripts/lung-upgrade) synchronizes the vendor directory with `rsync --delete`. A blind sync could replace local changes. Compare the differing files before suggesting an upgrade, deletion or new abstraction. A vendored copy alone is not duplicated design.

**Full vendor comparison (5.6.1).** Comparing tracked paths and Git blob IDs under those two roots rather than just the sample:

| Snapshot | Same content at pin | Different content at same path | Consumer-only paths | Pin-only paths |
|---|---:|---:|---:|---:|
| A | 1 | 55 | 4 | 0 |
| B | 61 | 0 | 0 | 0 |

A's manifest last changed at `64c3396`. Subsequent commits include `3be8222` (attachment removal), `24721c4` (package sync) and `317e3ea` (speech catalogs). The four additions relative to its recorded pin are `.gitignore`, `AnnotationsPanel.svelte`, `ModelCombobox.svelte` and `SecretsPanel.svelte` (components under `src/lib/`). These are **not** four proven local customizations. Selective updates and formatting can both change blob IDs. The manifest alone cannot reconstruct this consumer. B is a positive control for exact source reuse. Neither comparison proves the deployed code.

**Trace one decision (5.3.1).** In A/B respectively, `DecisionDrawer.svelte:182/179` calls `client.answerAsk`, `gateway.ts:5014/4835` posts to `/v1/commands/answer_ask`, and each app's `web/src/routes/v1/[...path]/+server.ts:47/16` delegates to `handleLungGateway`. The vendored `server/edge-gateway.ts:1625/1590` calls `lung_gateway_answer_ask` with actor email, ask ID, choice and note. Upstream migration `0051_fix_answer_ask_unblock_status.json` writes the answer and updates ask and initiative state. This is a shared source contract despite the differing blobs. No live decision was submitted. Installed RPC version, exactly-once behavior and visible result remain unverified.

**Disposition:** keep the common decision UI and gateway contract. The issue demonstrated is stale provenance in A, not a need for a replacement UI or another gateway. Before any upgrade of A, distinguish upstream changes from local behavior and preserve the latter. No consumer edits in this review.

For each disputed responsibility, ask which app needs it, what the app supplies, and what it would have to rebuild without Lung. For **UI and gateway** compare the sampled consumers; for **identity, tenancy, provider, spend and memory** follow one permitted domain request; for **voice, messaging and oversight** distinguish shared behavior from channel presentation; for **provisioning and upgrades** compare the actual installed artifact and retained state; for **autonomous improvement** check the end user's outcome. If the only evidence is a proposed feature or an import, leave it open. A framework should reduce the machinery applications need, not increase what every application must operate.

## Retrospective: reconcile what exists before adding anything

### Scope and history

The snapshot has **361 commits after `35e662ba`** (0054 direct DB plan submission), **119 after `ae112f40`** (`v0.2.0`), by `git rev-list --count BASE..4dcdc41d`. The latter is a subset, not an additional batch. The earlier 108-commit review was a narrower snapshot, not an exhaustive audit. These are source anchors, not deployment dates. Go earlier for intended behavior: Impact replay `451cb2d9`, memory staging `4d70ca11`, grant narrowing `f8db2afc`, feature planning `d8feff6b`. The product is the unit of review; a commit is evidence. Count removed experiments as historical cost, not current maintenance.

The read-only control-plane snapshot found the following mismatches. Do not infer operational success from `completed`, nor rewrite historical outcomes to make the records agree.

| Live record or prior goal | What it actually says | How to interpret it in review |
|---|---|---|
| M1–M4 | Goal metric text and target 1, zero `lung.key_results` rows for each. | The scorecard above is proposed, not populated. No measured progress follows from target 1. |
| E1-cleanup | Completed; empty structured deliverables, `dispatch_ready`. | The checklist removed a file and retired migrations and changed guidance. It did not establish M1 or a complete audit. No structured Epic 1.1 or 1.2 was found under M1. |
| E2-1-ask-one-worker | Completed; empty structured deliverables, `dispatch_ready`. | Preserve the observed downstream success. Do not silently claim reconnection, all clients or multi-team operation. |
| E3-1-portable-worker | Completed; empty structured deliverables, `dispatch_ready`. | Separate successful agent smoke from missing worker evidence. Review the original completion claim before changing status. |
| E4-1-being-conversation | Proposed; empty structured deliverables. | Do not activate it. Establish the existing memory and identity baseline first. |
| P0: I-01, 04, 05, 22 | Fleet roll, area selection, telemetry, platform and voice. | 2.4, 3.2–3.3, 4.1. Fleet health and speed are supporting measures, not independent missions. |
| G1/G2: I-02, 03 | Binary diet and verification scores. | 3.3. Compare shipped artifacts and actual guarantees, not raw scores. |
| P1: I-06–13, 19–21, 23–27 | State, steward, healing, impact, flags, caps, memory, providers, upkeep, integrations, presence, context, plan submission and proof remediation. | 1.1–1.3, 2.2, 3.2–3.3, 4.1–4.2. I-09 summary says three studies landed; I-12 summary says paused. Both marked completed. I-27's narrowed completion does not establish original scope. |
| P2/I-14, P3/I-15, unassigned | Oversight, cloud, standalone work. | 2.4, 3.1–3.2 and 5.1–5.6. No M5 record at this snapshot. A standalone bucket is not an outcome. No I-16–18 records in the queried project; do not invent missing commitments. |

### Where the organization overshot or undershot

| Evidence | What mattered | Disposition and proof before change |
|---|---|---|
| `0055` presence | Continuing conversation, 4.1 | Trace readers and writers across native and channel clients. Table existence is not delivery. |
| `0056`–`0058`, `0063`, `82aae7d1` | Independent acceptance, 1.2 | Keep explicit authority. Separate coordinator was replaced. Compare remaining objects to live calls. Read-only jobs hit a publication gate and ad hoc exempt edits needed a manual binding; `039c8521` and `f3d5094e` addressed observed friction. Verify equivalent handling across both profile modes, including stricter task overrides, before removing anything else. |
| `0059`–`0060` | Shared capacity, 2.3 | Retained, not retired engagement migrations. Establish where slots are actually consumed before changing admission. |
| `0061`–`0062`, `0064`–`0068`, `0074`, `0076`, retirement `0077` | Ordinary question, 2.1 | Parallel investigation lifecycle, funding and settlement duplicated ordinary work. Retired in `f8f0dc3a`; ten files removed in `8adf8bf2`. No second deletion. Earlier claims of zero deployments everywhere were unsupported: no complete downstream inventory was shown. Check installed schema and migration history per target before any compatibility decision. |
| `0069`–`0073`, `0075` | Isolation, routing, money, delivery, 1.1–1.2 | Keep demonstrated effects. Compare profile, routing, preflight, reservation and delivery reads with actual grants and cost. Distinguish duplicate decisions from necessary transaction-time rechecks. No presumption that six migrations mean six redundant mechanisms. |
| `WorkerPrincipal` removed in `93b229a5` | Intended authority model | No demonstrated consumer. Do not infer its earlier dependency `GrantNarrowing` is dead. Deleting a proof does not resolve an unimplemented requirement. |
| Pi, `pool/task`, `pool/enqueue`, `scripts/task` | 2.1, 2.4 | Shared fleet and direct execution have different visibility. Trace project, goal, item, result and cost. Pi's helper is not proof of automatic goal linkage, inbox consumption or restart safety. Avoid a second scheduler or accounting path. |
| Planning instructions and 0085 | 2.2 | README prescribes 6–10 items; steward skill suggests 3–5 DAG items and 3–7 deliverables. A single outcome may need one change or none. Remove incentives to manufacture work. An unwired first commit is allowed by 0081; absence of its eventual consumer is a different issue. |
| `spec/`, `impl/`, `substrate/`, `vendor/`, `.land/`, `scripts/`, `review/` | 3.3 | Separate runtime decisions, proof-only dependencies, build inputs, generated registries, verification tooling and third-party pins. Compare against [the existing inventory](../ROADMAP.md#g-handwritten-c-and-python). Do not modify vendored sources or relax checks to lower a count. |
| `gateway/`, `ui/`, `cloud/`, `pool/`, `.pi/`, `.agents/`, documentation | 2.1–2.4, 3.1–3.2, 4.1, 5.1–5.6 | Trace the same request across front ends and SQL. Identify repeated policy, stale instructions and undocumented local prerequisites. Keep adapter-specific I/O; do not create a new common service merely because two clients exist. |

### Planning, learning and memory

Three cases where a missing import would lead to three different cleanup decisions. The source comparisons use the baseline above. The database observations are a read-only snapshot of one LAN control plane, not a census of other installations.

**2.2.1 Planning: keep scheduling, reconcile the spec before reuse.** The steward asks a model for a DAG with minimal dependencies and disjoint files (`StewardRun.lean:917–918`). `WorkMain.lean:450–470` submits it through `PlanWaveSubmit`, `StewardPlanSubmit` and the 0054 RPC. The latter inserts dependency edges; `pool/sql/lung.sql:1336–1369` defines the cycle trigger. The LAN catalog showed `trg_reject_item_deps_cycle` enabled on `lung.item_deps`. This is not merely a prompt requirement, but neither an enabled trigger nor the disjoint dispatch theorem proves that the planner minimized conflicts.

`FeatureDagPlan.validateFeatureDagPlan:246–290` would additionally require a single selected deliverable, reject off-target items and overlapping parallel files, and check closure of the proposed surface. A valid multi-deliverable plan can conflict with that single-target rule. A dependency on prior work outside a proposed batch is not necessarily an unknown dependency in the project. Do not plug this validator in wholesale or drop the existing cycle guard.

**Four-item replay (`d7a100ae`).** Used the disposable PostgreSQL setup from `scripts/test_steward_autonomy.sh`, the 0054 submission function and compiled `lung-steward`, `lung-dispatch tick` and `lung-queue`. Four available slots. Submitted `alpha` (a.lean), `beta` (b.lean), `clash` (a.lean) with no dependencies and `join` (result.lean) depending on all three, priorities 1–4 respectively. The existing test's same-file pair also has a dependency; here only file overlap can delay `clash`. Sent synthetic landed outcomes, not real edits. The timer fixture needed its registered inbox explicitly named; the initial attempt with the default inbox failed before the scheduling observation.

| Observation | Steward submission | Dispatcher claim |
|---|---|---|
| First wake | `alpha` and `beta` queued; `clash` and `join` ready | `beta`, then `alpha`; two simultaneous leases |
| `beta` finishes; `alpha` still held | `clash` queued prematurely | After consuming the separate outcome wake, zero claimable, idle exit 10; only `alpha` held |
| `alpha` finishes | `join` still waiting | `clash` claimed |
| `clash` finishes | `join` queued | `join` claimed |

**Why the two layers differ.** `StewardRun.encodePoolBody` writes `files` as a string and `keys` as an array. `decodeSnapshotRow` reads `files` with the array-only `decodeStringArr`, which returns `[]` for a string. Thus the next wake can lose a held file before `Backlog.select`. `plan_submits_disjoint` concerns the supplied held set, not its fidelity. `PoolRowsRead.itemOf_id_keys` preserves the separate `keys` array; VBM `Queue.canClaim` checks `keysFree` against held keys. This explains the observed serialization on sequential snapshots, not simultaneous claim races.

**Corrected replay:** `snapshotFiles` (`3842f3e6`) reads the `file:` keys and preserves legacy array entries. Its membership theorem excludes unrelated key namespaces. With `decodeSnapshotRow` using it, the same four-item experiment again held two leases. After `beta` finished, the steward submitted zero items, `clash` stayed ready outside the queue and the dispatcher was idle after processing the notification. After `alpha` finished, the steward submitted `clash`; only after `clash` finished did it submit `join`. Both were claimed. This is an isolated process result, not a production rollout.

**Disposition: keep dispatch, retain the corrected projection, do not wire the standalone validator wholesale.** Evaluating `validateFeatureDagPlan` separately with one open deliverable, three work slices and a wiring join rejected the submitted graph with `overlappingParallelFiles "alpha" "clash"`. Adding an explicit dependency from `clash` to `alpha` passed. A scheduling conflict only requires non-overlap; it need not require the earlier edit to succeed. Mandatory rejection or invented business dependencies would change the contract. No additional scheduler is needed for this example. Defer the separate selection and surface-closure rules pending an agreed obligation; this result alone does not justify deleting their proofs.

#### Learned autonomy replay

**1.3.2, source `4433bf98`.** Would the same routine action stop interrupting the owner after qualifying evidence, lose discretion after harm and still require a human for protected changes? Executed `ImpactLearn.Store.run` and `routeAction` with synthetic inputs using Lean 4.37. The example used one rank-1 `codeLand` action with a recorded way back, known cost below the fuse, no delegation and no floor. The control changed only the path to a protected file. Starting cut 1, ceilings 3 and three required observations are fixture data, not proposed defaults. A rank strictly below the effective cut is eligible for autonomous execution.

| Input so far | Learned cut | Routine action | Protected path |
|---|---:|---|---|
| None | 1 | Human | Human |
| Three clean, unflagged human frontier answers | 1 | Human | Human |
| Then confirmed audit with readiness true | 2 | Agent | Human |
| Then one harmful outcome at rank 1 | 1 | Human | Human |

Delegate answers, rubber-stamped answers or an unconfirmed audit did not raise the cut. A project ceiling of 1 kept the routine action human despite learned cut 2. With shadow mode on, `evaluateShadow` predicted agent but returned human. `raise_only_by_audit` excludes explicit cut changes; `floor_survives_learning` assumes the floor facts were supplied. Neither theorem authenticates the evidence. Harm lowers the cut by **one**, not necessarily enough to reserve the same action: rank 0 remained autonomous when cut 2 fell to 1. Do not claim a blanket post-harm veto.

**The feedback path is incomplete.** The replay supplied the events; it did not derive them from real approvals. At review `impact_policy`, `impact_assessment`, `impact_decision`, `impact_answer`, `impact_outcome` and `impact_preference_event` each had zero LAN rows. The isolated `test_steward_red_main.sh` and `test_steward_host_roll.sh` passed eight cases each with fixture dependencies. The former seeds a decision. `StewardRun/RedMain.lean:96` and `impl/Lung/Steward.lean:117` can record an outcome. `StewardHostRollWake.lean:125–131` reads cut and cap from the wake or defaults, not an observed feedback history. `ImpactReplay` scores supplied cases; it is not a production state reader.

**Two different evidence contracts.** `ImpactOutcomes.toLearnSignal` returned clean for a landed observation with closed window and qualifying human answer, none for an open window or rubber stamp, and harmful for `fromRedMain`. The self-recorded landing was refused by `recordOutcome`. No runtime consumer translating these signals into `LearnEvent` was found. Separately, `ImpactTelemetry.joinOutcomeToLearn` *does* produce a harmful event. It returned none for `fromRedMain` (no image digest), harmful for matching regression artifacts and none for a different image. A regression for decision B at rank 2 with the same commit and image as decision A at rank 1 still produced `harmful 1` for A. That matches its artifact-level theorem, not a guarantee of decision identity. Do not treat these paths as interchangeable or count both as independent evidence.

**Correction and isolated database replay (1.3.2).** The artifact-only counterexample above describes the old join. `ImpactTelemetry.joinOutcomeToLearn` now also requires decision ID equality. `other_decision_no_feedback` rules out transfer to a different decision even on identical artifacts. This is a property of the join, not authentication of the input or deduplication of deliveries.

In a disposable PostgreSQL instance using migration 0014, a temporary fixture seeded two historical autonomous rank-1 `code.land` decisions for different owners sharing a commit and synthetic image attribution. A separate check compared the committed file with the expected result; an observer login recorded the regression against A. The first run used the previous checkout and failed: B would have received a harmful event. Repeating against the corrected Lean implementation yielded no event for B. For A, the existing `LearnState.step` reduced the cut from 2 to 1. The fixture used `outcome_id` as `impact_preference_event.event_id` and `ON CONFLICT (event_id) DO NOTHING`. The first insert wrote one row, replay of the same proposed update and replay after reload each wrote zero. A new process read the latest state by tenant, project, accountable human, class and profile and evaluated the same eligible action with `evaluateShadow`:

| Owner | Predicted before | Predicted after | Actual route in both evaluations |
|---|---|---|---|
| A | Agent | Human | Human |
| B | Agent | Agent | Human |

**Disposition:** keep the existing Lean transition, floors and shadow comparison. The isolated harmful-feedback case passes. The fixture supplied the database binding, state initialization, independent comparison and fixed shadow policy; no production reader or writer was activated. The result covers serial retries of one observation ID, not multiple IDs for the same incident or concurrent distinct events. No automatic grants. For positive evidence, window closure, human attribution and audit readiness remain unestablished. Lung owns the execution binding; the application owns authority. No additional schema, service or learner is justified by this replay.

#### Memory selection

**4.2.1–2, isolated replay at `9fdcf3d8`.** Two assignments used the compiled `lung-agent` with fresh journals, homes and workspaces, a loopback memory provider and a scripted model. No production banks, paid inference or Prospecta changes. The [0076 proposal](decisions/0076-memory-is-judged-and-reflective.md) explicitly called for initially unwired modules (§7) and a later switch (§10). Missing wiring is not by itself evidence that a module was accidentally abandoned. The historical flag proposal is not authorization to activate it.

1. **A: save a procedure.** The model fixture supplied the lesson: use a pipe between fields. It explicitly called `memory_retain`, then finished. The provider recorded one `lung:first:note:0` write and three automatic writes (`brief`, `outcome`, `report`). The latter held the task, completion status and `[done]`, not the procedure. No reflection or staging record appeared. `CoreMain.lean:151–161` reaches `MemoryRetain.notesOf` through `retainEnd`. Raw tool output is deliberately not a lesson source.
2. **B: export `x` and `y`.** Replayed B with the same request and controls, varying only the explicit note. The fixture supplied A's captured records to the mock lookup; it did not test a live provider index. The scripted model chose between two fixed tool calls based on the exact lesson in the received context. With only the automatic records it wrote `x,y`; with the explicit note it wrote `x|y`. The actual files differed as expected. This demonstrates that context can change an effect, not that a real model discovered, understood or generalized a lesson.
3. **Exclusions.** The unrelated gardening record and conflicting comma instruction appeared in both first model requests. The mock marked the latter with an extra `standing: retracted` field. `MemoryWire.Record.ofJson` reads bank, ID, text, source and date, not standing. This is a representation probe, **not** evidence that Prospecta returns withdrawn records, nor a test of an agreed on-wire revocation field. The mock withheld a foreign-bank control. The independent `test_core_recover.sh` run passed 157 cases.
4. **Counterfactual selection.** With the same three candidate IDs, supplied judgments and an explicit `(bank, id)` revocation, `MemoryWiring.judgedRecallFilter` returned only the useful note. Without the revocation it also returned the conflicting note given a favorable judgment; failed judgments returned nothing. This is a pure-function result. `CoreMain.recallFront` calls `MemoryWiring.recallBlock:294–303` → `MemoryPlan.inject`, not `judgedRecallBlock:529`. The `recallJudged*` aliases do not change that path.

| Existing responsibility | Disposition for this story |
|---|---|
| `MemoryTools`, `MemoryRetain` | Keep intentional saving and retry evidence. Do not count the three run artifacts as reflection. Their value as recall candidates is unestablished; distinguish retaining evidence from offering it to the model. |
| `MemoryRecallJudge`, `MemoryWiring` | Keep the existing selection logic. Its missing runtime inputs are task-specific judgments and authoritative eligibility evidence. Do not implement another filter. |
| `MemoryPromote` | Keep the demonstrated revoked-ID exclusion. This does not establish a need for every second-review or publication mode. Prospecta owns durable standing; a relevance judgment cannot restore revoked authority. |
| `MemoryReflect` | Keep the evidence-bound candidate contract. `candidatesOf` validates supplied candidates; `reflectActs` describes effects. Neither generates a lesson by itself. Automatic formulation is missing from the observed path. |
| `MemoryStage` | Defer activation. The direct save did not require a second bank. This does not establish that unreviewed automatic writes are safe; require a concrete isolation need before selecting a staging mechanism. |

**Boundary:** Lung owns intentional capture and context selection. The memory provider owns durability, scoped visibility, revision and correction. The application supplies the procedure's authority. No duplicate memory store or new learning algorithm is warranted. KR4.2 remains open: usefulness was scripted and the actual recall path did not reject the in-scope distractors.

### Operational evidence: authority, money, recovery and deployment

Read-only follow-up at `cbf47caf`, 2026-12-20. Evidence is scoped to one LAN control plane, four installed worker files and one local image. No new assignment, paid request, rollout, schema change or recovery write. These observations supersede earlier claims of fleet-wide rollout, financial settlement and a stale downstream plan.

#### What the six interactive requests establish (1.1, 1.2, 2.1, 2.4)

Joined `lung.outcome` for `q='pool'` to `pgmq.a_pool` on message ID. Assignment and subsequent wake are separate records. Wake IDs below were matched by their payloads, not inferred from adjacent numbers.

| Assignment | Worker outcome | Reported USD | Separate wake | Wake result |
|---|---|---:|---|---|
| 7808 | blocked, noProgress | 0.123994875 | 7809 | stewardFailed |
| 7810 | blocked, runFailed | unknown | 7811 | stewardFailed |
| 7812 | finding | 0.084049275 | 7813 | stewardFailed |
| 7814 | finding | 0.058824000 | 7815 | stewardFailed |
| 7816 | blocked, runFailed | unknown | 7817 | done |
| 7818 | landed, `25ae401` | 0.081267900 | 7819 | done |

**Measured:** three successful assignments, three blocked assignments, four failed follow-up wakes. Four records marked `spentExact` sum to **$0.34813605**, including a blocked attempt. The other two have no spend measurement. This is a known subtotal, not a complete bill. The earlier dashboard's six blocks covered the first four requests and their wakes. It was not six failed user requests.

**What this did not demonstrate:** the LAN database had no `lung_worker` schema, no rows in `lung.allowances` or `lung.allowance_ledger`, and no matching `lung.items` for these six project slugs. Project-attributed queue telemetry is real. A ledger debit, independent reconciliation, binding to an initiative or enforcement of a provider ceiling cannot be inferred. The restricted cleanroom results are a different setting. Do not combine their guarantees with these LAN outcomes.

`WorkMain.lean:245–271,357–395` distinguishes file and database profiles. The latter requires scoped funding and a reservation receipt; the file path uses provider resolution without that reservation. Both LAN projects examined had explicit `exempt` policies; `lung_acceptance.bindings` and `receipts` were empty. Exemption concerns independent assessment, not ordinary validation. `AcceptanceDispatch.workerQuery` can use the project exemption for an unbound ad hoc edit. Migration 0073 still joins on task UUID or slug, so a project-only row with null item coordinates cannot satisfy that join. This is a real difference between paths; do not loosen a required decision to make them look alike.

**Disposition:** keep the tested restricted controls. Reconcile the two admission contracts before claiming parity. Use the existing cost sources, not a second accounting implementation. `gateway/server.ts:493,594,2754,2992–2993` skips or sums missing amounts as zero in some aggregates while individual amounts can be null. An operator needs the known sum **and** missing count. No new dashboard is implied.

#### Why four replies produced four steward failures

1. `.pi/extensions/lung-delegate.ts:45–47,75,126–128` invents a `pi_…` address for `--report`, then retrieves results by item ID via `--result`. It never opens that inbox. None of the four corresponding `inbox_…` names was registered in `pgmq.meta` at review. The shell contract in [pool/README.md](../pool/README.md) requires an existing inbox.
2. The installed `lung.enqueue_outcome_wake` and `pool/sql/lung.sql:52–80` use `reply_to` as the steward address. Without a registered inbox they send the wake to the pool. The four archived wakes have the downstream project UUID but a `pi_…` steward. `ServeMain.lean:213–218` runs `lung-steward` on that wake. Pi can therefore receive a valid answer even when this unrelated follow-up fails.
3. `StewardRun.lean:358–391` accepts a nonempty steward and derives a cursor identity from project and steward if none is supplied. `StewardRun/PlanWaveTypes.lean:201` defaults a non-`steward:` name to the literal project `lung`. `StewardRun.lean:2060–2083` uses that derived slug to filter outcomes. The wake's project UUID and the selected project history disagree.
4. `importLandedPlans` at `StewardRun.lean:1661–1678` reads a plan file if the selected landed outcome has no inline plan. Archived message **2154** (`plan-I-01-25-retry`) belongs to **Lung**, not Prospecta, by both project slug and UUID. For comparison, the two implementation tasks had no explicit reply address, received `steward:prospecta` wakes and both wakes completed, even when 7816 itself failed.

**Disposition:** fix address handling, not historical data. A result client that reads by ID does not need a fabricated inbox. A non-steward address must never implicitly choose another project's history. Preserve real inbox delivery and legitimate missing-plan errors. Do not clear 2154, reset a cursor, hide the symptom in the UI or retry a successful assignment. `gateway/server.ts:2479–2482` filters standard steward envelopes, not `outcome:pi_…` failures. The source trace and archived records explain the observed failure; they do not demonstrate a repaired run or establish that other projects' data was changed.

#### Recovery is not one operation (1.2.2 and 2.2.4)

| Path | What exists | Boundary of the claim |
|---|---|---|
| Interrupted tool call | `RecoverPlan.lean:48` settles interrupted calls without rerunning them and reports unknown external effects. | Does not inspect the recipient or prove it is safe to retry. |
| Mechanical project failure | `StewardRun.lean:1517–1559` matches the item, records repeated incidents and checks retry identity before creating a retry. | This branch depends on a matching planned item. None of the six ad hoc requests had one. A fresh Captain submission is not automatic healing. |
| Lost lease or report | `pool/sql/lung.sql` reaps exhausted deliveries. The isolated `0077f835` exercise retained a hold despite a blocked queue result and a published commit. | The fixture operator checked the recipient and settled. No automatic effect reconciliation or live meter follows from that test. |

**Disposition:** keep distinct protections for duplicate execution, duplicate scheduling and duplicate charges. Do not add an investigation lifecycle to paper over a misrouted wake. The missing outcome is a justified retry or stop after checking the recipient, not more retries.

#### Installation and image evidence (2.4.2 and 3.1)

- **Fleet:** four loop services were active, with the same checkout revision. Three installed `lung-work` files shared SHA-256 prefix `a917ed3bcd08` and contained the project-exemption fallback SQL from `f3d5094e`. The fourth (`bd5493fb9178`) contained only the earlier per-item query. A Git update failed in the previous rollout. This is concrete installed-file drift, not proof of the exact source revision or of which binary every process used. The successful edit proves one path, not uniform eligibility. Verify the installed artifact and the same admission case on the outlier before claiming convergence.
- **Container:** inspected local image `5e2e8fb6da48` with networking disabled and no mounts. It has `lung-work`, `lung-serve` and the `lung-entrypoint` entrypoint. The image has no `LUNG_TOOL_ROOT` setting, `scripts/task`, `pool/repo-cache`, `mise` or `bwrap`. `WorkMain.lean:271` requires an absolute installation root for database profiles, `WorkCalls.lean:56–57` names the launcher and cache helper, and `WorkLaunch.lean:36` uses `mise exec`. A supplied environment variable alone cannot install the missing files. This explains why running `lung-agent` directly is insufficient. It does not establish which isolation backend a given deployment needs.
- **Build:** `cloud/worker/Dockerfile` conditionally verifies Lean and pgroll only when hashes are supplied and requests `pnpm@latest`. A successful build is not evidence of a reproducible or signed image. Keep 3.1.1 partial until the actual image worker handles a bounded assignment without borrowing a checkout. Keep release reproducibility separate.

### What the import scan really tells us

The original 35-file list counted direct importers, omitted nested modules and mixed proofs, entry points and runtime code. A second, read-only **source import** walk at the baseline, after `scripts/gen-aggregates.sh`, followed conventional line-start Lean imports transitively from `lakefile.lean` roots. The operational group is `lung-agent`, `lung-orchestrate`, `lung-queue`, `lung-steward`, `lung-work`, `lung-serve`, `lung-dispatch`, `lung-protected`, `lung-judge-report`, `lung-telemetry`, `lung-onboard`. The comparison adds skeleton, simulation, checks and footprint. It found:

| Namespace | Operational import path | Additional comparison roots only | No path found from these roots |
|---|---:|---:|---:|
| `LungSpec.*` | 306 | 8 | 56 |
| `Lung.*` | 91 | 66 | 2 |

These are **not** counts of used or dead functions. A text walk can miss import syntax and generated or external consumers. An import can serve only a proof. A check may be a required product boundary. SQL, shell, UI, standalone Lean commands, generators and downstream imports need separate inspection. `LungSpec.lean` as an umbrella library is not an executable. None of these counts authorizes deletion.

Here are all 56 spec candidates with no path found, grouped by the question they should answer. Names omit `LungSpec.`. Their presence in a group is not a decision to implement them.

| Story | Modules | Decisive comparison |
|---|---|---|
| 1.1 | `Authz`, `GrantNarrowing`, `IdentityDb`, `ScopeGraph`, `SecretDeposit`, `DispatchProviderGate` | Which checks actually bind the login, project, provider and child process? Compare to database and broker decisions. |
| 1.2, 3.3 | `Delivery`, `Laws`, `Ledger`, `Liveness`, `OrchestrateResume`, `Verify` | Separate proof obligations and independent checker roots from missing recovery behavior. |
| 1.3 | `AutonomyClass`, `ImpactJudge`, `ImpactLearn`, `ImpactReplay`, `ImpactShadow`, `ImpactShadowRun`, `ImpactTelemetry`, `ImpactWindow` | Can one recorded outcome alter a subsequent decision within authority? Compare shadow-only evidence with the acting path. |
| 2.1–2.3 | `Capacity`, `ClaimPlan`, `FeatureDagPlan`, `GateProgress`, `KeyResults`, `Lanes`, `Orientation`, `PlanningOntology`, `SendId`, `SendTool`, `StatePort` | Compare compiled plan selection, inboxes, database constraints, skills and actual assignment delivery. |
| 2.2, 2.4 | `Alerts`, `GoalsProjection`, `Incident`, `IncidentSignature`, `InvestigationBrief`, `Metrics`, `StewardRun.BlockedDigest`, `Triage`, `TriageWake`, `Ui.Oversight` | Does a failure reach exactly the right operator or automatic repair? Check generated views and UI consumers. |
| 3.1, 3.3 | `ReleaseManifest`, `ScoreboardFormat` | Check standalone release and scoring commands before inferring absence. |
| 4.1 | `Attachments`, `BeatPolicy`, `ChannelRouter`, `ChatSession`, `PresenceBlackboard`, `PresenceChannel`, `VoiceChannel` | Follow one real turn through channel, native process and durable state. Distinguish reference models from active adapters. |
| 4.2 | `MemoryHealth`, `MemoryMeasure`, `MemoryPort`, `MemoryReflect`, `MemoryShadowGate`, `MemoryStage` | Compare intended recall and reflection with actual authorized reads and writes, including provider failure. |

The other eight specs (`CachePort`, `CharterDb`, `Deployment`, `DeploymentManifest`, `Gateway`, `HoldsRunsDb`, `SkeletonPlan`, `Tenant`) appeared only through comparison roots. The two implementation candidates were `Lung.Decisions` and `Lung.IdentityDb`. A suite that checks an adapter is not evidence that production selected it. Equally, a library or theorem need not have a runtime caller to be valuable.

### Agent, identity, channels and verification: where decisions actually run

Source review at `d376e7df`, plus read-only LAN counts on 2026-12-20. These are architectural findings, not fresh runtime tests. A dependency is not evidence of a particular invocation. Conversely, absence from the Lean executable graph does not imply that the user experience is absent.

#### Two agent loops, not just two transports (1.1.4, 3.2.1, 5.2.1)

| Question | Native agent | Gateway steward chat |
|---|---|---|
| Who runs the turn? | `CoreMain.lean:555` enters `CoreMainRead.ioMainNdjson`; ACP `runAcpSessionTurn` binds a session to the interpreter. `Interp.lean:79–103` uses `InterpStep` for tool calls, batches and the drive loop. | `gateway/server.ts:5933` and `ui/src/lib/server/edge-gateway.ts:1350` both call `ui/src/lib/server/chat-runtime.ts:389`. Its own loop builds messages, calls `/chat/completions`, interprets tool calls and emits a terminal event (`439–516`). It is not forwarding the turn to `lung-agent`. |
| Who supplies tools? | `Roles.lean:111–154` assembles ports, including MCP discovery. ACP filters the exposed tool array and regenerates declarations in `CoreMain.lean:233–243,317,348`. `Ports.lean` binds the Python, finish, report and host gateway clients. | `chat-runtime.ts:414–428,543–671` uses profile and available callbacks. `db_query` is read-only; `submit_work`, `set_initiative_status` and blackboard writes are not. The comment describing the whole batch as read-only is inaccurate. |
| What result is guaranteed? | A configured agent can run tools and record a journal. `scripts/test_acp.sh` and `test_mcp.sh` exercise declaration filtering and tool interaction. Check the actual effect, not just the visible tool list. | Chat can emit `answered` when there is no tool call, including a fallback for missing content. That is not an accepted task outcome. Native journal, money and interruption guarantees cannot be transferred to this path by analogy. |

**Concrete divergence:** LAN `submitWork` (`gateway/server.ts:5944–5975`) requires concrete paths, treats research as a file deliverable and sends a queue body. Edge `submitWork` (`edge-gateway.ts:1417–1439`) constructs a different payload for `lung_gateway_command`. File separators, class and completion text differ. The Pi report route instead requests text without publication. Some differences are appropriate for different deliverables. Compare the **same** request at the receiving queue before calling the adapters equivalent or replacing one. Neither standard implementation string ('implemented cleanly, zero warnings, Tier 1 green') captures the user's specific acceptance criterion.

**Disposition:** keep channel presentation, streaming and the working tool ports. The native Lean execution path is authoritative. The shared TypeScript turn loop is a second implementation even when its answers agree. Preserve each required client behavior through the generated core before retiring the corresponding duplicate. Do not delete the chat runtime on the assumption that the native client already handles all its ports. Do not extend a second planner, budget or retry policy inside it.

#### One common tool turn: database status (`4fa92fd3`)

**Question:** Can an operator get the same job state without a second database read? Asked “What is the state of the job?” with one scripted `db_query` call (`select state from jobs;`) and a fixed final response. A disposable, network-isolated PostgreSQL container held one row, `ready`. A reader login had SELECT on that table. Recorded each `psql` invocation, the result in the next primary-model request and the emitted events. No production database, worker, or paid inference. The experiment exercised the LAN callback directly, not a browser, authentication, or the edge RPC.

| Turn path | Primary / status model calls | SQL executions | Observed result |
|---|---:|---:|---|
| Compiled `lung-agent chat` with the database tool enabled | 2 / 0 | 1 | `ready` in the tool response; typed call and result, assistant message, answered turn |
| `runChatTurn` with LAN `runReadOnlySqlForChat` | 2 / 2 | 2 | Same row, trailing newline trimmed; status and thinking events, assistant message, answered turn; no separate tool events |
| Same `runChatTurn` with a temporary callback invoking `ToolPorts.dbQueryPortM` | 2 / 2 | 1 | Same SQL arguments and tool result as native; gateway event stream byte-identical to the preceding case |

`gateway/server.ts:526–545` first uses `runPsql`, which expects JSON. The plain text `ready` is not JSON. The fallback executes the statement again using aligned output rather than formatting the first result. The two executions need not observe the same state. This example does not imply two reads for JSON-valued results. The gateway also calls the status model twice but emits only the two primary calls' usage in this trace; no actual cost was measured.

**Controls and limits:** an initial trial of the temporary callback failed to compile because its fixture inferred `BaseIO` instead of `IO`. The scripted answer still said ready with zero database calls. After fixing the fixture, the comparisons above included the actual invocation and the exact returned tool payload. The final answer alone is not evidence. The substitute ran Lean via `lean --run` for comparison only; it is not a shipping bridge.

**Retired in the LAN source path:** the duplicate transaction wrapper and format-dependent retry. `lung-queue chat-query` reads tool arguments on stdin and runs `ToolPorts.dbQueryPortM` with the gateway's inherited connection and configured client prefix. Deploy the matching queue binary before restarting the gateway. Output uses quiet, unaligned tuples, not aligned headers or JSON pretty printing. The theorem `dbQueryPortM_run_once` describes one runner invocation, not database permission enforcement. In isolation, POST `/v1/commands/send_chat` with a scripted model and a disposable PostgreSQL reader returned the plain value, JSON value and database error to the next model request, each with one client invocation. Session metadata was simulated. No live deployment was tested. The edge gateway's actor-bound RPC is a distinct boundary, not permission to replace it with a local database process. This comparison does not justify replacing the whole chat loop or removing status updates.

Two smaller distinctions matter for cleanup. `Roles.lean:133` consumes the host gateway **client** via `Ports.lean:49`; `HostGwPort.lean` includes a host-side loopback conformance suite. An exercised client is not proof of a deployed host service. `impl/Lung/Decisions.lean:17–27` wraps `PoolQueue.decisionsPorts`; the CLI already calls `DecisionsRun` via `PoolQueue.lean:297,432–433`. The wrapper is a removal candidate, not the decision-record capability. Check standalone imports and public consumers before removal; retain the CLI and its boundary coverage.

#### Identity and consent are different questions (1.1.3, 4.1.1)

- **Who is asking?** The edge gateway resolves the authenticated actor and checks approval (`edge-gateway.ts:195–230,819`). Telegram calls `lung_channel_resolve_principal` (`cloud/channels/telegram/src/index.ts:480,567,584`). Voice has a distinct actor and profile path, including a verified SIP step-up (`cloud/channels/voice/agent.py:229,349`). An address or a chosen profile alone is not consent.
- **Which agent acts, and with what scope?** The worker's addressed launch uses `WorkMain.lean:153–160,241`, mesh data and `Addressing.route`. `impl/Lung/IdentityDb.lean` describes a separate unwired reader for agent profiles, identities and scope assignments. `Instances.lean` indexes running processes and journals, not human authority. Do not treat these as interchangeable identity stores or delete the reader merely because a login works.
- **Can the grant be withdrawn?** A principal check, a project membership check (`edge-gateway.ts:1041`), an agent tool filter and a publication authorization answer different questions. This review did not observe one withdrawal propagating to an already active client and the ultimate operation. Keep those checks. Before proposing more, trace one permitted action before and after withdrawal against the same resource, with a still-authorized control. No new identity subsystem follows from this gap.

#### Presence, channels and continuing beings (4.1, 4.2, 5.3)

The LAN snapshot contained **5 chat sessions, 206 chat events, 1 channel link and 0 voice calls**. None of `lung.agent_beats`, `lung.inter_agent_mail` or `lung.utterance_log` from 0055 resolved there. This is not a census of downstream or independent beings deployments. Do not infer end-to-end continuity from stored events, or conclude voice is unused elsewhere.

- `cloud/channels/voice/agent.py:77` and `cloud/channels/telegram/src/index.ts:364–378` choose between steward chat and an application message endpoint. The application supplies the latter. Preserve working media and transport behavior; verify who handles a message before attributing it to the native agent.
- `cloud/channels/presence/presence.py:42–49,102–119` interprets text markers to choose silence, speech or escalation. In the escalated branch it writes a situation document before speech. This is a decision and a memory effect, not audio transport. No production invocation was established. Do not claim reflective retention or enable automatic writes on this evidence.
- `LungSpec.ChannelRouter.routeUtterance` and `ui/src/lib/server/channel-router.ts:50` describe parallel routing logic. No call to the TypeScript function was found outside its definition in the examined first-party gateway, UI, cloud or script sources. Nor did the executable scan establish a native caller. Treat these as unconfirmed designs until an actual delivery path or consumer requires them. The stop is one authorized turn, not wiring all of 0055.

#### How far verification reaches (engineering objectives 3.3)

| Evidence | What to keep | What not to infer |
|---|---|---|
| `impl/Lung/Http.lean:23–34` binds `HttpExchange.run` to C open, write, read and close operations. `lakefile.lean:67–73` links the agent with TLS and a main wrapper. | Executable Lean transport control and the explicit native boundary. | A verified controller is not verification of the socket, TLS library, compiler or process teardown. A hosted executable is not a freestanding WASM image. |
| `impl/Lung/Python.lean:22` embeds `guest.py`; the executor runs a Python guest. | Separate the supported user tool language from decisions in guest and launcher glue. | Compiling the host does not eliminate interpreter dependencies. Removing all Python would remove an existing tool unless its contract is preserved. |
| `scripts/cgate.py:32–36` starts at named System, Steward and Chief symbols. The tracked baseline lists 374 allocation sites and zero panic sites in its measured modules; the allocation target is 323. | Preserve the controls and compare a like-for-like closure. | Baseline counts are not fresh measurements, hot-path allocations per request, or coverage of every shipped binary. Reconcile historical roots with current callers before interpreting progress. |
| `.land/areas.json`, `.land/land.conf:12`, `scripts/tier1.sh:80–85`, `scripts/scoreboard.sh:132–133` | Distinguish selected pre-push checks, full release-candidate checks, and advisory scores. | A floor notice alone does not fail the scorecard. Independent Rust replay is conditional on `LAND_RC=1` **and** `nl-fast` being installed. A green ordinary landing does not certify that replay. Require actual run evidence before claiming it. |

The main overstatement was in our own public description. The README now distinguishes the intended single core from the two observed turn implementations, and the verified functions from their deployment assumptions. No check, proof, pin or threshold was removed.

## Proposed corrections, in order of consequence

This is the finite review list, **not live assignments**. Each row reuses an existing story. First reconcile the observed problem; do not commission every possible follow-up. Separate decisions requiring owner or deployment authority from reversible repository changes.

| Order | Story and disposition | Smallest correction | Evidence that ends the correction |
|---|---|---|---|
| 1 | 2.2.3, 2.4.1 · simplify | Stop manufacturing a reply inbox for a client that reads by ID. Prevent an invalid steward address selecting a different project. Preserve real inboxes and missing-plan errors. | Replay the captured downstream case: one answer, no unrelated plan import, plus a genuine steward wake still processed. No historical deletion. |
| 2 | 2.4.2, 1.2.1 · restore | Reconcile the installed worker outlier with the intended fleet version, subject to rollout authority. | Installed file and actual admission for the same ordinary case agree; required review still holds. Git HEAD alone is not a pass. |
| 3 | 1.1.2, 2.4.1 · correct | Distinguish reported, unknown and settled spend using existing sources. Do not imply a ledger where none was deployed. | The six-request example shows four priced, two unknown and the correct subtotal; blocked wakes do not count as failed assignments. |
| 4 | 3.1.1, 5.6.1 · correct claims | Separate the agent smoke from worker readiness and identify downstream changes before any vendor overwrite. | Completion evidence states exactly which process ran. Each differing consumer file has a preservation decision before an upgrade. Do not perform an upgrade for this review. |
| 5 | 2.2.1–2, 1.3.2, 4.2 · reconcile historical commitments | Compare the three named examples with current callers. Keep working dispatch, learning evidence and memory ports. Identify any missing behavior explicitly rather than wiring every orphan. | Owner accepts the disposition for the conflict case, feedback pair and corrected lesson. No closed claim without a demonstrated result; deferred gaps retain their consequence. |
| 6 | 1.1.3, 3.2, 4.1, 5.2 · consolidate | Trace one shared chat tool decision from both gateways to the effect. Reuse the Lean/VBM definition, not a port of its logic. Retain transport and presentation. | Both clients exercise the same generated decision for the agreed case, the old decision is removed, and the observed effect still meets the story. If a required port is missing, record the specific blocker and stop. |
| 7 | 3.3 · subtract | Remove only confirmed redundant wrappers and stale claims. Keep proof-only obligations, supported tools and independent controls. | Named consumers still work, relevant checks pass and each removed artifact has a demonstrated replacement or no remaining obligation. No deletion quota. |

Stop there. These seven decisions do not authorize new features. The import inventory is supporting evidence, not a queue of 56 tasks. The retrospective remains open until dispositions are agreed; this pass closes the initial evidence collection, not every correction.

## How the retrospective ends

For each disputed capability, compare the intended user outcome with what an actual caller does. Cite the controlling source, actual implementation and decisive observation. Where they differ, choose **keep**, **wire** an existing specification, **complete** missing promised behavior, **consolidate**, **simplify**, **remove**, or **explicitly defer** with the consequence. Record **unresolved** where evidence is absent; do not silently count that as either complete or removable. A promised capability may need restoration even if its original implementation should be discarded.

Use the historical mistakes as counterexamples to our own practice:

- Would a question have required a separate lifecycle if we had first tried the existing worker with a text result? No. The later ordinary path is the positive control.
- Would two funding designs have survived a comparison of concurrent work and the shared allowance ledger? They should have been compared before either became a new authority.
- Would a directory touch or a completed initiative prove the planner or learning loop worked? No. Require the conflict or decision that changed, not the artifact.
- Would an agent-only container smoke establish a deployable worker? No. Name the entry point and recipient in the story.
- Would missing migration evidence justify pruning? No. Unknown deployment state remains unknown until observed.
- Would a rare failure automatically justify more machinery? No. Preserve the failure, compare recurrence, consequence and alternatives, and stop at the original outcome.

**Review boundary:** this draft inventories objectives, stories, known mismatches and open evidence. It is not a line-by-line verdict on 361 commits, a deployment census, or a claim that every module has been adjudicated. Before database entry, agree which outcomes are commitments, which are future ambitions and which historical claims need correction. Before cleanup closes, every disputed area above must have a supported disposition, approved removals must preserve the relevant user journeys, and completions must match evidence or be explicitly deferred. Do not turn the open questions into a backlog by default.
