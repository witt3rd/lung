# Lung product reconciliation and historical evidence

**Historical baseline: `4dcdc41d`.** See [user stories and acceptance scorecard](../USER_STORIES.md) for the objectives, story IDs and current delivery brief. This review does not authorize implementation, migration, deletion or rollout.

**Lung · Prospecta · Beings:** [shared memory wire and fixtures](memory-wire.md). Negotiate by revising that record directly, not by sending handoffs through the owner.

## Downstream evidence before deciding what belongs upstream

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

### Stop at value (2.2.2)

**Failed paired replay, 2026-12-21 UTC.** At `0e44273b`, ran the compiled `lung-steward` (SHA-256 `b419b3c419ba36f4db73196cfccf76be3cf65dc2f2fe8ec5ac00b4891f16d975`) and `lung-queue` against two fresh disposable PostgreSQL fixtures based on `scripts/test_steward_plan_submit.sh` (including 0043, 0046 and 0054). Each had one active initiative at `plan_items`, one open deliverable and one ready item with the same slug, `publish-state`. The deliverable's `done_when` required the file `result` to contain exactly `ready`. No paid worker, real publication or live database was involved.

A timer wake dispatched the ready item once. In each scratch repository the fixture committed a different value, compared the committed bytes against the expected bytes with `cmp`, and supplied the same typed `landed`/`verified` queue outcome with the respective real commit SHA. This simulates a successful integration check, not product acceptance. The independent comparison was an observation, not an input to the steward. Processed the emitted outcome wake, then a fresh timer wake.

| Recipient at commit | Independent result | Runtime mark | Initiative after outcome | Additional plans on outcome / timer |
|---|---|---|---|---|
| `ready` (`52243f9`) | Pass | verified | active, next step none | 1 / 0 |
| `pending` (`43d39a1`) | Fail | verified | active, next step none | 1 / 0 |

Both runs retained one mark and one queued `plan-init-demo-0`. The unsuccessful deliverable was incorrectly marked landed. The successful case had already commissioned unnecessary work. A quiet later wake did not undo it. An earlier timer-only comparison produced the same result; the paired run above used the actual outcome wake with fixture budget, slots and registered inbox.

1. **First lost distinction:** `StewardRun/Sql.lean:84–99` reads initiative and item metadata without the checklist criterion. `StewardRun.encodePoolBody` (`:661`) sends `implemented cleanly, zero warnings, Tier 1 green` in both cases. Sharing a slug did not carry the business requirement.
2. **Unsupported conclusion:** `recordLandedDeliverables` (`:1768–1805`) and `buildLandedMarkCall` (`:1094–1105`) use the item slug, SHA and commit summary to request a verified `tier1_script` mark. No result of the named acceptance check enters that call. Migration 0046 updates the matching checklist entry. The existing stamping test checks this transition, not whether the deliverable works.
3. **Stale planning input:** migration 0043 sets `next_step` to `none` when the checklist is done; it does not complete the initiative. The steward retains the initiative list from before recording the mark (`:2109–2115`) and uses it for planning (`:2182–2208`). Refreshing that list alone would also suppress work for the false positive. Correct the evidence handoff before relying on the stop.

#### Same landing, different gate evidence (`978b67ae`)

Replayed the example with the compiled steward (SHA-256 `6fd8e87ae15f63101905951ac53b5f6d250924aaa5dc27630dad0c75139c4d16`), queue, a local Git fixture at the identical commit `f84b83f23e8b81a594da102193ab6d6d75c582af` and fresh disposable PostgreSQL per case. One active initiative, one open `publish-state` deliverable and one same-slug item. Criterion: `The recipient returns exactly ready`, verifier `http_route` at `/state`. Submitted the same landed outcome each time. Before processing its outcome wake, used the 0046 RPC to supply a synthetic gate mark or no mark. This tests evidence handling, not a live HTTP verifier or its issuer authentication.

| Gate evidence | Checklist before wake | After wake | New plans on outcome / next timer |
|---|---|---|---|
| Verified | Landed, linked to gate | Landed, link replaced by runtime verification | 0 / 0 |
| Failed | Open, failed mark recorded | Landed, linked to runtime verification despite failure | 1 / 0 |
| Absent | Open, no mark | Landed, linked to runtime verification without evidence | 1 / 0 |

All three worker claims carried the same generic engineering instruction, not the criterion. Every initiative remained `active` with `next_step = none`. Original gate rows survived; the **checklist pointer** changed. The failed and absent cases are distinguishable in the database but not in `buildLandedMarkCall`'s inputs. `DeliverableMarks.failed_mark_preserves_deliverables` covers a failed mark alone, not the subsequent independent runtime assertion of success.

**Blocking distinction:** In a fourth control the 0045 setter changed the requirement to `The recipient returns exactly published` after dispatch. A delayed pass for the earlier requirement, supplied with the same initiative, deliverable ID, verifier kind, reference and commit, marked the revised checklist landed **before the steward even ran**. Neither `DeliverableMarksSql.RecordMarkCall` nor the 0046 RPC requires the criterion revision the verifier actually evaluated. A current pass and stale pass can therefore be indistinguishable. The publication policy revision in 0056 does not itself identify the deliverable criterion. Do not infer currency from arrival time, parse `detail` or treat a SHA as a requirement revision.

The missing fact is an authoritative binding between the assessed criterion at dispatch, the verifier's observation and the current deliverable at the moment of marking. `InstancesRead.progressVerdictM` supplies timing and liveness to `AgentProgress.stateOf`; activity cannot supply that fact. Stop before changing authority or schema. Neither preserving `done_when` text alone nor refreshing the planning snapshot would repair this acceptance failure.

#### Delivery without acceptance

Repeated the three `978b67ae` trials with the compiled steward wired to `recordLandings` (spec `c8275fea`), same fixture commit and synthetic gate inputs. Each outcome wake recorded one delivery; the following timer recorded zero. A verified gate mark remained the sole mark and the checklist still linked to the gate; neither wake commissioned a plan. A failed mark remained the sole mark, and absent evidence stayed absent. Both checklists stayed open with no verification link, each with one pending plan from the outcome wake. All initiatives remained active.

`landing_only_records_delivery` checks the exact two-effect trace for a concrete verified landing. The steward no longer has a mark-writing port. `scripts/test_steward_plan_submit.sh` checks the stored Git delivery, absence of marks and open checklist, then a separate gate mark, its link and the stop-planning trigger. This does not validate gate authority, repair old marks, bind criterion revisions, change the generic instructions or establish whether further planning is justified. No deployment.

#### Which deliverable does the item serve?

At `dfcd7059` the one-item example happened to share its slug with the only deliverable. To test whether that identifies the intended target, held the item (`publish-state`, `Handle state`, file `result`) and two open deliverables constant in two disposable databases. Submitted one plan per database through 0054, supplying extra item fields `deliverable_id` and `done_when` from a different checklist entry each time. These fields are probes, **not** part of the supported plan contract.

| Intended target | Supplied criterion (JSON string) | Compiled steward → queue claim |
|---|---|---|
| `publish-state` | `"Return \"ready\".\n  Keep punctuation!"` | `implemented cleanly, zero warnings, Tier 1 green` |
| `audit-state` | `"Retain receipt."` | Same generic instruction |

Both calls inserted one item. Apart from generated IDs and timestamps the stored item rows were identical. `StewardRun/PlanWaveTypes.lean:79–86,108–118` carries neither field; 0054's item insert stores `initiative_id` but neither the target nor its criterion. `decodeItemRow` initializes `Backlog.Entry.doneWhen` to empty and `encodePoolBody` supplies a constant. `WorkItem.decodeFields` can read a criterion, but the loss precedes that boundary. No worker was started.

The missing fact is which checklist entry the planner assigned to this item. Slug equality would select the wrong criterion in the second case. A single open entry also need not describe every supporting task. `FeatureDagPlan` already distinguishes item slug from `deliverableId`, but is not the running plan contract. Stop before inventing an association or changing the database. Binding the target would not by itself establish which revision a verifier assessed.

#### Bound assignment replay

With migration 0078 in disposable databases, repeated both assignments above using the same slug `publish-state`. The plan now stores the explicit `deliverable_id` under the item's initiative. The steward looks up the checklist, not the planner's supplied criterion text. Both queue claims and `lung-work`'s saved orchestrator prompts carried the respective criteria above, including the quotes, internal newline and indentation. The orchestrator was a fixture, not a live model. A missing ID and a conflicting resubmission were refused. No live migration, historical backfill or acceptance change.

`StewardPlanSubmit.bound_criterion_exact` (`5268b756`) proves the rule over the projected candidates, not the database join. `StewardRun.decode_encodePoolBody` covers arbitrary criterion strings at the worker decoder. The existing `WorkPrompt.strip` convention still removes trailing newlines when rendering the prompt. `test_db_only_plan_wave.sh` checks worker submission of bound and unbound items; `test_steward_plan_submit.sh` checks same-wake import, claim, replay and conflict. This does not show a planner chose the right target or that a verifier checked the same revision.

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

#### Where learning reaches a decision

**4.2.1–2, 5.2.1 · source and runtime assessment, not a new dispatch.** Lung `e6ec4dea`, [Prospecta `4c86079`](https://github.com/witt3rd/prospecta/tree/4c86079), VBM `86eced2`. Apply [0076](decisions/0076-memory-is-judged-and-reflective.md#one-worker-many-contexts) before selecting a destination. Use the mechanism the beneficiary will actually encounter.

| Occasion | Use and ownership | What is connected |
|---|---|---|
| Revisit what happened | Keep the signed journal and cited archive projection. Do not substitute a later summary for the event. | `RoundArchive`, `SovereignReflection` and `QueryableMemory` support confirmed rounds, adopted prior turns and on-demand direct quotation. A projection is not the full journal. |
| Find a fact, observation or preference | Use a cited note for a retrievable observation, a versioned account for a preference that must be present in a relationship, or query the authoritative source for changing facts. | `MemoryWire.nativeMemoryCall` sends both automatic recall and explicit search as questions to `/lookup`. `MemoryRoute` limits preference publication to identity; `MemoryExperience.plan` currently supervises a project observation, not every possible result. No demonstrated cross-project preference selection. |
| Consult organizational records | The host owns the records and audience. Prospecta's `SourceSync` indexes records through views and binds source revision, person, project, date and audience in `source_refs`. | This is distinct from copying reports into notes. Lung's question lookup passes bank, questions and optional limit, not that full set of selectors. A project name is not an access grant. |
| Follow a commitment to its parties and evidence | Keep the actual commitment and decision authoritative in the application. Use scoped edges when the relation itself is the question. | Prospecta migration 0024 defines `entity_links`; `GraphView.closedSubgraph` filters nodes and edges and checks both endpoints. It operates on a supplied graph. No `/graph/view` in native `Engine.Routes.table`, though Spire Venue `84d05b7965` requests it (`prospectaKgQuery`, SP-4.3). The retired linker is not an active retrieval channel. Missing graph service is not an empty graph. |
| Resume a story or perform a duty | Hydrate current, revisable documents; use a queue or timer for an actual obligation. | `MemoryWiring` refreshes dynamic documents. Neither a narrative expectation nor a retrieved note schedules work. |
| Perform an activity | Load the applicable skill. Keep shared guidance at its source and an authorized local variation linked to its parent. | Repository skills reached an engineer in [the recorded trial](../USER_STORIES.md#supervised-reflection-and-correction). This does not establish effective revision selection across banks; see below. |
| Determine whether advice helped | Distinguish recall, use and verified benefit. Preserve harmful evidence too. | Prospecta has `/feedback`, `/accounting` and Dream maintenance. Lung's ordinary memory calls do not report a downstream use verdict. A recall receipt is not evidence of use. |

**Observed worker banks.** Read-only counts: one active document in `lung-class-worker`, seven in `lung-domain-lung`. Across the two, 455 `considered` and 455 `recalled` feedback rows, no `used`, `verified` or `harmful` rows. No document heads, source references, entity links or epochs in these two banks. Both recent engineering journals received one plus seven records; the timeout worker's explicit search also returned one plus seven. This says what these banks contained, not what Prospecta can store or whether the records helped. Do not infer that a role needs every project report.

**Concrete selection gap (SP-4.4).** Four fresh compiled Lung `2590505c` processes, isolated homes, scripted HTTP document provider and loopback model, same request and `skills/estimate/SKILL.md` path. Base alone supplied only the base marker. Base plus project A supplied **both** base revision 12 and local revision 1 in either bank order. Base plus B, which had no local version, supplied only the base marker. `MemoryWiring.docGetRequests` requests each path from every bank; this is transport, not inheritance. No membership or service enforcement was tested here. Prospecta's [specialist handoff evidence](https://github.com/witt3rd/prospecta/blob/4c86079/USER_STORIES.md#specialist-handoff--blocked-on-assignment-authority) independently distinguishes saved heads from resolution.

**Next decision:** for one existing specialist skill, have the application supply current assignment authority, Prospecta resolve the authorized snapshot with the pinned `VbmMemory.Procedural.resolveProcedure`, and Lung load one effective revision. Show that A uses its improvement, B retains the base, and a stale parent, withdrawn access or unavailable store cannot silently select another version. Do not use bank order, concatenate competing instructions, or invent a second resolver. This does not require a graph endpoint.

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

#### Resource retirement (3.4.1)

On 2026-12-21 UTC, compared two runs of installed `lung-work` (SHA-256 `a917ed3bcd083fe9081edf0f5a43594e042777dc126ec9213cd57b83d5b6e7e5`) on one build host. Used the disposable foreign repository and simulated external services from `scripts/test_work.sh` at `d341afbf`. Git and the worker were real; the orchestrator reported synthetic success. This is a lifecycle test, not publication evidence.

| Observation | Extra registered worktrees | Run scratch | Run records |
|---|---:|---:|---:|
| Before / after successful run | 0 | 0 | 0 |
| Interrupted after `git worktree add` | 1 | 1 | 1 |
| After `lung-work reap interrupted` twice, both exit 0 | 1 | 0 | 0 |

The fixture paused the child's `git -C <work> rev-parse HEAD` and killed only its own worker. At that point the run record contained project, repository, branch and scratch, not worktree path or base. `WorkMain.lean:300–322` records those last fields only after the Git read. `WorkRun.steps` omits worktree removal when `hasWork` is false; the final removal of the run record leaves a second reap without the ownership information. The directory still existed, was clean and at the original base. The unlanded branch is intentionally retained, not the leak. A clean checkout in this fixture is not permission to remove arbitrary pre-existing paths.

The successful run's evidence, including its journal, survived both reaps. Docker container, volume and image ID sets were unchanged; neither job created any. That does not test Docker cleanup or establish ownership of historical resources. The temporary repository was discarded after observation. No live assignment, historical cleanup or paid inference.

**Corrected replay (spec `b154d777`, worker SHA-256 prefix `59092783d904`).** The worker records the foreign path by atomic rename after a successful add, before reading HEAD. The same interruption now left a `work` field. Reap removed the clean checkout and its Git registration, scratch and run record; a second reap left the same inventory. The unlanded branch and previous evidence remained. Normal success again returned to baseline. In `scripts/test_work.sh`, an untracked file caused non-forced removal to fail with a diagnostic and exit 2. The file, scratch and run record survived. After moving the file to safety, retry succeeded without disturbing a dirty sibling checkout.

`cleanRemoval_exact` binds the non-forced command to the expected path and observed branch. Git checks cleanliness. This covers a process interruption during HEAD lookup, not loss of power, interruption inside Git before the path handoff, or every teardown failure. The previous installed-binary result stands until rollout.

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

Two smaller distinctions matter for cleanup. `Roles.lean:133` consumes the host gateway **client** via `Ports.lean:49`; `HostGwPort.lean` includes a host-side loopback conformance suite. An exercised client is not proof of a deployed host service. **Removed:** the unused `Lung.Decisions` wrapper. No import or call was found in Lung or the six related source trees checked. The CLI already calls `DecisionsRun.runDecisions` and `runImport` through `PoolQueue.decisionsPorts`. The decision-record capability, its proofs and the PostgreSQL boundary suite remain.

#### Identity and consent are different questions (1.1.3, 4.1.1)

- **Who is asking?** The edge gateway resolves the authenticated actor and checks approval (`edge-gateway.ts:195–230,819`). Telegram calls `lung_channel_resolve_principal` (`cloud/channels/telegram/src/index.ts:480,567,584`). Voice has a distinct actor and profile path, including a verified SIP step-up (`cloud/channels/voice/agent.py:229,349`). An address or a chosen profile alone is not consent.
- **Which agent acts, and with what scope?** The worker's addressed launch uses `WorkMain.lean:153–160,241`, mesh data and `Addressing.route`. `impl/Lung/IdentityDb.lean` describes a separate unwired reader for agent profiles, identities and scope assignments. `Instances.lean` indexes running processes and journals, not human authority. Do not treat these as interchangeable identity stores or delete the reader merely because a login works.
- **Can the grant be withdrawn?** A principal check, a project membership check (`edge-gateway.ts:1041`), an agent tool filter and a publication authorization answer different questions. This review did not observe one withdrawal propagating to an already active client and the ultimate operation. Keep those checks. Before proposing more, trace one permitted action before and after withdrawal against the same resource, with a still-authorized control. No new identity subsystem follows from this gap.

#### Identity adapter disposition (`5f10ff69`)

**Retain for the database transition in [0080](decisions/0080-state-lives-in-the-database.md), but do not activate as a replacement for mesh boot.** No runtime importer of `Lung.IdentityDb` was found in Lung or the six related checkouts examined. Unlike the removed decisions wrapper, this adapter provides a distinct typed database read and import path. The LAN tables `agent_profiles`, `identities` and `scope_assignments` each contained zero rows at review. Existence of those tables does not establish adoption.

| Boundary | What actually selects behavior |
|---|---|
| Gateway submission | `gateway/server.ts:6691` tests whether an addressed identity or steward is known. Project existence and recognition of a name are not an assignment check. |
| Addressed worker | `WorkMain.launchRoute` reads the mesh when configured. `LaunchRoute` uses the `identities` list and passes identity and profile labels into launch. `test_work.sh` checks the launch envelope, not which kit boots. |
| Agent boot | `MeshPlan.loadVarsM` uses the instance, optional pool and mesh profiles. In the `test_mesh_boot.sh` fixture, supplying the keeper instance alongside different identity and profile labels still requested `mesh-keeper-model` with Python, recall and finish. The same fixture had three instances and four profiles but no `identities` list; `IdentityDb.decodeMeshImport` succeeded with **zero** entries. That importer reads an address registry, not a whole deployment. |
| Memory | `CoreMain.lean:166` uses `LUNG_IDENTITY` for epoch attribution when present. This does not establish a profile choice, bank authorization or the right to act. |

**Disposable database comparison.** Ran the actual `Lung.IdentityDb` functions with Lean against PostgreSQL and migration 0012. Imported one synthetic reviewer with a reader profile, orientation and two banks. The importer returned both input banks; `readRegistry` returned the name, profile and orientation but only the first bank (`importMeshSql` uses `entry.banks.head?`). The assignment reader returned 0, 1, 0 active assignments before granting, after granting and after withdrawal. The registry still contained the reviewer at every step. Deactivating the identity then removed it from the registry. This is a directory lookup, not a failed withdrawal at an actual tool: the production worker did not use this adapter in the experiment.

**Consequence:** a registry match alone must not confer project authority. Do not swap in `readRegistry` as boot configuration, infer assignments from a name, or treat the importer as lossless migration. A future database-backed launch needs the appropriate active assignment and actual profile settings; the application supplies authority. Existing mesh boot (12 cases) and worker (132 cases) suites passed. No change to live access, storage or boot behavior.

#### Presence, channels and continuing beings (4.1, 4.2, 5.3)

The LAN snapshot contained **5 chat sessions, 206 chat events, 1 channel link and 0 voice calls**. None of `lung.agent_beats`, `lung.inter_agent_mail` or `lung.utterance_log` from 0055 resolved there. This is not a census of downstream or independent beings deployments. Do not infer end-to-end continuity from stored events, or conclude voice is unused elsewhere.

- `cloud/channels/voice/agent.py:77` and `cloud/channels/telegram/src/index.ts:364–378` choose between steward chat and an application message endpoint. The application supplies the latter. Preserve working media and transport behavior; verify who handles a message before attributing it to the native agent.
- `cloud/channels/presence/presence.py:42–49,102–119` interprets text markers to choose silence, speech or escalation. In the escalated branch it writes a situation document before speech. This is a decision and a memory effect, not audio transport. No production invocation was established. Do not claim reflective retention or enable automatic writes on this evidence.
- `LungSpec.ChannelRouter.routeUtterance` and `ui/src/lib/server/channel-router.ts:50` describe parallel routing logic. No call to the TypeScript function was found outside its definition in the examined first-party gateway, UI, cloud or script sources. Nor did the executable scan establish a native caller. Treat these as unconfirmed designs until an actual delivery path or consumer requires them. The stop is one authorized turn, not wiring all of 0055.

#### Living narrative boundary

[4.1.4](../USER_STORIES.md#living-narratives) extends the film work from one evolving situation to multiple stories per identity. **Keep the self-correction, not the prototype architecture.** At Continuum `21d0d96`, `scripts/watch_video_cookie.py:89–112,648–665` and `scripts/omni_shootout.py:255–277,459–478` update the same `live_situation.md` from different surfaces. The shared bridge (`81be372`) made the account available beyond the watcher. A single rewritten summary, suppressed write errors and a file copy do not establish concurrent update safety or audience confinement. The Void trials also changed history and sampling settings; they do not isolate the effect of consolidation.

- **Beings** `39b04eb`, `docs/narrative-memory-rfc.md` §§2–3 and `spec/BeingSpec/Core.lean`: preserve the rolling present, active and dormant stories, underlying experiences, entrusted visibility and diary sovereignty. Keep persona paths as configuration. Do not import fixed story counts, word budgets or a Python daemon.
- **Lung** owns the evolving account. Use the existing model judgment boundary for significance, competing explanations, links and anticipation. The verified core must preserve attribution, restrictions and revision identity. A speaker's report is not an observed event, an expectation is not a commitment, and the Being's prior summary is not independent corroboration. A situation can change without passing `MemoryExperience`'s engineering delivery or durability tests.
- **Prospecta** owns scoped persistence and revision history. Reuse versioned documents and Lung's dynamic hydration, not a store per conversation. On a stale revision, reread and reconcile against current authorized evidence; preserve unresolved disagreements. A concurrent correction must not erase an unrelated development. Check visibility before composing the update and again before use. A private explanation cannot become a public prediction. [Confined round storage](../USER_STORIES.md#confined-round-recovery) alone proves none of these cross-audience effects.

#### Native Being dependency audit

[Binding boundary](decisions/0083-lung-is-an-application-framework.md#24-native-engine-optional-python-tool). Named pass on Lung `d5aec71e` and the local Beings checkout `39b04eb` (includes the local Telegram change beyond `ed5af1a`). Source and loaded service commands were inspected separately. The latter show configured callers, not proof of every effect. No live journal, memory, schedule or permission was changed. This is not a new acceptance verdict.

**What already works without Python.** Built `lung-agent` from the Lung revision above. In a fresh `bwrap` root with just the binary, loader, runtime libraries, process/device mounts and scratch space, ran `chat --no-skills`, then a new process with `chat --continue` on the same journal and `chat-events --after 0`. With `LUNG_NO_PYTHON=1` and `LUNG_REPLY_ENDS_ROUND=1`, neither model request offered Python. Both contained the synthetic identity, current document and lesson; the second included the first answer. Two user/assistant pairs and two answered turn ends were readable. The model and memory endpoints were external loopback fixtures (`scripts/mock_llm.py`), not a live Being, real provider or proof of privacy. No paid inference. Do not rebuild chat.

**What prevents retirement.** Eight Beings entry points share a few responsibilities. Names below are relative to its `bin/`. Compare its `docs/lung-living-being-engine-spec.md` D1–D4, including the D1 correction, and `spec/BeingSpec/Core.lean` (`Visibility.visibleTo`, `contextPlan`, `canWrite`). Those laws are not evidence that deployed callers enforce them.

| Existing caller and effect | Reuse and missing contract |
|---|---|
| Active `being@lumen` runs `being_daemon.py` → `being_runtime.py`; `being_chat.py` is a client with a direct session fallback. They bind the actor, documents, journal, channel ordering, media, status and replies. | Reuse `lung-agent chat`, `ChatTrace.events`, native memory/document ports and the existing Telegram turn adapter. Bind authenticated actors to allowed context and tools, preserve channel/session identity and pending replies, and check restart without duplication. A client may render events; it must not own a second session engine. The daemon also invokes `uv run … animus embody` and directs snapshot reads through Python. Exercise configured media paths without that dependency. |
| `being-archive@lumen` runs `being_archive.py`; `being_reflect.py` also invokes it and imports its journal reader. Live `being-dream@lumen` already uses local `prospecta-cli`, although the repository template still calls Python. | Reuse the signed journal, `ChatTrace.events` and Prospecta `/epochs/put`. Reconcile existing epoch keys, partial epochs and cursors before switching writers. Do not remove the archive module while reflection imports it or restore the obsolete Dream caller on redeploy. |
| `being-reflect@lumen` runs `being_reflect.py` on new activity. `being-kin-mail@lumen` runs `kin_mail.py` with an external Python `birds-mail` transport. All three Python timers above were active. | Reuse `BeatPolicy`, queue delivery, document revision checks and the memory review rules. The local control plane lacked all three `0055` relations at inspection. Prove due-work recovery, attribution, audience confinement, no compulsory reply and no recursive reflection. The current reflection script ignores archive exit status before asserting archival success. `MemoryExperience.facts` requires a verified Git landing: reuse the learning principles, not that predicate, for lived experience. |
| `provision_being.py` seeds documents, generates a Python chat launcher and enables services; `seed_lumen.py` imports a founding transcript and handoff. These are setup paths, not evidence of recurring execution. | Use native identity and memory ports for authorized, replay-safe initialization. Keep product templates and commercial choices downstream. Preserve origin and author; never reseed an existing identity to simplify cutover. |

**Other Lung paths, not prerequisites for text chat.** `RolesRead.setupKitM` can omit the Python tool; `impl/Lung/Python.lean` embeds `guest.py` and `Jail.guestCmd` still starts CPython for that tool. Do not move required behavior into the guest. Voice (`cloud/channels/voice/agent.py` and its image), presence (`presence.py`, `tts_streamer.py`) and their policy decisions need native or conforming non-Python bindings where offered. No live use of those cloud paths was established here. `gateway/server.ts` optionally enriches remote worker events with Python. Factory dependencies include the `pool/task` and `pool/enqueue` brief logic, `pool/{pool-fold,git/fold}`, `pool/db-bootstrap`, `WorkCalls.targetsCall` → `scripts/gate-finish.py`, `scripts/task` verification and `cloud/worker/entrypoint.sh` credential/bundle handling. These are distinct from the optional guest. This list identifies source paths, not a claim they all run on every job. Keep development fixtures separate; do not delete verification to achieve an interpreter-free product.

**Historical failure at `d5aec71e` (4.1.2).** The two-turn probe sent **zero** epoch writes, both with the Beings-shaped profile and on a second fresh run with a fixture `memory_write_bank`. `BeingSession._build_env` omits that bank; `MemoryRetain.retainDue` and `Memory.archiveEpochs` require it. Independently, `QueryableMemory.epochsOfJournal` consumes `.record` turn bodies, while the real transcript used `deliver`, `llm_reply`, stored payloads and `roundEnd`. The Python archiver consumes `chat-events`, strips text and groups 20 entries, unlike the native compaction splitter. `archiveEpochs` discards the POST result. Adding a write bank is neither sufficient nor authority to retain other artifacts.

**Cutover check after `06df0829`.** [Confined round recovery](../USER_STORIES.md#confined-round-recovery) and [living narratives](../USER_STORIES.md#living-narratives) now work in the named fresh-session cases. `a41e7631` removed the old splitter and best-effort sender. Existing sessions are different:

- Exercised Beings `39b04eb` `BeingSession.send` with synthetic identity, one static document, six dynamic documents plus an actor document, loopback Responses and memory fixtures, no MCP or Python tool. The executable at the configured chat path (SHA-256 `9814e23f93f4b734a241e09a677061327967d2f57ab6fba25bc1c6e9adfec79c`), candidate `1f36f33eafabd5ce38e1df53393f1214d4aeacf19bac3bed05ad29c6bfa7c2be`, then original continued one signed journal. Cursors 4 → 8 → 12; each continuation saw the previous reply and fresh actor document. Three model requests, 22 document reads, zero epoch writes. This checks the existing wrapper, not its removal or rollback after new grants.
- Before rollback, adding `round_archive` and `story_paths` to that same unbound journal returned exit 2, no inference and byte-identical journal. This is the required `RoundArchive.aligned` refusal, not a decoder bug. The launcher currently supplies neither grant. Do not weaken the refusal, relabel past material, or reuse historical epoch coordinates. A shared storage label does not establish consent to share.
- A service swap alone cannot replace the daemon: `ServeMain.serve` is a queue tick, and `cloud/channels/telegram/lan-poller.ts` routes to a project steward, not a Being session. The running bridge also serves local chat/stream, observer and MCP clients. Preserve one channel owner and the existing duties until their actual callers work on the replacement.

**Forward handoff (`d9189eb6`, `a86387c4`).** The original chat executable above created a synthetic journal. In one rehearsal the actual `BeingSession.send` wrapper used loopback Responses; in another, both binaries ran in interpreter-free roots against synthetic model inputs and a proxy forwarding epoch writes to native Prospecta `668b87a2d200` on disposable PG16. The [explicit binding](memory-operations.md) preserved the entire signed prefix and the previous answer in the next model request. Only new turns were posted under the new session key. After the first commit lost its reply, retry left the row version unchanged, a second recovery sent nothing, and a different principal could not resume. Restart preserved the original archive row and both new exchanges. The first rehearsal of legacy readback expected HTTP success incorrectly: `allow_shared:false` refused it. A repeat confirmed denial and checked historical text, scope and unchanged row version directly at the recipient. This is not approval of any real audience.

**Live preservation boundary.** The communications daemon and Kin Mail may remain as transports; do not replace them with the project steward. Keep their event cursors, actor routing and granted MCP tools. A metadata-only inventory found all five local session identifiers represented in the archive cursor and epoch sets, plus the founding Pi import. Reflection cursors covered the non-reflection sessions. Identifier coverage does not establish turn completeness, consent or archive freshness. Preserve the original import, identity, self-authored documents, relationship documents, active and dormant stories, signed journals and sidecars, not just the latest summary. Establish the authorized audience for each prior history and reconcile pending work before transition. The Python reflection job still invokes the archiver itself: stopping only the archive timer does not establish one writer. The [cutover test](decisions/0083-lung-is-an-application-framework.md#24-native-engine-optional-python-tool) and [deployment hold](memory-wire.md#e--acceptance-boundary) still apply.

#### How far verification reaches (engineering objectives 3.3)

| Evidence | What to keep | What not to infer |
|---|---|---|
| `impl/Lung/Http.lean:23–34` binds `HttpExchange.run` to C open, write, read and close operations. `lakefile.lean:67–73` links the agent with TLS and a main wrapper. | Executable Lean transport control and the explicit native boundary. | A verified controller is not verification of the socket, TLS library, compiler or process teardown. A hosted executable is not a freestanding WASM image. |
| `impl/Lung/Python.lean:22` embeds `guest.py`; the executor runs a Python guest. | Separate the supported user tool language from decisions in guest and launcher glue. | Compiling the host does not eliminate interpreter dependencies. Removing all Python would remove an existing tool unless its contract is preserved. |
| `scripts/cgate.py:32–36` starts at named System, Steward and Chief symbols. The tracked baseline lists 374 allocation sites and zero panic sites in its measured modules; the allocation target is 323. | Preserve the controls and compare a like-for-like closure. | Baseline counts are not fresh measurements, hot-path allocations per request, or coverage of every shipped binary. Reconcile historical roots with current callers before interpreting progress. |
| `.land/areas.json`, `.land/land.conf:12`, `scripts/tier1.sh:80–85`, `scripts/scoreboard.sh:132–133` | Distinguish selected pre-push checks, full release-candidate checks, and advisory scores. | A floor notice alone does not fail the scorecard. Independent Rust replay is conditional on `LAND_RC=1` **and** `nl-fast` being installed. A green ordinary landing does not certify that replay. Require actual run evidence before claiming it. |

The main overstatement was in our own public description. The README now distinguishes the intended single core from the two observed turn implementations, and the verified functions from their deployment assumptions. No check, proof, pin or threshold was removed.

## Disposition of the original seven corrections

The investigations above describe historical snapshots. This crosswalk records subsequent evidence through `fb5968b7`. Only [the acceptance scorecard](../USER_STORIES.md#current-delivery-brief) sets current priorities. These observations come from the original runs, not a fresh independent audit.

| Original correction | Evidence and limit |
|---|---|
| 1. Misrouted replies | `d6ba3da5` / `81e3fc9b` refuse a mismatched pool outcome before spawning a steward. `cf067c48` removes the fictitious inbox from Pi. An isolated old-address replay failed; corrected ID lookup and legitimate inbox controls passed. Not every historical import case was replayed. |
| 2. Installed drift | Before rollout the outlier refused an exempt ad hoc item. At `cf067c48` all four hosts had matching nine-binary manifests, active loops and verified previous copies. Installed workers admitted the ordinary case and blocked a required override without an assessor against disposable PostgreSQL. This is point-in-time evidence, not a claim about later revisions. |
| 3. Financial reporting | `5213fb48` / `d7a100ae` replaced the LAN health calculator. For the original six assignments, the live endpoint changed from ten rows, two unreadable and $0.205262775 to six, none unreadable and **$0.34813605 known**, four priced and two unpriced. An independent SQL aggregate agreed. The browser matched the then-current 24-hour sample (12 outcomes, 10 priced, 2 unpriced, $5.403901125 known). Other cost views and billing are not certified. |
| 4. Deployment claims | The agent-only container run is partial, not a worker acceptance. The vendor comparison found a preservation risk, not permission to overwrite. No downstream release or migration action taken here. |
| 5. Historical commitments | See the four-item scheduling case, labelled learning replay and memory experiment above. Keep the corrected scheduling projection and existing learning and memory components. Production learning and reflective recall are not established. |
| 6. Duplicate execution | The matching LAN gateway and queue binary (`851fa65d`) were installed on the dashboard host. A separate local gateway instance with that binary, mock inference and disposable PostgreSQL returned the actual database response in one invocation per plain, JSON and error case. The live health endpoint and browser worked after restart. No live model turn, edge RPC parity or wholesale chat-loop replacement was established. |
| 7. Subtraction | `96e7b4bd` removed `Lung.Decisions`; all 11 decision cases passed before and after and the compiled CLI checksum was identical. `34604b5d` retained `IdentityDb` for a distinct obligation without activating it. The remaining import inventory is evidence, not a deletion quota. |

<details>
<summary>Original comparison criteria (historical, not a backlog)</summary>

| Order | Story and disposition | Smallest correction | Evidence that ends the correction |
|---|---|---|---|
| 1 | 2.2.3, 2.4.1 · simplify | Stop manufacturing a reply inbox for a client that reads by ID. Prevent an invalid steward address selecting a different project. Preserve real inboxes and missing-plan errors. | Replay the captured downstream case: one answer, no unrelated plan import, plus a genuine steward wake still processed. No historical deletion. |
| 2 | 2.4.2, 1.2.1 · restore | Reconcile the installed worker outlier with the intended fleet version, subject to rollout authority. | Installed file and actual admission for the same ordinary case agree; required review still holds. Git HEAD alone is not a pass. |
| 3 | 1.1.2, 2.4.1 · correct | Distinguish reported, unknown and settled spend using existing sources. Do not imply a ledger where none was deployed. | The six-request example shows four priced, two unknown and the correct subtotal; blocked wakes do not count as failed assignments. |
| 4 | 3.1.1, 5.6.1 · correct claims | Separate the agent smoke from worker readiness and identify downstream changes before any vendor overwrite. | Completion evidence states exactly which process ran. Each differing consumer file has a preservation decision before an upgrade. Do not perform an upgrade for this review. |
| 5 | 2.2.1–2, 1.3.2, 4.2 · reconcile historical commitments | Compare the three named examples with current callers. Keep working dispatch, learning evidence and memory ports. Identify any missing behavior explicitly rather than wiring every orphan. | Owner accepts the disposition for the conflict case, feedback pair and corrected lesson. No closed claim without a demonstrated result; deferred gaps retain their consequence. |
| 6 | 1.1.3, 3.2, 4.1, 5.2 · consolidate | Trace one shared chat tool decision from both gateways to the effect. Reuse the Lean/VBM definition, not a port of its logic. Retain transport and presentation. | Both clients exercise the same generated decision for the agreed case, the old decision is removed, and the observed effect still meets the story. If a required port is missing, record the specific blocker and stop. |
| 7 | 3.3 · subtract | Remove only confirmed redundant wrappers and stale claims. Keep proof-only obligations, supported tools and independent controls. | Named consumers still work, relevant checks pass and each removed artifact has a demonstrated replacement or no remaining obligation. No deletion quota. |

</details>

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
