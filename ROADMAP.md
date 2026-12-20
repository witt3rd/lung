# Lung roadmap

**Goal:** An operator can delegate an outcome, verify what happened, and recover from interruption without losing evidence or repeating consequential work. The same core should serve independent applications without a private deployment stack.

**Current priority: [mission and product reconciliation](docs/mission-reconciliation.md).** New features are paused. Review the proposed objectives, measurable outcomes, stories and evidence gaps before changing live plans. The entries below are intended capabilities and historical progress, not authorization to start work. In particular, distinguish a successful agent smoke from a portable worker job, and a planning specification from a working planner.

## Breadth first: what counts as one pass

Each entry names **one request, the setting, and a visible result that ends the pass**. Try it with what exists. Before a change, ask: *Which part of that result fails without this change?* If none, leave it out. Fix the first missing behavior and retry the request. Stop on success or a concrete blocker and move across the product before deepening any one feature. No nested plans. A limitation is not an assignment.

Start with ordinary use in isolation. Keep existing safety, authority, spending and verification requirements. Do not invent adversaries or new infrastructure for hypothetical deployments. If the real setting requires stronger guarantees, narrow the demonstration rather than claiming readiness. The detailed criteria below describe eventual qualification, not extra work to append to a pass.

| Entry and request | Done when for the first working pass | Not required for this pass |
|---|---|---|
| A · Submit a candidate requiring review | Independent rejection prevents publication and an accepted candidate can proceed. Met on main. | Downstream rollout |
| B · Resume after a lost publication reply | On one local retry the agent finds the existing commit and does not publish again. | Other effect types |
| C · Delegate one bounded goal | A steward takes it to a verifiable result without another owner prompt. | Sustained operation |
| D · Correct a source during a chat | The next answer cites the corrected revision in the same session. | Rebuilding historical memory |
| E · Ask what one job cost | The operator can match its charge and outstanding hold to the existing ledger. | New accounting or dashboards |
| F · Build on Lung | A new application delivers one useful domain interaction on an unmodified Lung release. | Production migration or a general app generator |
| G · Remove one handwritten decision | The existing caller runs the proved replacement, the old path is gone and the same example works. | Repository-wide conversion |
| H · Unblock slow verification | Only reopen for a measured delivery blocker. Stop when the same change clears the existing checks without that blocker. | General tuning |
| I · Install a release | A fresh consumer verifies the signed pin and runs one command. | Deployment |
| J · Ask one worker and keep talking | In one conversation a cited answer or explicit failure returns automatically while the owner continues chatting, without manual enrollment or polling. Show a successful answer before calling it usable. | Second client, teams, contention |
| K · Run one restricted job | A dedicated login completes a local job and the recipient and meter confirm its effect and charge. Met in isolation. | Signed qualification |
| L · Run the worker from a clean image | A clean build from public inputs runs one isolated job without a host checkout. | Provider rollout and rollback |
| M · Withdraw consent | One previously permitted action is refused after withdrawal. | Other identity providers |
| N · Correct cited evidence | One dependent decision visibly needs review; an unrelated decision stays unchanged. | General provenance framework |
| O · Verify a delivery | The recipient observes the requested behavior on one target, independently of the publication report. | Other targets |
| P · Continue a being's conversation | One local conversation resumes with the right identity and permitted context. | Scheduled activity and additional channels |

This is the canonical product direction and definition of done. [Postgres](docs/decisions/0080-state-lives-in-the-database.md) owns live goals, initiatives, assignments, evidence and decisions. The letters below are navigation aids, not queue IDs. Check live state before dispatching. A completed initiative does not establish a deployed outcome. Do not commit plan waves here.

## First constraint on every track: VBM by construction

**Lean is the authority.** Start with Lean Core and `Std.*`. Reuse verified VBM components for shared behavior, including where they are a better fit than a standard facility (for example, `vbm-json`). Write and prove only the missing behavior in Lean. Put reusable work in the VBM family, not in each consumer. Generate C23 from those executable definitions and run that code. Generate bindings where possible. Handwrite only necessary foreign effects. A port can perform a decision, not reimplement it. Two implementations agreeing today is not a reason to maintain two authorities. A native executable, a matching Lean model or a smaller C file alone does not establish this. [Track G: source audit and retirement order](#g-handwritten-c-and-python) applies to every new feature, including A and J.

## Engineering sequence: build once, verify at each use

These are shared dependencies, not a work order. Use the same worker, queue, funding and publication paths across the factory and interactive engagements.

| Order | Shared capability and first proof of use | Reuse and independent acceptance |
|---|---|---|
| 1 | **Identity and scope (K, M).** Trace database login → authorized scope → worker profile. Pair a permitted job with a denied cross-scope request. | A relies on the operator to isolate the evaluator and restrict publication authority. J binds submitter and recipient. P.D1 binds viewer and surface. Neither a worker login nor a conversation proves consent. |
| 2 | **Admission and accounting (K, J, E).** Race claims against shared capacity, drain a worker, recover a lease and reconcile spend on K's job. | C uses the same admission path for plan waves; P.D3 uses it for scheduled work. Test fairness across Captains, idle skips and locality separately. No new scheduler per channel. |
| 3 | **Receipts and recovery (B, N).** Lose a publication acknowledgment and reconcile against the recipient. Preserve original evidence, attempts and uncertainty. | J needs exactly one bound finding, P.D2 a durable archive cursor, P.D3 a reconciled delivery. Each recipient has its own idempotency contract; a Git result proves none of the others. |
| 4 | **Context and channels (D, P).** Bind evidence to source revision and audience before delivery. Reuse session replay, channel routing and the existing stream adapters. | J must revalidate a finding on resume. P.D1–D4 must separately demonstrate confidentiality, archival, mail controls and conversational continuity. A refreshed prompt does not establish a corrected decision. |
| 5 | **Release and adoption (I, L, F, O).** Start reproducible builds in parallel with K. Run K's canary against the signed image on each target and rehearse rollback. | C and E can use the same run to assess outcomes and charges. F requires independent installation. O requires the downstream authority's own business evidence. No rollout follows from a build alone. |

**Reuse evidence only within its scope.** Share fixtures and observations when the candidate, inputs, authority and relevant premises match. Record which claim each observation supports. A shared run is not independent corroboration. Apply G throughout; reopen H only for a measured delivery bottleneck.

## The application framework and the factory

[Application development and operation (M5)](docs/mission-reconciliation.md#m5-application-development-and-operation) is distinct from deploying Lung (M3). Lung can **build an application** for its owner and **power the application** for its users. Demonstrate each separately. A consumer can use either without adopting the other. Judge reuse by what an application no longer has to build or operate. Compare downstream behavior and local changes before moving or deleting shared code.

Lung owns generic runtime machinery, authorization mechanisms, verified application infrastructure and delivery assurance. Consumers own domain meaning, business policy, application adapters and deployment configuration. Use invented fixtures and portable ports. Follow the [worker and framework acceptance contract](docs/roadmap-to-vbm.md#worker-and-framework-acceptance-contract). Land unwired Lean specifications and proofs first, then switch the caller and delete the old implementation together. No feature flags.

| Priority | Initiative | Evidence required to close |
|---|---|---|
| P0 K | Secure Worker Runtime | Run the actual signed worker binaries with a dedicated non-admin database login. Derive profile scope from authenticated identity, not a supplied worker name. Prove intended scope and observe both allowed work and denied unrelated access. Exercise the complete job below. |
| P0 L | Portable Cloud Runtime | Two clean builds from pinned public inputs reproduce the signed image digest. Provider-specific adapters deploy, upgrade, drain and roll back via the same contract. Repeat K on each target. No private image ancestry, temporary patches or elevated fallback. Blocks F and downstream adoption. |
| P1 M | Verified Identity & Consent | Bind identity to scope, account generation and validity interval. Race competing approvals at commit; at most one exclusive mapping survives. Reject stale confirmations after account replacement or evidence change. Applications decide what consent means. |
| P1 N | Evidence & Correspondence | For each consequential decision, state what the representation must distinguish and challenge it with opposite outcomes. Bind immutable evidence to its source, scope, revision and freshness. Trace premise changes to dependent judgments and review before reuse. Applies to A, B and D. |
| P1 O | Verified Delivery & Acceptance | Extend A and I beyond publication. Independently demonstrate implementation, deployment, observed recipient behavior and business acceptance. A deployed but incorrectly joined result must remain unaccepted even if counts match. Downstream authority owns the business verdict. |

**K parked:** [Cleanroom](scripts/test_cleanroom_db_bootstrap.sh) demonstrated the seeded restricted job (`b95dae01`) and loss of a report after publication (`0077f835`). Local provider and recipient fixtures are not a signed deployment.

**K canary:** Under the same restricted identity, plan and run a bounded job, claim and renew its lease, resolve allowance and model route, execute, report, and match the terminal result to an independent recipient observation. Race claims, drain while work completes, recover expired leases through exhaustion and reject stale completion. Pair valid access with denial of forged or ambiguous profiles, identity administration and cross-application or cross-customer reads and writes. No routine worker receives administrator credentials. Health checks, an empty queue and queue-only tests cannot close K.

**Downstream handoff: not ready.** No qualifying release pin, image digest or ordered migration set has been established for K/L. Return the signed tag and commit, binary checksums, signed image digest and provenance, migration IDs and prerequisites, compatibility matrix, scoped canary results, remaining assumptions and rollback rehearsal together. Expand bindings and grants first, verify the previous restricted release against the expanded schema, then deploy and run canaries. On failure drain and reconcile leases and effects. Restore the previous compatible signed image and restricted bindings, repeat canaries, then reopen admissions. Without a compatible restricted release stay drained. Contract only after rollback dependencies retire.

## Now: trustworthy execution

### A. Independent task acceptance and publication

**Framework complete on `main` (`2c649845`, `82aae7d1`).** [Dispatch](spec/LungSpec/AcceptanceDispatch.lean) requires explicit policy. [Inline acceptance](spec/LungSpec/InlineAcceptance.lean) runs in the [existing orchestrator](impl/Lung/OrchestrateMain.lean), even with no reviewers. A pass is consumed before one exact-base push. A restart carries no approval. The separate coordinator prototype is retired.

**Evidence:** [Worker tests](scripts/test_work.sh) cover dispatch and missing policy. The [lander suite](scripts/test_cloud_lander.sh) rejected a first commit and observed only the repaired commit in a disposable Git remote’s reflog. The mock cloud path stopped a malformed verdict before credential minting. Neither test establishes live cloud isolation or production behavior.

**Handoff:** `v0.2.0` predates the gate. Downstream operators supply the evaluator and sandbox and [verify the target deployment](pool/README.md#independent-task-acceptance) before replacing manual approval. If publication is uncertain, stop and reconcile manually. Acceptance, publication and downstream business verification (O) remain separate claims.

### B. Recovery and external effects

**Evidence:** [Session replay](spec/LungSpec/SessionRound.lean), [session regression](scripts/test_session.sh) and [recipient-side interruption cases](scripts/test_core_recover.sh) cover specific paths. Interrupted calls can leave opposite external states. Full multi-round replay correspondence remains partial in the [proof ledger](docs/proof-ledger.md).

**Next:** Use a lost publication acknowledgment to follow a subsequent agent's retry decision. Compare intended, journaled and recipient-observed state.

**Done when:** The publication path handles interruption before and after the effect, avoids duplicate effects and resumes legitimate work. Where a recipient cannot establish the result, preserve uncertainty and require reconciliation before consequential retry. Do not generalize one recipient's guarantee to every tool.

### J. Composable Engagements

**Scope:** [The original 13 capabilities and Prospecta scenario](docs/composable-engagements/ROADMAP.md) describe one composition of Lung. The Captain coordinates a bounded undertaking; the Steward sustains a mission. Specialist profiles describe capabilities, identities provide continuity. These distinctions do not require separate execution systems.

**Evidence:** Shell request through worker pickup to a revision-bound inbox answer is demonstrated. Automatic return to the originating conversation is not.

**Later passes:** Preserve the [eight agreed outcomes](docs/composable-engagements/ROADMAP.md#implementation-order): delegate while chatting, see placement and payer, wait when busy, share the fleet across Pi and Agy, preserve other conversations and stewards, steer a team, hand over the read-only Prospecta roadmap, then run concurrent engagements alongside the factory. Opening a conversation creates neither funds nor capacity. No silent paid spillover.

**Done when:** Concurrent conversations can delegate through the native scheduler, inspect and redirect work, reconcile conflicting findings and resume after restart without duplicate effects. Demonstrate shared spend and placement enforcement under contention. Required publication still goes through A.

### P. Native living being engine (Phase 1 handoff)

**Scope:** One agent core, one Lean 4.37 specification compiled through C23. Upstream context, archival, scheduling, mail and channel behavior. Leave identities, credentials, provisioning, billing, product UI and cutover configuration downstream. Source baseline `779c324`, `docs/lung-living-being-engine-spec.md` and `spec/BeingSpec/Core.lean`. These are requirements, not evidence that the engine runs. K remains the first delivery milestone. No activation or retirement is authorized by this plan.

**P.D1 · Context and authority (`lung-agent`, first).** Adapt the reference into `LungSpec.Being` and wire `CoreMainRead` for optional `LUNG_BEING_ACTOR` and `LUNG_BEING_SURFACE`. Distinguish human and being actors across Telegram, TUI, inbound mail, voice, presence and reflection. Bind the viewer to authenticated scope; a caller-supplied slug is not authority. Keep static documents invariant. Refresh `self/now.md`, `stories/now_threads.md`, `stories/index.md`, `mail/recent.md`, the viewer's bond and visible active stories before first delivery. The reference omits both story index paths and takes stories in input order; specify ordering and path conflicts before wiring. Use an explicit application policy for story selection, not a new harness context cap.

**Done:** Prove shared visibility, entrusted-owner isolation, selection bounds, no host overwrite of `self/SOUL.md`, `self/me.md` or `self/now.md`, no inbound obligation or send capability, and no entrusted export to shared training. Include concrete witnesses, fresh replay and independent kernel results. Two actors exercise the compiled agent: shared evidence crosses surfaces, private evidence never crosses viewers via documents, recall or resumed history. Verify identical static prefix bytes and zero explicit cache breaks. Exercise refused writes and exports at their effect boundaries.

**P.D2 · Post-round archival (`lung-agent`, B/D).** Extend [QueryableMemory](spec/LungSpec/QueryableMemory.lean) and [archiveEpochs](impl/Lung/Memory.lean); current [retention wiring](impl/Lung/CoreMain.lean) is not a completed-round cursor. Project verbatim completed user/assistant pairs from `ChatTrace`. Treat profile archival as scoped retention authority, not an implementation switch. Specify chunking and identity with the provider before adopting the proposed 20-turn grouping. Never mix entrusted turns into shared epochs. Bind bank, agent, session, sequence, wire reference, turns and visibility. Advance `epoch_archived_turns` only after confirmed storage; reconcile partial chunks and lost acknowledgments without duplicate turns. A transient failure must not fail a completed reply.

**Done:** Run chat, continuation, interruption, replay and retry against an isolated provider. Compare exact turns, monotonic cursor and sequence, verify nonempty authorized `/ghost-probe` and denied cross-viewer retrieval. Only then retire the downstream archive script and timer.

**P.D3 · Scheduled effects (`lung-serve`, D1/K).** Bind [BeatPolicy](spec/LungSpec/BeatPolicy.lean) to [0055](pool/migrations/0055_agent_beats_mail_utterances.json) beats and mail. Defer quiet hours, skip idle reflection without inference, and let the being author its own updates. Nightly `/dream` must obey provider grants; scheduling alone never permits mutation. Verify no inference for the scheduled maintenance operation or report incompatibility. Flush document outboxes without sandbox exceptions. Require recipient addressing, prohibit self-send, enforce pair rates, hops, budget and configured delay (handoff: 15 minutes). Use typed addresses or judgment, not prose matching.

**Done:** Race ticks and replay interrupted delivery. Verify single delivery, inbox new-to-current transition, recent-mail update, inbound send refusal and automation confined to mail paths. Exercise quiet-window, idle, denial and budget controls. A transitional bridge must preserve these invariants. Retire reflection, dream and mail timers and scripts only after parity and reconciliation.

**P.D4 · Conversation delivery (`lung-serve` and channel adapters, D1/D2).** Route authenticated `POST /v1/beings/<slug>/chat/stream` through [ChannelRouter](spec/LungSpec/ChannelRouter.lean) and `lung.utterance_log`. Reuse [Telegram](cloud/channels/telegram/) webhook and polling paths. Isolate bot credentials and channel links, deny unlinked users, support `/new`, `/whoami`, typing and live edits. Stream safe status summaries from typed trace events with fast-model narration and a typed fallback, never raw private reasoning. Use provider silence deadlines, not a fixed 300-second turn cutoff. Report last-call `context_tokens` separately from cumulative prompt, cached and output tokens.

**Done:** Demonstrate live status and final reply, cross-bot denial, transient 5xx and failed-placeholder recovery without lost or duplicate delivery, and an auditable utterance. Exercise the thin terminal client. Rehearse a single authorized cutover with the existing bank and signed journal, no migration or history rewrite. Drain and fence old writers before switching; on failure reconcile effects and restore one compatible writer. Leave other identities untouched. Retire the downstream daemon and service only after confirmed continuity.

**Sequencing:** D1 owns the shared policy; D2 owns round completion, D3 the tick and D4 channel delivery. Agree on those interfaces before parallel wiring. Share the journal, scope and admission mechanisms with B, D, J and K. Track specification, execution, independent evidence and deployment separately for each deliverable.

## Next: demonstrate the factory end to end

| Outcome | Starting evidence and dependency | Next action and completion criterion |
|---|---|---|
| C. Autonomous delivery | [Capacity](spec/LungSpec/Capacity.lean), [wave progress](spec/LungSpec/WaveProgressGate.lean), [steward tests](scripts/test_steward_autonomy.sh); depends on A and B | Follow one bounded goal through planning, parallel work, review and publication. Close when an independent observation establishes the requested effect, and a blocked case stops or escalates without generating speculative work. |
| D. Context and evidence fidelity | [Memory operations](docs/memory-operations.md), [native adapter](impl/Lung/Memory.lean); needs a cooperating memory provider | Exercise one correction across retrieval, compaction, retention and a later decision. Close when stale support is identified before the next action, history is preserved and an unaffected control still works. Record the first untraceable boundary if blocked. |
| E. Operational visibility and economics | [Spend contract](spec/LungSpec/Spend.lean), [allowance checks](scripts/test_steward_allowance.sh), [telemetry](scripts/test_telemetry_ship.sh); use C's run | Reconcile work, attempts, actual charges and outstanding decisions against authoritative records. Close when the operator can explain retries and spend, a financial refusal takes effect, and missing telemetry cannot authorize work. |
| F. Independent application adoption | [Framework proposal](docs/decisions/0083-lung-is-an-application-framework.md), [quickstart](docs/framework/quickstart.md), [gateway](docs/decisions/0086-single-gateway-core-over-ports.md); depends on a signed release | Have an independent consumer install, configure ports, complete a real task, upgrade and roll back without changing Lung. Verify authorization and delivery on each claimed channel. [Voice](docs/decisions/0087-voice-channel-webrtc-and-sip.md) needs a real media round trip, not a mock. |

## Maintain and release

| Track | Current boundary | Resume or close when |
|---|---|---|
| G. Verified native execution | [Generated exchange](spec/LungSpec/HttpExchange.lean) replaced the handwritten loop. HTTP C fell from 544 to 244 lines. The agent is hosted; isolated control and SSE probes do not establish full freestanding operation. | Retire the decision paths [below](#g-handwritten-c-and-python) before chasing freestanding symbols. Reopen HTTP extraction only for a target need or upstream closure improvement. Require actual initialization, a native link, behavioral comparison and measured footprint. See [trust boundary](docs/trust-boundary.md). |
| H. Verification velocity | [VBM landing roadmap](https://github.com/witt3rd/vbm/blob/main/ROADMAP.md) owns shared lander verification and consolidation. Two-writer VBM measurements are not sustained Lung throughput. | Pause tuning unless real contention or latency blocks delivery. Compare matched landing latency, retries and CPU with the same checks before adopting a change. |
| I. Distribution and compatibility | [Changelog](CHANGELOG.md) and [release contract](docs/framework/release-and-compat.md). Published artifacts and installed revisions are separate facts. | After A/B, validate the exact candidate, investigate recurring failures, verify the signed tag and checksums, and exercise the binaries from a clean consumer. Record deployment separately. Never move an existing tag. |

## G. Handwritten C and Python

**Baseline `30fd6c1d`, source inspection, not a deployment census.** Of 17 tracked `.c` and `.py` files outside `vendor/` and `.land/`, 383 physical lines are C and 2,928 Python (`git ls-files` and `wc -l`, including comments, fixtures and whitespace). These are not counts of deciding code. The main outstanding issue is Python behavior embedded in the product, not the mere presence of C. The [older closure map](docs/verified-map.md) measures a different revision and does not count the behavior inside embedded source strings.

| Surface | Evidence and disposition | Completion evidence |
|---|---|---|
| **First: authority and disclosure** | [Voice](cloud/channels/voice/agent.py), 422 lines: Python chooses caller profile, interprets role and PIN results and handles streamed gateway messages. [VoiceChannel](spec/LungSpec/VoiceChannel.lean) defines admission and turn rules; a matching intent is not a demonstrated call. [Worker entrypoint](cloud/worker/entrypoint.sh) embeds nine Python invocations for connection settings, broker requests, response acceptance, exports and cache metadata. | Trace the actual caller and credential path first. Bind typed decisions to generated code; retain only SDK/media events, OS environment and network effects. Challenge wrong scope, inactive principal, rejected PIN, malformed broker response and valid access at the boundary. Coordinate with A; do not build another authorization path. |
| **Next: core agent guest** | [guest.py](impl/Lung/guest.py), 812 lines including self-tests, embedded by `include_str` in [Python.lean](impl/Lung/Python.lean). It executes as Python, not generated C. Move excerpt/spill and recall policy, command deadline selection, parallel result ordering and persistence decisions into Lean. Reuse [PyStrike](spec/LungSpec/PyStrike.lean) where applicable. Inspect `_may_change` and namespace restoration before changing save behavior. | Generate the helper decisions and protocol. Keep CPython evaluation, AST and object serialization only where required by the guest contract. Test interruption, recovery, nested instructions, output handles and parallel effects through the actual jail. Disabling the guest is not a migration. |
| **Channel duplication** | [Presence](cloud/channels/presence/presence.py) and [TTS](cloud/channels/presence/tts_streamer.py), 230 lines: role selection, directive parsing, generation cancellation, echo gating and clause preparation. The Python state machine mirrors [PresenceChannel](spec/LungSpec/PresenceChannel.lean). Activation not established. | Confirm live callers. Delete unused paths; otherwise run the Lean transitions and keep only SDK/audio adapters. Demonstrate that stale audio stops after interruption and legitimate speech resumes. |
| **Operational scripts** | [pool/task](pool/task) and [pool/enqueue](pool/enqueue) embed title generation, routing, brief interpretation, eligibility and defaults. [Gateway](gateway/server.ts) emits Python for remote journal hydration. [pool-fold](pool/pool-fold) and [git/fold](pool/git/fold) add 158 extensionless Python lines outside the count; status rendering and a differential check still use them. That is not evidence they schedule production work. | Use typed queue and journal ports. Route status through the existing Lean state model. Preserve independent differential evidence before deleting the old chooser. Audit embedded migration and seed/upgrade helpers separately; do not port transport-only glue by line count. |
| **Native transport** | [http.c](substrate/http.c), 244 lines: the only first-party `.c` under `substrate/`. Keep TCP, DNS, OpenSSL calls, poll/eventfd and resource cleanup as named effects for now. Review CA source precedence, TLS minimum, timeout versus cancellation precedence, error mapping and FFI ownership for Lean decisions or generation. [HttpExchange](spec/LungSpec/HttpExchange.lean) already controls the exchange. | Compare generated behavior against real TLS, cancellation, timeout and cleanup cases. Document residual [trusted contracts](docs/trust-boundary.md). No requirement to reimplement TLS or eliminate all C. |
| **Verification and fixtures** | `scripts/{select-tests,gate-finish,cgate,fbip}.py` (549 lines): assessment and selection decisions merit verified replacements upstream or here, not another parallel check. Mocks and presence smoke tests (470 Python lines), `scripts/fgate-shim.c` (57 lines of allocation instrumentation), and `docs/` studies (82 C, 445 Python lines) are not agent policy. | Preserve independent oracles and negative controls. Delete obsolete experiments separately. The footprint shim is instrumentation even when the diagnostic binary ships. |

**Outside those totals:** pinned C and headers include the journal shim (170 lines), SIMD primitives (`vbm_simd.h`, 346), runtime and codec adapters, and OpenSSL headers. Pinned is not generated or proved. Check actual linkage by target and take shared fixes upstream. The hosted agent does not use the freestanding allocator merely because it is pinned. The lander's Python area planner and trust tooling belong upstream too. Inline Python in shell, TypeScript, Lean and test fixtures is not included in the extension totals; TypeScript and SQL policy need their own assessment.

**When done:** For each reachable decision identify the original contract, proved definition, generated artifact and production caller; demonstrate both acceptance and refusal and remove the superseded path. For each remaining handwritten operation record the foreign constraint, owner and conformance evidence in the [trust ledger](docs/trust-ledger.md). Report untraced paths as open. Do not use a line-count target as proof of completion.

## How to hand off

For the next consequential change, name the row, baseline, decisive observation and stop condition. Update the corresponding paragraph when evidence changes the product claim. A proof, a passing process test, a landed commit, a published release and a deployed effect are different facts. Preserve counterexamples and unresolved assumptions. Stop when the stated outcome is met or decisively blocked.

The [VBM compliance study](docs/roadmap-to-vbm.md) and [framework gap analysis](docs/framework/04-roadmap.md) retain historical measurements and design rationale, not competing priorities. [Direction](docs/decisions/0001-direction.md), [one core](docs/decisions/0006-one-core.md) and [port contracts](docs/decisions/0007-system-proof-architecture.md) govern implementation. VBM owns reusable components; Lung owns integration and observed effects. External products own their deployments.
