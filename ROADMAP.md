# Lung roadmap

**Goal:** An operator can delegate an outcome, verify what happened, and recover from interruption without losing evidence or repeating consequential work. The same core should serve independent applications without a private deployment stack.

**First delivery milestone: one complete bounded job under a dedicated restricted database login (K).** A reproducible signed deployment (L) is also required before downstream adoption.

**Two parallel efforts are in flight:** independent acceptance (A) and composable agent teams (J). Check current `main` and active assignments before taking either on. The signed `v0.2.0` release (`ae112f40`) does not enforce independent acceptance. Passed, published and verified in production are separate outcomes.

This is the canonical product direction and definition of done. [Postgres](docs/decisions/0080-state-lives-in-the-database.md) owns live goals, initiatives, assignments, evidence and decisions. The letters below are navigation aids, not queue IDs. Check live state before dispatching. A completed initiative does not establish a deployed outcome. Do not commit plan waves here.

## First constraint on every track: VBM by construction

Use Lean Core/Std, then shared VBM components, then product-specific Lean. Specify and prove consequential decisions; compile those definitions to native code via generated C. Generate bindings where possible. Handwrite only necessary foreign effects. A native executable, a matching Lean model or a smaller C file alone does not establish this. [Track G: source audit and retirement order](#g-handwritten-c-and-python) applies to every new feature, including A and J.

## Upstream factory and SaaS framework

Lung owns generic runtime machinery, authorization mechanisms, verified application infrastructure and delivery assurance. Consumers own domain meaning, business policy, application adapters and deployment configuration. Use invented fixtures and portable ports. Follow the [worker and framework acceptance contract](docs/roadmap-to-vbm.md#worker-and-framework-acceptance-contract). Land unwired Lean specifications and proofs first, then switch the caller and delete the old implementation together. No feature flags.

| Priority | Initiative | Evidence required to close |
|---|---|---|
| P0 K | Secure Worker Runtime | Run the actual signed worker binaries with a dedicated non-admin database login. Derive profile scope from authenticated identity, not a supplied worker name. Prove intended scope and observe both allowed work and denied unrelated access. Exercise the complete job below. |
| P0 L | Portable Cloud Runtime | Two clean builds from pinned public inputs reproduce the signed image digest. Provider-specific adapters deploy, upgrade, drain and roll back via the same contract. Repeat K on each target. No private image ancestry, temporary patches or elevated fallback. Blocks F and downstream adoption. |
| P1 M | Verified Identity & Consent | Bind identity to scope, account generation and validity interval. Race competing approvals at commit; at most one exclusive mapping survives. Reject stale confirmations after account replacement or evidence change. Applications decide what consent means. |
| P1 N | Evidence & Correspondence | For each consequential decision, state what the representation must distinguish and challenge it with opposite outcomes. Bind immutable evidence to its source, scope, revision and freshness. Trace premise changes to dependent judgments and review before reuse. Applies to A, B and D. |
| P1 O | Verified Delivery & Acceptance | Extend A and I beyond publication. Independently demonstrate implementation, deployment, observed recipient behavior and business acceptance. A deployed but incorrectly joined result must remain unaccepted even if counts match. Downstream authority owns the business verdict. |

**K starts with a permission inventory, not a grant script.** Trace profile lookup, queue, capacity, route, allowance, planning, reporting and recovery from the compiled entry points. For each operation name the caller, authenticated and effective database roles, minimum object/routine grants, permitted rows and a negative control. Include inherited and privileged-routine access. Reuse [capacity](spec/LungSpec/Capacity.lean), [worker checks](scripts/test_work.sh), [allowance checks](scripts/test_steward_allowance.sh) and [cloud checks](scripts/test_cloud_worker.sh); none alone establishes readiness.

**K canary:** Under the same restricted identity, plan and run a bounded job, claim and renew its lease, resolve allowance and model route, execute, report, and match the terminal result to an independent recipient observation. Race claims, drain while work completes, recover expired leases through exhaustion and reject stale completion. Pair valid access with denial of forged or ambiguous profiles, identity administration and cross-application or cross-customer reads and writes. No routine worker receives administrator credentials. Health checks, an empty queue and queue-only tests cannot close K.

**Downstream handoff: not ready.** No qualifying release pin, image digest or ordered migration set has been established for K/L. Return the signed tag and commit, binary checksums, signed image digest and provenance, migration IDs and prerequisites, compatibility matrix, scoped canary results, remaining assumptions and rollback rehearsal together. Expand bindings and grants first, verify the previous restricted release against the expanded schema, then deploy and run canaries. On failure drain and reconcile leases and effects. Restore the previous compatible signed image and restricted bindings, repeat canaries, then reopen admissions. Without a compatible restricted release stay drained. Contract only after rollback dependencies retire.

## Now: trustworthy execution

### A. Independent task acceptance and publication

**Evidence:** [TaskAcceptance](spec/LungSpec/TaskAcceptance.lean) specifies grants. [AcceptanceRelease](spec/LungSpec/AcceptanceRelease.lean) models publication and reconciliation. The [lander](.land/tool/bin/land-direct) supplies exact-base publication. A grant is not evidence that a push occurred.

**In development:** `30542bc7` and `d9f3397d` route required work to a supervisor-supplied coordinator ([worker](impl/Lung/WorkMain.lean), [checks](scripts/test_work.sh)). A disposable-remote exercise rejected a positional join and published the corrected candidate once. This demonstrates the port, not deployment-wide enforcement.

**Next:** Follow the [operator migration](pool/README.md#independent-task-acceptance). Keep manual approval until the target environment demonstrates private runner isolation and exclusive publication authority. Missing policy must block dispatch. Batch approval covers only the named existing ordinary tasks, never designated checks or future work. Verify the durable pass binds the current task, attempt, policy, base, candidate and tree; reassess on base movement.

**Done when:** A valid independently checked candidate lands. A stale grant, changed base, mismatched candidate, lost ownership or missing assessment cannot publish. Interrupt after the remote accepts but before acknowledgment: recovery checks the authoritative ref, records what happened and does not blindly republish. Demonstrate through real processes against an isolated remote and retain the tested revision.

### B. Recovery and external effects

**Evidence:** [Session replay](spec/LungSpec/SessionRound.lean), [session regression](scripts/test_session.sh) and [recipient-side interruption cases](scripts/test_core_recover.sh) cover specific paths. Interrupted calls can leave opposite external states. Full multi-round replay correspondence remains partial in the [proof ledger](docs/proof-ledger.md).

**Next:** Reuse A's lost-acknowledgment scenario to follow a subsequent agent's retry decision. Compare intended, journaled and recipient-observed state.

**Done when:** The publication path handles interruption before and after the effect, avoids duplicate effects and resumes legitimate work. Where a recipient cannot establish the result, preserve uncertainty and require reconciliation before consequential retry. Do not generalize one recipient's guarantee to every tool.

### J. Composable agent teams (in parallel)

**Evidence:** [Composable Engagements](docs/composable-engagements/ROADMAP.md) owns the detailed sequence and acceptance tests. `b371408c` documents an offline two-process exchange through a test adapter: a typed finding survived chat restart without a second invocation. Native fleet delegation is not established by that test.

**Next:** Establish shared admission and fair capacity across concurrent Captains before specialist fan-out (`0b2fa6c6`). Coordinate with C and E. A conversation must not create a second owner budget or silently move local-only work to paid capacity.

**Done when:** Concurrent conversations can delegate through the native scheduler, inspect and redirect work, reconcile conflicting findings and resume after restart without duplicate effects. Demonstrate shared spend and placement enforcement under contention. Required publication still goes through A.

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
