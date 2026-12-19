# Lung roadmap

**Goal:** An operator can delegate an outcome, verify what happened, and recover from interruption without losing evidence or repeating consequential work. The same core should serve independent applications without a private deployment stack.

**Two parallel efforts are in flight:** independent acceptance (A) and composable agent teams (J). Check current `main` and active assignments before taking either on. The signed `v0.2.0` release (`ae112f40`) does not enforce independent acceptance. Passed, published and verified in production are separate outcomes.

This is the canonical product direction and definition of done. [Postgres](docs/decisions/0080-state-lives-in-the-database.md) owns live goals, initiatives, assignments, evidence and decisions. The letters below are navigation aids, not queue IDs. Check live state before dispatching. A completed initiative does not establish a deployed outcome. Do not commit plan waves here.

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
| G. Verified native execution | [Generated exchange](spec/LungSpec/HttpExchange.lean) replaced the handwritten loop. HTTP C fell from 544 to 244 lines. The agent is hosted; isolated control and SSE probes do not establish full freestanding operation. | Prioritize consequential deciding glue in the [verified map](docs/verified-map.md). Reopen HTTP extraction only for a target need or upstream closure improvement. Require actual initialization, a native link, behavioral comparison and measured footprint. See [trust boundary](docs/trust-boundary.md). |
| H. Verification velocity | [VBM landing roadmap](https://github.com/witt3rd/vbm/blob/main/ROADMAP.md) owns shared lander verification and consolidation. Two-writer VBM measurements are not sustained Lung throughput. | Pause tuning unless real contention or latency blocks delivery. Compare matched landing latency, retries and CPU with the same checks before adopting a change. |
| I. Distribution and compatibility | [Changelog](CHANGELOG.md) and [release contract](docs/framework/release-and-compat.md). Published artifacts and installed revisions are separate facts. | After A/B, validate the exact candidate, investigate recurring failures, verify the signed tag and checksums, and exercise the binaries from a clean consumer. Record deployment separately. Never move an existing tag. |

## How to hand off

For the next consequential change, name the row, baseline, decisive observation and stop condition. Update the corresponding paragraph when evidence changes the product claim. A proof, a passing process test, a landed commit, a published release and a deployed effect are different facts. Preserve counterexamples and unresolved assumptions. Stop when the stated outcome is met or decisively blocked.

The [VBM compliance study](docs/roadmap-to-vbm.md) and [framework gap analysis](docs/framework/04-roadmap.md) retain historical measurements and design rationale, not competing priorities. [Direction](docs/decisions/0001-direction.md), [one core](docs/decisions/0006-one-core.md) and [port contracts](docs/decisions/0007-system-proof-architecture.md) govern implementation. VBM owns reusable components; Lung owns integration and observed effects. External products own their deployments.
