# pool/: the fleet work queue and agent inbox (Postgres + pgmq)

## Restricted worker permission inventory (K, design only)

**Canary progress, not deployment authorization:** The [cleanroom exercise](../scripts/test_cleanroom_db_bootstrap.sh) now runs the steward under a distinct non-admin login. Project row policies permit an existing ready item to dispatch and a report and cursor to persist, while a second project's goal is invisible and its item remains unchanged. The initiative update also needs `EXECUTE` on `lung.deliverables_valid(jsonb)` (CHECK constraint); the wake writes an ask. The worker renews, rejects a wrong generation and records one **blocked** outcome across two finish requests. This does not execute a model or create a plan. The fixture grants are not a production role: queue functions still require cross-project isolation, budget and capacity queries still reference host limits, and the worker launches from a file profile for this claim. Do not deploy these test grants.

### Database profile cutover: 0069 required before binary upgrade

[0069](migrations/0069_worker_profile.json) adds a private binding table and a security-barrier view. It enrolls nobody. New `lung-serve @db` and database-backed `lung-work` query `lung_worker.profile` without selectors. `LUNG_HOST` or the hostname is only an equality check. There is no base-table fallback. Administrative `hosts` commands and file profiles are separate paths, **not** evidence of restricted execution.

1. Apply through 0069 after **0002** profiles and **0005** projects. Keep old workers until a restricted canary succeeds. Enroll a dedicated `h_<host_id>` login using its actual database OID and name, one host, one trusted tenant ID and one active project UUID. Provisioning owns the mapping and must validate the tenant/project relationship. Rebind after role recreation or database restore; never infer identity from names alone.
2. Require exactly the project slug in `repos`, no URL template, only that project's URL and credential references, and no unrelated settings in the profile. Multi-project hosts need separate projections before upgrade. Grant the login only `USAGE` on `lung_worker` and `SELECT` on `lung_worker.profile` for this operation. Do not grant base tables, provisioning rights or broad reader groups. Audit memberships, ownership, public grants and connection pooling separately. Queue and steward permissions are **not** supplied by this migration.
3. Test valid and forged host hints, another authenticated login, loss of binding and profile drift using the actual target environment. Prevent credentials from reaching guests. Drain on failure; restore only a previously verified compatible restricted binary and bindings, or stay drained. Never fall back to administrator credentials. Do not drop the projection while callers or bindings depend on it.

### Database-backed worker routing (0070, after 0069)

Apply [0070](migrations/0070_worker_routing.json) before upgrading database-backed workers. Grant only `SELECT` on `lung_worker.routing` in addition to the profile access above. The view reads providers and model routes in one statement using the same authenticated profile binding; there are no project selectors. Revoking the binding removes access to both views. Keep secrets out of adapter metadata. `lung-work` checks the expected host and project and checks all row IDs before resolving the route. File-profile callers still use the legacy reader; do not grant that reader to restricted workers.

The cleanroom control compares two database principals and different model and allowance IDs. A separate worker fixture refuses mixed-project rows before orchestration. An allowance **reference** is not a spend authorization or proof of a ledger charge. Reconcile running jobs before reverting a binary and drop 0070 before 0069 only once no callers rely on either.

### Worker funding preflight (0071, after 0011 and 0070)

Before upgrading a database-profile worker, grant the enrolled login `SELECT` on `lung_worker.funding`, never on the underlying allowances or ledger. Only counted USD balances for the bound tenant and exact project, with no overage and a claim checkpoint, are supported. No eligible balance means no launch. `lung-work` resolves the requested class or project default without a separate paid classifier. Routing and funding are read in one statement. Each eligible provider must cover its whole configured fuse plus commitments and floor; an unrelated release cannot cancel another item's hold.

This snapshot is **not a reservation**. It does not serialize simultaneous launches, account for a final-call overshoot or establish settlement. Do not activate paid work on its strength. File-profile workers have not migrated. Keep admissions drained when no compatible restricted release is available; remove 0071 before dropping 0069 and only after retiring its callers.

### Worker reservation and metering (0072, after 0071)

Apply [0072](migrations/0072_worker_reservation.json) before upgrading database workers. Only the worker login needs `EXECUTE` on `lung_worker.reserve_job(bigint,int,text,text,text,text,text,text,text,numeric)`. Only a separate trusted metering service needs schema usage and `EXECUTE` on `lung_worker.settle_job(bigint,text,numeric)`. Provision its login OID and name in `lung_worker.meters` per allowance. No direct ledger writes, identity administration or cross-role memberships. Verify permissions explicitly. Never expose these credentials to the guest.

The worker requires an exact receipt before broker mint or orchestration. The transaction locks the allowance, rechecks the routing, balance and active pool lease, and records one reservation per message. The meter supplies a unique evidence reference and the observed integer picodollar total after terminal outcome; repeat only the same receipt. Record overrun in full. An unknown charge is not zero: leave the hold in place. A lost reservation acknowledgment or a redelivered reserved message requires operator reconciliation, not automatic relaunch. Preserve the queue and message IDs, bindings and ledger across rollback. Drain before downgrade; never drop unresolved reservations.

**Boundary:** This protects reserved headroom, not provider-side enforcement of the last call's cost. The DB trusts the meter's observation. No production metering service, controlled credential ceiling, full queue isolation or signed end-to-end run is demonstrated by the isolated race. Keep paid admissions drained pending those checks.

### Acceptance lookup for restricted workers (0073)

Apply 0073 after 0058 and 0069, before upgrading database-backed workers. Grant only `EXECUTE` on `lung_worker.delivery_policy(jsonb)` to the enrolled login, not `SELECT` on `lung.acceptance_dispatch`. The session must own a live `pool` delivery at the requested generation and the current project policy must match the binding's tenant. The worker compares the returned body to the claim before checkout. Missing or ambiguous policy, a different envelope or a completed delivery cannot supply an exemption. This check does not authorize publication or isolate other queue operations. Drain dependent workers before removing the function; never substitute an administrative login.

### Scoped fixed-host queue (0075)

Apply [0075](migrations/0075_worker_queue.json) after the queue routines, 0058, 0060 and 0069. `lung-serve @db` now uses `lung_worker` for `draining()`, `snapshot(text)`, `outcomes(text)`, `claim(text,text,int)`, `renew(text,bigint,int,int)` and `finish(text,bigint,int,jsonb)`. Grant only those six queue functions plus the separate profile, routing, policy and funding access above. Do not grant `in_scope`, the global queue functions, `lung_host` membership or direct table access. Audit effective privileges including inherited roles. File-profile and administrative clients are not scoped by this change.

Require an enabled fixed capacity row and the enrolled host's active project and tenant policy. The canonical `pool` only is supported. Every admitted envelope needs matching project slug and UUID; a supplied tenant must also match. Missing or conflicting project coordinates stay invisible. Verify producer authentication and reconcile historical messages without tenant coordinates before any project reassignment. Archived outcomes depend on the original envelope remaining available. Cross-project dependencies require a separate authorized projection. Do not treat a filtered empty queue as proof of completion.

Unknown drain status stops new admissions. Rehearse a real claim, drain, renewal, terminal write and retry with the restricted login. The cleanroom supervisor checks an unplanned refusal, then runs a seeded, acceptance-exempt job through the compiled worker, orchestrator and jailed agent. The restricted login claims and reports it. A loopback model supplies two calls. The test checks the full commit and file at a disposable Git recipient, computes simulated charges from provider request bodies, then settles twice under a separate meter login and checks the balance. The launcher, provider and publication port are fixtures. Run under the pinned toolchain environment. This does not demonstrate production credentials, independent acceptance, or a steward-to-worker handoff for that job. This is not complete job qualification. Drain before reverting; never compensate for missing grants with the global host role. Keep 0075 until no scoped caller remains.

### Remaining worker operations

Source baseline `8eeeb0c1`. This is a caller inventory for the first bounded job, **not grants to apply**. [WorkerPrincipal](../spec/LungSpec/WorkerPrincipal.lean) defines a conservative single-scope login contract. It is not yet a database enforcement mechanism. The existing queue derives `lung.host()` from `session_user` by removing `h_`; `HostProfileDb` resolves `LUNG_HOST` or hostname, and file profiles also exist. These can disagree. A name, matching prefix, successful connection or correctly shaped profile is not authorization.

Authenticate a dedicated login per tenant/project/host binding for the pilot. Resolve all current bindings from the database session, never by filtering with a requested host. Reject zero, duplicate, inactive, mismatched or ambiguous bindings before returning a profile. A privileged routine's effective role is not its caller. A pool that collapses callers onto one backend login must establish equivalent authenticated isolation or refuse this mode. Do not infer scope from environment, file, queue body or guest input.

| Operation / caller | Existing surface to trace | Minimum permission and paired refusal |
|---|---|---|
| Bootstrap: `lung-serve`, `lung-work` | [HostProfileDb](../spec/LungSpec/HostProfileDb.lean), `PoolQueue.hostsPorts`, `lung.schema_version()`, `host_profiles` (0002) | Read compatible schema and **own projected profile** only. No list, upsert, foreign repository or secret-bearing fields. Try a forged host and conflicting file profile. |
| Inspect and admit: `DispatchTick` | [PoolQueue](../impl/Lung/PoolQueue.lean) `snapshot`, `outcomes`, `capacity_pools`, `claim` (0017, 0059, 0060) | Scope queue rows and outcomes before exposure. Permit own heartbeat and atomic capacity-checked claim, not direct pool writes. Race the final slot and refuse while draining. Only enrolled workers fail closed on a drain query error. Never treat the precheck as a grant. |
| Lease and recovery: supervisor | [queue routines](sql/lung.sql) `renew`, `finish`, `hold`, `outcome`; [ServeMain](../impl/Lung/ServeMain.lean) reattachment; 0053 exhaustion handling | Require matching queue, message, host and current generation. Reconcile after expiry, prove stale completion refused and exhaustion terminal. Keep global release, cancellation, queue administration and repair privileges separate. |
| Route: `WorkMain` | [ProviderConfig](../spec/LungSpec/ProviderConfig.lean) provider and model-route reads (0030, 0033–0034), credential broker | Permit only assigned project routes and scoped execution credentials. Deny provider edits, other projects and credential administration. Confirm the selected model actually runs. |
| Budget: runtime and steward | [AllowanceWire](../spec/LungSpec/AllowanceWire.lean) allowance and ledger reads, version-fenced debit, shadow log (0011) | Resolve own allowance, permit only the intended accounting transition. Refuse wrong tenant, stale version and insufficient balance. No budget administration. Trace actual use rather than assuming every codec is called. |
| Plan and report: steward | [Steward SQL](../spec/LungSpec/StewardRun/Sql.lean) goals, initiatives, items, dependencies, asks, capacity projections, cursors, reports, incidents, deliverables, outcomes; 0054 plan submission | Use a separately scoped steward service for plan mutations, sends and reports. Worker may submit its result, not self-assign planning authority. Observe a complete plan and report, and deny unrelated reads/writes. |
| Publication and delegation | `lung.acceptance_dispatch` for policy lookup; 0061–0062, 0064–0065 engagement ports where used | No routine worker assessor, publisher, owner or identity-administration grant. The inline gate does not need the prototype reservation or challenge grants. |

**First isolated observations (schema through 0068):** Binaries built at `v0.2.0` could ping and snapshot under a non-admin host login but `lung-serve @db` was denied `host_profiles` and the steward was denied `goals`. [Cleanroom probe](../scripts/test_cleanroom_db_bootstrap.sh): a fixture-only row policy bound to the authenticated login allowed the intended profile and hid a second, existing host. The signed-tag build and candidate build passed this exercise. The subsequent steward still uses a provisioning identity and dispatch uses a file profile; neither counts as restricted end-to-end operation. The production reader now rejects ambiguous or wrong-host results, but that is not a database grant or a trusted binding. No deployment should copy the fixture as a migration.

**Remaining evidence:** On an isolated migrated database trace actual signed binaries, including children and retries. Record authenticated/effective roles, membership and role-switch closure, ownership, public and inherited grants, routine execution context, row policies, exact operations, typed refusals and recipient state, without credentials. Verify the login has no administrative, role-management or row-policy bypass powers. Test same-host cross-project and cross-tenant isolation, alias collisions, missing bindings and database failures. The migration numbers above are code landmarks, not a validated deployment sequence. Keep workers drained if restricted authorization cannot be established.

## Fixed-host claim admission (0059)

Two sessions can observe the same free slot. `lung.claim` now serializes `pool` claims on the existing `lung.capacity_pools` row for the login's fixed host (`lung.host()`), not the Captain, project or caller-supplied profile. A disabled, draining, zero-slot or stale host cannot take work. The ordinary snapshot/renew heartbeat still applies. A full host gets no claim: the message stays visible with its delivery count unchanged. Inbox queues remain independent.

A slot here counts a distinct outstanding `(host, pool, msg_id)` in `lung.hold`, not a physical process. Lease expiry by itself does not release it to unrelated work. The same message can be redelivered with a new generation. Terminal finish, cancellation or reaping clears its holds. This does **not** establish that an old worker stopped. It does not constrain unregistered logins, elastic starts, other queues, scope totals or spend. Do not enable concurrent fleet fan-out on this evidence.

Before rollout, verify login-to-host mapping, heartbeat and actual operator-approved `max_slots` (including historically seeded rows). Upgrade dispatchers before installing the new claim function: older drivers can busy-retry a visible but declined message. The driver rereads after a loss. With 0060 it excludes pending IDs already tried during this tick so another scope can make progress. Rehearse both [queue SQL](sql/lung.sql) and [migration 0059](migrations/0059_fixed_host_claim.json), which restores this definition after migration 0032 in bootstrap order. Rollback of 0059 restores the previous unfenced claim behavior; do not assume it preserves admission.

## Shared project slots (0060)

[Migration 0060](migrations/0060_shared_scope_claim.json) adds a second check to the same `lung.claim` transaction. A project consumes one slot in each containing scope, regardless of claimant login or Captain. Only `contains` edges propagate occupancy. A diamond counts a held message once per ancestor. No depth limit applies. An inactive ancestor or a full cap refuses the claim without consuming a delivery. A null cap imposes no numerical limit; zero admits nothing.

**Compatibility check before deployment:** once a project scope exists, every `pool` message naming a project must resolve by `project_id` or scope slug (both must agree if supplied). Inventory outstanding messages, including project-tagged wakes, and check the canonical project IDs from 0052 before enabling this on any host. Unknown or mismatched projects remain pending. Queue-only installations without project scopes, messages with neither identifier, and other queues are not covered by this guard. It is not authenticated engagement attribution. Do not treat a missing project tag as permission to run unscoped work.

Use `READ COMMITTED`. The function locks scope metadata against edits, takes bounded ancestor row locks in UUID order, then reads occupancy in a **new statement**. Locks last to transaction end. Keep transactions short. Occupancy comes from the current graph and distinct held message IDs, including expired but unsettled holds. Reconcile outstanding work before changing scope membership or shrinking caps. An old dispatcher can stall behind a refused priority item: upgrade dispatchers first. Reverting the migration restores 0059 and removes cross-host enforcement.

This boundary governs queue leases, not all worker starts. It does not reserve cloud instances, provider calls, memory or money. L25 in `conformance.sh` exercises the database boundary; the Lean dispatcher checks preserve held file keys and landed dependencies when deferring a refused item.

## Preauthorized engagement submissions (0061)

`lung-queue submit-assignment ITEM_UUID` submits an already approved packet to the **existing** `pool`. The caller supplies only the item UUID. A positive message ID is an enqueue receipt, not a claim, model allowance, completed finding or publication grant. Exit 10 means no authorized receipt; 2 is usage/database refusal; 3 means unreachable. After an uncertain reply, retry the same identifier, never mint another. A lost authority or changed item can prevent even receipt recovery; reconcile under supervisor authority.

[Migration 0061](migrations/0061_engagement_submission.json) creates an owner-managed registry, not a second queue. No producer is enrolled by default. Before any rollout:

1. Rehearse on a disposable database with the 0060 queue definition, project and plan tables, canonical scopes and principals. Check for existing items using reserved `engagement_id` or `funding_scope` fields and reconcile outstanding work before binding item IDs. Do not roll back with enrolled engagements.
2. Use a **dedicated** database login per trust boundary. Authorize only schema usage on `lung_engagement` and execution of `lung_engagement.submit(uuid)`. Never include ordinary send, host, admin or table privileges. A shared gateway login is not a user identity. A trusted supervisor, not a model, provisions the login-to-principal binding, tenant, project, pre-existing reply inbox, expiry, exact item version and reviewed work packet. The packet must satisfy normal pool and task-acceptance requirements. Never expose a pool login to a specialist.
3. The project scope is the funding attribution, not permission to spend. Submission and claim require active records, direct operator-or-higher membership in that tenant and project, and matching `ready` or `queued` work. Keep the item version stable through claim. Authority loss leaves the message pending; reconcile rather than silently downgrading it. Suspension does not stop already-running processes.

The authoritative link is the private submission record for that pool message, not claims in JSON. Unrelated producers remain on their existing interface. This does not authenticate arbitrary legacy jobs. L26 in `conformance.sh` tests the enrollment boundary with disposable roles only.

### Keep findings out of code delivery

The native code dispatcher skips pending `deliverable: "finding"` assignments. They require a distinct, trusted report supervisor on the same pool. Their IDs stay in the dependency table; already held file keys still count. A direct delivery to `lung-work run` is refused before either the ordinary or supervised publication path. This is a refusal boundary, not automatic reviewer launch. Upgrade all participating readers and workers before submitting findings; older native readers reject the entire outcomes list on an unknown word.

A terminal `outcome: "finding"` is a report, never a landed commit. It does not unlock code dependencies. Health counts it under `findings` and retains usage without increasing the code failure or landing totals. The legacy six-state code board projects this as `blocked` with kind `finding` (no publication), without raising a failure alert. Use the scoped result reader for the evidence itself, not the board.

### Recover a finding (0062)

`lung-queue assignment-result ENGAGEMENT_UUID ITEM_UUID` reads one submitted assignment. Use canonical lowercase UUIDs. The [result function](migrations/0062_engagement_result.json) requires a separate `EXECUTE` grant on `lung_engagement.result(uuid,uuid)` for the dedicated submitting login. It does not require `lung.outcomes` or access to other assignments. Use one login per trust boundary; an engagement UUID is a selector, not authentication. A shared client login cannot isolate conversations.

The supervisor's approved packet must specify `deliverable: "finding"` and a nonempty string `revision`. This names the expected result, **not** a sandbox policy or a new worker route. The reviewer still needs a separately enforced read-only launch. Reconcile every outstanding ID on wake or restart, not just the one named by a coalesced wake. Reading does not claim, acknowledge, requeue or publish anything.

- Exit 0 returns `pending`, `no_finding` (blocked, cancelled or needs clarification), or `finding`. Only `finding` carries review evidence. Attribution comes from the current login, engagement, approved revision, active direct membership and matching submission. A finished result requires the archived envelope and delivery generation. The native reader checks the finding shape, rejects blank locators and explanations, and checks the verdict against the findings. The SQL projection alone is not that validation.
- Exit 10 withholds a missing, inaccessible, changed or unbound result. Exit 2 includes invalid review data; 3 indicates unreachable storage. Never infer a clean review from missing evidence or resubmit solely because readback failed. A changed item version requires reconciliation with the supervisor.
- Findings remain attributed testimony. A matching revision label does not prove which checkout was read, or that a claim is true. Neither the result nor its verdict grants acceptance or publication rights.

### Attach a finding to a Lung conversation

The trusted supervisor can expose **one existing result** to an authorized chat via `lung-queue finding-port ENGAGEMENT_UUID ITEM_UUID`. It speaks Lung's `2024-11-05` stdio MCP dialect. Example `LUNG_MCP_SERVERS` entry (replace the absolute path and both canonical UUIDs):

```json
[{"name":"assignment","transport":"stdio","command":"/opt/lung/bin/lung-queue","args":["finding-port","00000000-0000-4000-8000-000000000001","00000000-0000-4000-8000-000000000002"],"allowedTools":["finding"]}]
```

`mcp__assignment__finding` accepts no arguments. Every call uses the same reader as `assignment-result`, not the wake payload or a cached answer. The port offers no submission, acknowledgment or queue-list operation. A read refusal or database failure returns a generic tool error, not driver text. A status of `pending` is a successful read, not permission to resubmit.

Use a trusted launcher and dedicated result-only login; provide its database settings outside prompts and source control. The subprocess inherits its launch environment. Isolate the credential from other tools and never attach a shared pool administrator login. This port narrows **tool calls**, not process privileges. The supervisor must keep the correct binding, model disclosure policy and private journal together across turns. Approval to deliver a finding includes sending it to the conversation's model and retaining it in the journal. A later refusal prevents a new read; it cannot recall earlier disclosures. Never reuse that journal for another authority.

On a build host, build `lung-agent` and `lung-queue`, then run `LUNG_Q="$PWD/.lake/build/bin/lung-queue" pool/conformance.sh --keep-image` with `LUNGQ_SERVER_HOST` unset. L28–L29 use a disposable database and scripted loopback replies. This is a pull operation, not background notification or automatic assignment creation.

**Replay contract.** Reserve `mcp__<server>__finding` for this port. Use an absolute executable path ending in `lung-queue`, the exact `finding-port` arguments above, and the same qualified name. Native model continuation and recovery check successful finding calls from the journal against a fresh scoped read using the supervisor's `LUNG_MCP_SERVERS`. A client-provided ACP override alone cannot authorize a replay. Keep signatures required. Unrelated sessions and failed reads require no finding lookup.

If the binding is missing, ambiguous, denied, changed or unavailable, the wake refuses rather than sending the old finding to the model. A pending assignment can progress at the same engagement, item and revision; a previously delivered finding must match the current model-visible result exactly. A truncated result may therefore require a fresh, separately authorized session. Never repair this by stripping journal records. This check governs a wake, not later changes during the running turn, access to journal files, independent history readers or material already disclosed.

### Delegate a preauthorized investigation (0064)

Give a trusted supervisor the ability to attach **one** `lung-queue delegate-port ENGAGEMENT_UUID ITEM_UUID` to a conversation. This is a separate stdio MCP capability from `finding-port`. The only offered tool is `delegate` with no arguments. The supervisor selects the approved packet before launch; the model cannot supply a new brief, project, target, priority or recipient. The selection is a capability, not proof that the latest user message authorizes a particular action. Attach it only when submission of that packet is already authorized.

[Migration 0064](migrations/0064_delegate_finding.json) adds `lung_engagement.submit_finding(uuid,uuid)`. It requires the exact engagement/item pair and a `finding` packet with a revision, then uses the existing submission transaction. Grant only schema usage and that function to a dedicated producer login; do **not** grant `submit(uuid)` or `lung.send`. Grant `result(uuid,uuid)` separately for reading. The login can invoke its database grants independently of the tool, so scope enrollment accordingly. Keep the supervisor, executable, database role and journal outside untrusted control.

For an isolated rehearsal, add this second entry beside the `finding-port` entry above, with the same coordinates:

```json
{"name":"reviewer","transport":"stdio","command":"/opt/lung/bin/lung-queue","args":["delegate-port","00000000-0000-4000-8000-000000000001","00000000-0000-4000-8000-000000000002"],"allowedTools":["delegate"]}
```

`mcp__reviewer__delegate` returns a submission receipt, not a completed investigation. Reconcile uncertain delivery with the same binding; never mint a replacement as a retry. `mcp__assignment__finding` can read `pending` while the work is leased and later read the reported evidence. Replaying a finding uses only the reader. L30 exercises this sequence with the native supervisor and scripted models. No worker is launched by this port. Do not enroll live sessions without a separately authorized report supervisor and resource controls; ordinary code workers are not that supervisor.

### Prepare selected source for a finding

From a trusted local repository, the supervisor can prepare a **draft**, without a database connection, checkout, grant, worker or model call:

```sh
printf '%s\n' 'Trace the selected launch path. Cite file and line numbers.' |
  lung-dispatch finding-source "$approved_commit" src/entry.lean src/launch.lean
```

Use a full lowercase commit ID and literal, repository-relative paths. Git must support `--no-lazy-fetch`. The command reads regular UTF-8 text blobs from that commit, not the index or working tree. It rejects moving refs, directories, links, malformed UTF-8 and NUL-containing files. Exit 0 emits one JSON object with `revision` and `intent`; the latter is a JSON string containing the question, instructions and selected paths, blob IDs and complete texts. Exit 2 means no usable packet; 3 means an I/O failure. Check success before using output.

The **trusted supervisor** chooses the repository, commit and disclosure scope. Only select public material approved for every queue, archive, journal and model recipient. Do not log this output or put it on a command line. Review the whole draft before incorporating both fields together into a 0061 assignment. `finding-source` refuses the whole packet if the agent's existing redaction would alter the serialized request. The supervisor repeats this check on a claimed ticket, before contacting the broker. That late refusal can leave a reserved attempt. Redaction stability is not secret clearance or attestation of later edits. It grants no workspace access or execution rights. A manually supplied packet can still misstate its origin. Check reported citations against the original blobs.

### Supervise one finding (0065)

`lung-dispatch finding ITEM_UUID` is a one-shot supervisor for supplied evidence, not a queue poller, code worker or publication route. It consumes a separately issued [launch grant](migrations/0065_finding_launch.json) for a submitted item. Only assignments with empty `deps`, `keys` and `needs` are eligible. The owner binds a dedicated login OID, expiry, lease seconds, heartbeat, poll and termination grace in milliseconds. Grant the login schema usage and only `lung_engagement.take_finding(uuid)` and `lung_engagement.progress_finding(uuid,bigint,int,jsonb)`. Do not give these rights to the Captain or the model. Use the database environment pointer, not a project checkout.

The operator supplies an absolute trusted `LUNG_FINDING_RUNNER` outside the workspace. It must provision an authorized model and execute the native agent with the supplied arguments unchanged. The child starts in private scratch with a cleared environment, `--reviewer --no-orient --no-skills --message-file`, no built-in Python and a read-only workspace policy. The request contains only the authorized revision label and intent. The supervisor checks the exit, signed journal coverage, original request and typed nonempty findings. This does not attest a repository checkout, model judgment or runner integrity. The operator must isolate the launcher and restrict provider access independently; clearing the environment is not an OS sandbox.

The claim and single-use attempt commit together. The existing dispatcher supervises the process; an unconfirmed renewal stops it. Only the matching live generation can finish, and a finding cannot grant publication. Exit 0 requires a confirmed finish; 10 means no launch, 2 invalid configuration or input, and 3 uncertain delivery. A process failure may also leave an uncertain attempt. Reconcile from durable submissions, attempts, queue outcomes and recipient observations. Never infer that the child stopped from an expired lease or that the model was called from an attempt row. Never automatically reissue a grant. Local scratch is temporary. Rollback refuses enrolled launches.

For L30 build `lung-dispatch` as well as `lung-agent` and `lung-queue` before running the disposable conformance exercise above. The fixture provisions the grant and invokes the supervisor. This does not implement automatic placement, recovery of an orphaned worker or authorization to run live models.

### Reserve and settle a finding (0066)

[Migration 0066](migrations/0066_finding_funding.json) makes a separate owner-issued `lung_engagement.funding` row mandatory for `lung-dispatch finding`. It binds the launch to one allowance, a positive maximum exposure in integer picodollars and a distinct final meter login OID. The allowance must be a counted `money(USD)` balance with a known amount, no reset, no overage and a claim checkpoint. Its tenant must match and its project ID must name the project or a containing scope. The shared-balance test uses the **same allowance ID** for both projects. That tests contention, not project-provider isolation. It is not a configuration recipe: never reuse another project's provider allowance or credentials. A parent-only reservation does not satisfy the [project execution contract](../docs/composable-engagements/ROADMAP.md#project-execution-contract). Before paid use, require both the project's authorized provider budget and all applicable shared ceilings, and verify the provider and account actually used.

`take_finding` locks the balance and appends to the existing `lung.allowance_ledger` in the same transaction as the pool claim and single-use attempt. The check includes top-ups, settled spend, drift, outstanding per-item reservations and the protected floor. Missing funding, unsupported semantics, inconsistent ledger rows, duplicate item accounting or insufficient headroom cannot start a reviewer. The dispatcher checks the receipt and passes the exposure to the launcher as `LUNG_ALLOWANCE_USD` and `LUNG_FUSE_USD`. These are internal controls, **not a provider-enforced charge ceiling**. An in-flight call can overshoot a fuse. Require independent evidence that the provider or broker bounds the entire exposure before permitting paid execution. Include any other spending against the balance in this ledger under the same admission discipline.

Only the trusted independent meter gets `EXECUTE` on `lung_engagement.settle_finding(uuid,text,numeric)`. After terminal queue state and independently verified final billing, supply item UUID, stable billing evidence ID and actual integer picodollars. The same receipt is idempotent. A conflicting receipt is refused. The full charge is recorded, even above the reservation; only a positive unused remainder is released. Do not infer zero cost from silence or a failed process. Cancellation, timeout and worker completion alone do not release money. Investigate uncertain charges with the recipient; the meter is a trusted port, not implemented provider reconciliation.

Drain legacy finding supervisors before upgrading. Rehearse against the approved ledger and install the matching dispatcher before resuming. Rollback refuses existing funding bindings. L30 exercises a synthetic charge, replay and uncertainty. L31 races two projects and counts actual starts of disposable launcher fixtures. Neither test authorizes an operational cutover.

### Project-bound finding routes (0067)

The Captain's Pi/Agy account is outside this system. [Migration 0067](migrations/0067_project_finding.json) binds the **project's** approved primary provider to each new funding record. Provision the project's provider profile first. The assignment's `route_class` selects hop zero; if omitted the project must have one default primary. The route must reference a same-tenant USD allowance owned by the exact project. Use explicit bearer authentication and a public, credential-free HTTPS base URL (HTTP only for loopback fixtures). This initial path refuses reasoning/cache overrides and does not try another provider. Never put secrets in model IDs, endpoint paths or adapter metadata.

The immutable pin records the selected reference, endpoint, model, versions and allowance, not a key. At claim, renewal and finish, a missing or changed binding refuses progress. The same transaction reserves against the provider account and the separately designated 0066 ceiling. A single account serving both purposes is reserved once. A different ceiling cannot be another provider's allowance. A refused project debit unwinds the entire claim, even with shared headroom. Settlement uses the **pinned** account, not the current route. One meter receipt updates the applicable ledger projections: sum charges, not overlapping projections, for the total bill.

`lung-dispatch finding` passes the resolved `LUNG_PROJECT_ID`, `LUNG_MODEL_CLASS`, `LUNG_PROVIDER_REF`, `LUNG_PROVIDER_KIND`, `LUNG_MODEL`, `LUNG_BASE_URL`, `LUNG_CREDENTIAL_SOURCE` and `LUNG_CREDENTIAL_REF` through a cleared environment. The [OpenRouter finding path](#dedicated-finding-broker) now supplies a credential file. Other providers still require a trusted launcher to resolve the exact project credential and preserve the route. Do not inherit the Captain's keys or host defaults. This is a launcher contract, not a complete provider-side control. L32 uses two local fake recipients requiring different synthetic bearer values; no operational credentials are exercised.

Drain old supervisors before migration. Inventory unconsumed 0066 grants: existing funding is deliberately not backfilled and cannot launch without a pin. Reconcile or explicitly reprovision under new item IDs before rollout. The matching dispatcher requires 0067. Rollback refuses existing pins. Rehearse before paid use; independent broker enforcement and aggregate ceilings across additional accounts remain open.

### Worker broker exposure and deadline

`lung-work` uses the selected profile's exact positive fuse for the broker-backed run. Missing, invalid or zero exposure refuses minting instead of requesting a dollar. The separate legacy router request remains one dollar. [BrokerMint](../spec/LungSpec/BrokerMint.lean) carries USD as integer picodollars internally and sends decimal `limit_usd` and `limit`, a matching integer-string `limit_pico`, and `expires_by` in Unix seconds. The [broker](../cloud/broker/src/index.ts) refuses a decimal that would change on serialization, an elapsed deadline or a replenishing limit for an exact run. It requests the earlier of the deadline and the relative TTL from the provider.

Upgrade the broker before relying on these checks. Older clients without `limit_pico` lack the exact comparison. This constrains the outgoing mint request, not the recipient's accounting. It does not authenticate an individual project's provider account. The finding supervisor still requires a trusted launcher: do not supply it with a fleet-wide bearer as a substitute for a project's credential binding.

### Dedicated finding broker

For `provider_kind=openrouter`, `lung-dispatch finding` now requires `credential_source=broker` and the canonical OpenRouter API base. There is no fallback to a general worker token, personal login or custom endpoint. **Drain old supervisors and provision the scoped authority before switching binaries.** This is a source change, not a deployment recipe or authorization to spend.

- Run the [existing broker](../cloud/broker/src/index.ts) in a dedicated deployment with an **exclusive project management account**, its own `OPENROUTER_MGMT_KEY`, a separate `FINDING_BEARER_TOKEN` secret, and a `FINDING_AUTHORITY` object containing the exact `project` UUID, `allowance_id` and `credential_ref` from the project registry. This is a recipient restriction, not a route selector. No general `BROKER_BEARER_TOKEN` or `PUBLICATION_BEARER_TOKEN` may be bound. Only health and `/v1/finding/openrouter/{mint,revoke}` are served. Provision distinct credentials for every project. A shared management account would defeat revocation isolation.
- The supervisor alone gets the matching `LUNG_FINDING_BROKER_PROJECT`, HTTPS origin `LUNG_FINDING_BROKER_URL` and supervisor secret `LUNG_FINDING_BROKER_TOKEN` from a trusted operator. Never pass them in the assignment, CLI arguments or model context. This principal can mint and revoke within its account; **the broker does not authenticate a database lease**. Restrict the supervisor independently. Do not send these settings to unrelated launchers.
- The supervisor checks a live ticket, requests the exact exposure and deadline, and requires a matching [broker receipt](../spec/LungSpec/FindingBroker.lean). The broker requires upstream name, limit, no reset, BYOK inclusion, expiry and hash confirmation. The native agent gets a temporary `0600` key via `LUNG_CREDENTIAL_FILE`. Use the trusted native runner without key or route overrides. The supervisor renews before starting and attempts revocation after success or failure. Revocation failure returns uncertainty even if the queue already accepted a finding. Check the original receipt and provider account before intervention. Missing or contradictory mint receipts, process loss and unconfirmed revokes require independent reconciliation. Do not remint automatically or release the hold.

Synthetic broker tests exercise two separate authorities. L32 tests the native credential-file reader against local recipients, **not** live broker TLS. Provider metadata compatibility, account ownership, key expiry enforcement, model restrictions and actual final billing require recipient-side operational verification. No key is a publication grant.

### Discover project reviewers (0068)

Run `lung-queue specialists SESSION` from a trusted supervisor with a dedicated PostgreSQL login. `SESSION` selects a durable Lung chat, not a credential. The command takes no project, actor, model or funding arguments. For example:

```json
{"project":"right","specialists":[{"name":"audit","class":"review","version":1}]}
```

The owner must explicitly link `lung.chat_sessions.session_id` to a preauthorized 0061 engagement in `lung_engagement.captain_sessions`. A chat upsert, email or matching project name alone grants nothing. Give a discovery-only login schema usage and `EXECUTE` on `lung_engagement.specialists(text)` only. The call checks the authenticated login against the unexpired engagement, active principal, project and direct membership, and requires the chat's principal, tenant and project slug to agree. Use a separate login for each isolation boundary. This does not authenticate Pi or Agy or distinguish two clients sharing a login.

The roster is a list of candidates, not launch authorization. It selects project-local, read-only `lung.agent_profiles` with exactly the recall and report tools and a primary route referencing a project allowance. It does not assess capacity, balance, adapter compatibility or credentials. No prompts, environment, provider metadata or identity banks are returned. Empty list means authorized but no candidates; exit 10 means unavailable. Re-read before selection. Do not cache across sessions.

Insert the session ID into `lung_engagement.captain_withdrawals` to permanently withhold discovery for that binding. This does **not** cancel assignments or withdraw independent submission, result or launch grants. Bound chats cannot be deleted in place. Rehearse retention and withdrawal before enrollment; rollback refuses existing bindings. L33 exercises the native command against disposable roles and sessions.

### Request a finding from an enrolled chat (0074)

A trusted supervisor can create a private request without creating an executable task. Use a dedicated login with schema usage and only `EXECUTE` on `lung_engagement.request_finding(text,uuid,text,bigint,jsonb)` for this operation. Grant roster and result reads separately as needed. Never give the requesting role approval, pool, launch or funding privileges.

```sh
set -o pipefail
printf '%s\n' 'Trace the selected launch path. Cite paths and lines.' |
  lung-dispatch finding-source "$approved_commit" src/entry.lean src/launch.lean |
  lung-queue request-finding "$session" "$request_uuid" "$profile" "$profile_version"
```

Use a stable request UUID per investigation and select a version from `specialists SESSION`. Only the `revision` and `intent` fields are accepted on stdin. A draft is **not** source attestation. Preapprove the material for the database, including statement logging and backups, before requesting review. The CLI keeps the source off psql's argument list and suppresses driver diagnostics on this operation. Do not send credentials or private material.

- `awaiting_approval`: the response names the engagement and proposed item. The database has only an immutable `lung_engagement.finding_requests` draft, no item or queue entry. An independent owner must inspect the exact packet, session, engagement, profile and source before recording that item UUID and an explicit expiry in `lung_engagement.finding_approvals`. This permits disclosure to the pool, not execution. Never automate approval from the receipt.
- Repeat the **same** request after approval. Under the session and request locks, the function rechecks the roster and creates the queued item, assignment and 0064 submission atomically. `submitted` includes one positive message ID, not a finding. Concurrent retries return the same receipt. Recover via `assignment-result ENGAGEMENT_UUID ITEM_UUID` with its separate grant. Reconcile uncertain responses using the original request, never a fresh UUID.
- `approval_expired` means approval elapsed before submission. The expired record cannot be renewed in place. Exit 10 means unavailable or conflicting; check current access and reconcile before proposing new work. Session withdrawal blocks this request path, not independently granted result access or work already submitted.

The chosen profile binds the read-only tool requirements and default route class, not an individual identity or a custom orientation. Queue `class=impl` is existing scheduling metadata; `deliverable=finding` keeps it out of code dispatch. Launch, funding and provider checks remain independent. [Migration 0074](migrations/0074_finding_requests.json) refuses rollback with retained requests. L34 exercises this path using disposable logins and synthetic evidence.

### Monitor and cancel investigations (0076)

```sh
lung-queue investigations "$session"
lung-queue cancel-investigation "$session" "$request_uuid"
```

These are independent grants: schema usage and `EXECUTE` on `lung_engagement.investigations(text)` for observation, `lung_engagement.cancel_investigation(text,uuid)` for cancellation. **Do not grant queue-wide administrative rights.** Both check the enrolled login, current chat, engagement, membership and withdrawal. They cover only requests created through 0074 for this session. A reconnect can list the requests again without retaining their question, source or receipts locally. An authorized empty session returns `[]`; a withheld session exits 10.

Each row identifies the request, engagement, item, selected profile and version, and revision. No prompt, provider credentials, account details or finding text are included.

- `awaiting_approval`, `approval_expired` and `approved` precede submission. Approval does not guarantee that the selected profile remains eligible.
- `queued` means an undelivered message. `leased` names the current **queue holder** in `lease_host`, not a verified physical process. A missing or expired lease on an attempted job yields `uncertain`, not automatic permission to retry.
- `finding_reported` is a queue outcome, not validated evidence. Use the separately authorized `assignment-result` path. `cancelled` and `terminal` represent cancellation and other terminal outcomes respectively.
- `held_usd` and `settled_usd` are exact decimal strings, counted once per attempt. A null settlement means no final meter receipt, unlike a confirmed zero. Do not infer model usage, process death or provider key revocation from these fields.

Use the **request UUID**, not the item UUID, to cancel submitted work. Exit 0 confirms that the matching queue delivery was archived as cancelled, including a replay of that cancellation. Exit 10 means no confirmation. A draft is not a submitted job. A completed finding cannot be overwritten. The supervisor stops on a refused lease renewal; an in-flight provider request can still complete. Cancellation does not release a financial hold. Reconcile with the recipient and independent meter before any retry. [Migration 0076](migrations/0076_investigations.json) adds only these two functions; removing them does not reverse a cancellation.

### Offline investigation rehearsal (L36)

Use the disposable `pool/conformance.sh` configurations with the native queue, dispatcher and agent built, from a Git checkout with Node supporting TypeScript stripping and OpenSSL. No live database, provider credentials or external inference. The [loopback fixture](finding-fixture.mjs) uses an ephemeral certificate trusted only by the test supervisor, the real broker handler and an in-memory provider account. A test launcher checks the private key file's permissions and redirects model traffic to a loopback recipient. It does not mint the key. Only that run's synthetic credential is accepted.

One enrolled chat requests investigations of six committed Lung files. The scripted response is a delivery witness, not an audit. The success case compares the received request with the complete approved packet, compares each source with Git, recovers a finding through new CLI processes and settles through a separate fixture meter. The other cases cancel with inference in flight, discard the revocation acknowledgment after provider deletion, and supply a packet too large for the fixture model's initial message allowance. A real provider may bill even when a result is unavailable. Uncertain cases retain their holds. Revocation events here are observed by the fixture, **not** persisted in the Captain's board.

## Independent task acceptance

**Upgrade from `v0.2.0`: enroll existing work before switching workers.** The inline gate replaces the unreleased coordinator prototype. It uses the existing validation and repair loop. Historical migrations and records remain intact.

**Batch enrollment covers only the named existing tasks.** Drain the queue and reconcile outstanding publications. Apply migrations 0056–0058 before replacing workers. Keep legacy workers stopped during cutover. Register designated tasks with `required` bindings first. Inventory ordinary items, excluding replacements, handoffs and rescoped work that must inherit a requirement. A trusted owner approves the frozen list of existing item UUIDs as one versioned project policy. Never derive the list from worker prompts or silently enroll every unbound task at dispatch time.

For initial enrollment only, run the following transaction as the policy owner with `psql -v ON_ERROR_STOP=1`. Supply the named variables from the approved policy; `ordinary_ids` is a JSON array of UUIDs. The policy digest covers the approved inventory, repository and target. Do not put private fixtures in the database. Review the returned IDs against the inventory **before** committing. Roll back on discrepancies. The transaction refuses a second project enrollment and skips every previously bound task, regardless of generation. No existing requirement is overwritten.

```sql
begin;
lock table lung_acceptance.project_policies, lung_acceptance.bindings in share row exclusive mode;
insert into lung_acceptance.project_policies(project_id,tenant_id,revision,requirement,owner_id)
values (:'project_id', :'tenant_id', 1, 'exempt', :'owner_id');
insert into lung_acceptance.bindings(tenant_id,project_id,item_id,generation,owner_id,repository,target_ref,requirement,policy_id,revision,policy_digest)
select :'tenant_id', i.project_id, i.item_id, 1, :'owner_id', :'repository', :'target_ref', 'exempt', :'policy_id', 1, :'policy_digest'
from lung.items i join jsonb_array_elements_text(:'ordinary_ids'::jsonb) approved(id) on i.item_id=approved.id::uuid
where i.project_id=:'project_id' and not exists (
  select 1 from lung_acceptance.bindings b where b.project_id=i.project_id and b.item_id=i.item_id
) returning item_id;
-- After comparing the returned set with the approved set: COMMIT; otherwise ROLLBACK;
```

Grant `SELECT` on `lung.acceptance_dispatch` only to a trusted supervisor authorized across the projects it exposes. The view contains classifications, not private packets, and is not tenant-filtered. Verify each queued slug and claim ID as that supervisor:

```sql
select project_requirement,task_requirement from lung.acceptance_dispatch
where project=:'project' and (item_id::text=:'item' or item_slug=:'item');
```

Exactly one `exempt:exempt` result permits ordinary work. A `required` item uses the same worker with an additional validation step. No row, ambiguity, unavailable storage, or a required project with an exempt item blocks ordinary execution. Unregistered ad hoc IDs cannot run. Bind new tasks before enqueue. To suspend, pause admission and reconcile in-flight intents; do not delete bindings or revert to a worker without enforcement.

The supervisor supplies two absolute executables outside the checkout: `LUNG_ACCEPTANCE_LANDER` (trusted vbm-land 0.30+ launcher pinned to the intended remote and branch) and `LUNG_ACCEPTANCE_ASSESSOR` (the owner's evaluator). Neither comes from the item. No `lung-work coordinate` process or challenge service is required. Drain old attempts and resolve outstanding intents before switching. Preserve the old records; do not replay them as grants.

The assessor runs from `/` with a clean environment and five arguments: delivery JSON (`project`, `task`, `message`, `generation`), validated base, commit, tree and worktree path. Read the pinned Git objects, not mutable files. The assessor must verify current authority, policy and the entire delta, run the candidate in isolation, and record the result durably before returning. Exit 0 with exactly `passed` or `rejected` and a newline. Anything else stops validation. Only a generic rejection reaches the repair prompt. The supervisor consumes a pass before one exact-base push; if the outcome is uncertain, stop and reconcile manually.

**Trust boundary:** run the orchestrator outside the worker sandbox. Keep private fixtures, Git writes, publication credentials and trusted programs unavailable to candidate code, including during ordinary build checks. The validator starts with a clean environment; its launcher supplies only read access for validation. Environment clearing alone is not sandboxing. Do not enable a deployment that cannot enforce this separation.

### Cloud credential migration

Before updating the broker, provision a distinct `PUBLICATION_BEARER_TOKEN` in the broker's secret store and the trusted publication service only. The worker's `BROKER_BEARER_TOKEN` no longer authorizes repository writes. Missing or identical bindings disable publication. Move existing publishers to a separate identity before rollout, including ordinary work: a legacy publisher presenting the ordinary worker bearer will be refused. Do not put the publication bearer in a worker container, candidate environment, or task. A dedicated publisher using the cloud lander may select its private bearer variable with `LUNG_BROKER_TOKEN_ENV`. The broker separates principals; it does not verify receipts. Restrict repository write authority to the trusted publication service and allow publication only through the trusted orchestrator for protected tasks. Test refusal with the worker identity in staging before opening admission.

**Not a deployment authorization.** No production runner is bundled. Keep required work suspended until the chosen LAN or cloud implementation has demonstrated these guarantees, including that ordinary workers cannot publish directly.

Design and measurements: the scout report `lung-pool-pgmq-design` (firstmate data). One database, one queue `pool` for every run of every agent, one queue `inbox_<instance>` per long-lived
agent instance, one shared `steer`. The lease is pgmq's visibility timeout (no reaper, no timer, nothing deletes); policy (`choose`) stays in the claimant.

- `sql/lung.sql`: the lung layer over pgmq: idempotent send, claim by id, fenced renew, fenced finish, snapshot (who holds what), outcomes. `sql/grants.sql`: a host role holds the six functions and nothing else.
- `lung-q`: the port as a psql wrapper (verbs, exit codes: its header). The database host is a config value (`LUNG_POOL_HOST`), so it can move.
- `conformance.sh`: the port laws against a real Postgres+pgmq in its own throwaway database (Tier 2 on chef: `scripts/tier2.sh --only pool-conformance`); laws needing a restart or the door role are SKIPped where the run has none. `PGIMAGE` pins the image by digest.
- Tier 1 (`scripts/test_pool_q.sh`) checks the wrapper without a database.
- `git/fold`: the fold of the old git queue, kept only for `pool-fold` (`enqueue status`, `Lung.PoolChooseCheck`). The git queue itself (`lung-q-git`, `git/queue-git`) is deleted.
- `sql/pgmq.sql`: pgmq v1.13.1 as PLAIN SQL (sha256 e861fcbd...463642), for a server whose image has no pgmq extension (the fleet's pgvector Postgres): `conformance.sh --plain` proves it (own labelled container, owner not a superuser).
- `enqueue`, `pool-fold`: the pool's scripts on the port (`choose` is pool/git/fold's, unchanged). The dispatcher is `lung-serve` (started by `loop`): it renews the lease (LUNG_POOL_BEAT 30 s, LUNG_POOL_LEASE 120 s) and stops its worker when a renewal is refused. The shell `claim` is deleted.
- **An item's outcome is typed data, never a sentence.** `lung-work` runs the agent with `LUNG_OUTCOMES=1`, so the run ends in one `Outcome` record in its journal (`done`, `done_with_assumptions`, `blocked(kind)`, `needs_clarification`; decision 0020), and reads it with `lung-agent outcome JOURNAL`: ONE JSON line, printed by the spec's own reader (`LungSpec.Outcome.outcomeOf`/`toJson`; a journal with no outcome record says `{"outcome":"none"}`). The item's outcome is that record mapped by a table: done / done_with_assumptions → `done` (the exit of `scripts/task` then decides `verified` / `noChange` / `finishCheckFailed` / `finishUnjudged`), `blocked(kind)` → `blocked(kind)`, `needs_clarification` → `needsClarification`, no record at all → `blocked(noOutcome)`. The agent's last `report from agent:` line is kept as text for a human to read and decides nothing (it used to: its first word chose the branch). `scripts/task` commits nothing for a run that did not end done or done_with_assumptions: the harness never makes an item's change out of what a blocked run left in the worktree. That hold is `scripts/task`'s own seam, `LUNG_TASK_OUTCOME` (off unless the caller sets it; `pool/claim` sets it to 1), and it is ONE flag: `scripts/task` turns the agent's contract on itself from it (`[ "${LUNG_TASK_OUTCOME:-0}" = 0 ] || LUNG_OUTCOMES=1`, reaching the AGENT through `LUNG_TASK_LAUNCH` and nowhere else), so there are never two switches that could disagree and nothing refuses a run before it starts; with the flag off there is no outcome read and the commit is held behind the finish check alone, as before.
- **A task's repair rounds are ONE session** (decisions 0030 and 0034; the host profile key `sessions`, default absent/`0`: today's
  behaviour byte for byte). With `"sessions": 1`, round 1 runs under `LUNG_SESSION=1` — the agent's `finish` writes a **round end**
  (`LungSpec.SessionRound.endReportR`), not the run's end — and a repair round CONTINUES the same session, in the same worktree, with
  `scripts/task --continue <item> <message-file>`: `lung-agent --continue JOURNAL --message-file PATH` replays the journal and appends
  the message as ONE follow-up event (`LungSpec.SessionRound.continueQueue`), so the round's request carries the whole history the
  worker was shown as a prefix (`LungSpec.PoolSession.session_extend`). The message is the failure **WHOLE**: a short typed header — the kind of round, and the lander's exit code, both of them
  the harness's own values, never a word read out of a log — followed by the lander's COMPLETE output
  (`LungSpec.PoolSession.wholeFailure`): nothing is grepped, cut or summarised, because the file is handed over as it was written
  (a long text is admitted as a pointer by the store, `docs/limits.md`). No digest of earlier rounds is sent: the session is the
  history (the old `rounds.txt` digest stays empty under the key). The journal is ONE file for the task (`task-<item>.journal`: no
  `.rN` renaming), and when the item reaches its terminal state the harness writes the run's end ONCE with
  `lung-agent close JOURNAL --outcome-file PATH` — the same home the agent ran under, so the journal's signature reads. The item's
  outcome is read from the payload of its **last round end**: `lung-agent round-end JOURNAL` prints it (the reader is
  `LungSpec.SessionRound.roundOutcomeOf`, the same `Outcome.decode` `outcome` uses; `{"outcome":"none"}` when a journal holds no round
  end), and the worker reads the round end BEFORE it closes the run (so the round whose outcome decided the item is the one
  that is read, and a journal already closed falls back to its run's end). `repair_rounds` stays what it was — the profile key
  that bounds how many rounds one item is given, which is a bound on what the host spends on one item, not on what a model may
  read or produce (a round is one whole agent run) — and this key changes nothing about it. Tests: `scripts/test_session.sh` (the session rounds) and `scripts/test_cli_golden.sh` (the two file-taking verbs).
- `inbox`: a long-lived agent instance's inbox, `inbox_<instance>`: open, send, take, ack, list, close (the same port).
- `dump`: the nightly `pg_dump -Fc` of the pool database to the NAS (a backup: creates, never deletes); a user timer on chef runs it at 03:30 (recovery point a day).
- **The router: an item's model class and reasoning level are chosen at claim time** (decisions 0030 section 4 and 0034). With the host profile's `route` key set to
  `1` (default: absent, which is today's behaviour exactly — the profile's single `model` and its `agent_env`), the worker runs `lung-agent route ITEM` once after
  the claim and before the agent starts, and the agent's `LUNG_MODEL`/`LUNG_REASONING` are that answer's. The router asks the DECISION MODEL (`judge`, decision
  0026) the two questions of `spec/LungSpec/RouteQuestions.lean` — `class` (a `choice` over `fast < everyday < frontier`) and `reasoning` (a `score` over
  `none < low < normal < high`) — about the item's INTENT ONLY: `RouteRun.intentOf` cuts the ` WORK DISCIPLINE:` clause `pool/enqueue` appends, because the
  harness's own prose inflates the score (0034's measurement). The truth table is `LungSpec.Route.decide`: an explicit `route_class`/`route_reasoning` on the item
  wins, each field on its own (`enqueue`/`task` refuse a name outside its ladder at admission, so nothing unreadable is ever stored), and a FAILED judgement is the
  host's CONFIGURED default (`route_default_class`, `route_default_level`), tagged `default` — never a guess. Which model and which provider reasoning value serve
  a (class, level) is DATA in the profile, and a pair a class does not spell resolves UPWARD to the nearest class that does (`Route.resolve`):
  `"classes": {"fast": {"model": "…", "levels": {"none": "none", "low": "low", "high": "high"}}, "everyday": {…}, "frontier": {…}}, "route_default_class":
  "everyday", "route_default_level": "normal"`. The levels' values are the provider's own words (what `LUNG_REASONING` accepts; a host whose provider has no middle
  value maps `normal` to `low` in ITS OWN data: nothing is mapped in code). The whole decision — class, level, model, parameter, and where each field came from —
  is recorded TYPED in the item's outcome event (`route.routeClass`, `route.routeLevel`, `route.routeModel`, `route.routeReasoning`, `route.routeClassSource`,
  `route.routeLevelSource`; `LungSpec.ClaimPlan.RouteOf`), so every item shows what it was routed to. A router that cannot run or refuses (a profile that spells no
  registry, a non-zero exit) is the host's configured route, both sources `default` and no class or level claimed, and the run goes on. Test:
  `scripts/test_route.sh` (the command, offline, a mock decisions endpoint).
  **A class may also say whether its route needs a cache marker** (`"cache": "breakpoint"`, `LungSpec.CacheMark`): a provider caches a prompt prefix only when the request asks for it
  (Anthropic models: `cache_control: {"type":"ephemeral"}` on one content part) and re-bills the whole prompt without one, while a provider that caches implicitly (deepseek, OpenAI) needs
  nothing — so which route wants it is DATA per class, like `model`: `"classes": {"frontier": {"model": "…", "cache": "breakpoint", "levels": {…}}}`. When the router CHOSE that class,
  `claim` exports `LUNG_CACHE=breakpoint` for the agent with the route's other members; a class without the key, a `cache` of `none`, a DEFAULT route (the router chose no class, so there
  is no entry to read) and the `route` key off change nothing at all. The value is a closed set (`LungSpec.CacheMark.values`): anything else is reported and not appended, and an agent
  given any other `LUNG_CACHE` refuses the line (exit 2, one line naming what it takes). A class entry with no `cache` is a route that needs no marker. Test: the marker itself, `scripts/test_cache_mark.sh`.
- **Any repository** (`repo-cache`, `lung-work`, `enqueue`): a project is any repository of the host's forge by name; its clone URL is host data (the profile's `repo_url` template, `git@host:org/{name}.git`, or `repo_urls.<name>`; `LungSpec.RepoUrl`), handed to `repo-cache` as `LUNG_REPO_URL`, which refuses when it is unset. `claim` clones it on first use into `$LUNG_HOME/repos/<name>` (the host's own ssh identity), fetches it at every claim, makes a plain git worktree from the fresh `origin/main` and runs lung's OWN `scripts/task` (from the lung clone, profile `repos.lung`) against it; the crew jail keeps that repository's own lander files read-only (`lung-protected` (LungSpec.JailProtect): its `scripts/protected-paths.txt`, else `LAND_PROTECTED` of its `scripts/land.conf`, else its `scripts/land-direct`; `enqueue` refuses an item naming one); the finish check is its `LAND_GATES_CMD` if it names one, else its Tier 1 at landing; a verified item lands through THAT repository's `scripts/land-direct` and the outcome is `landed` with the sha; no lander: `blocked(noLander)`, nothing pushed by any other route. Test: `scripts/test_pool_claim_foreign.sh`.
- `task`: THE command to enqueue a real task for any repository (what the firstmate harness calls): `pool/task REPO "intent" --done-when "..." [--files a,b] [--priority N]` mints an id from the repository and the intent, enqueues it through `enqueue` and prints the id; `pool/task --status [ID]` prints the table row (repo, state, calls, seconds, outcome, landed sha, what). For a library that lives inside a family repository (such as `vbm` with `lib/<name>/`), submit with `REPO` as the family repository (`vbm`), `files:` scoped to `lib/<name>/...`, and the area set to the library's; an item submitted against an archived (read-only) repository fails at its push.
- Hosts: `loop`, the share of each machine (a systemd slice with a CPU quota), headroom, any item on any host side by side: `docs/pool-hosts.md`.
