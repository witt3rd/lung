# pool/: the fleet work queue and agent inbox (Postgres + pgmq)

## Supervisor-selected specialist review (1.2.5)

For one exact-acceptance delivery the supervisor can supply `LUNG_REVIEW_COUNCIL` as JSON with `revision` (accepted policy identity), `author` (principal), `roles` (ordered distinct required specialties) and `command` (absolute external reviewer launcher). Invalid policy, a conflicting roster or missing exact acceptance route refuses the task. A configured council runs after validation and acceptance, before publication. The supervisor must select the roster independently of the candidate, not accept a task-supplied command. Do not set a fleet-wide policy for unrelated deliveries. Ordinary jobs without this policy still lack mandatory specialist selection; manual landing is not covered.

The launcher runs from `/` with an empty environment. Arguments: the JSON request from `CouncilPort.Request.json` and the repository directory. The repository is **not** a trusted checkout of the validated commit. The launcher must independently authenticate the principal for the requested role, verify the base, commit and tree, provide the isolated read-only candidate and diff, use accepted skills, enforce authorized spend and deadlines, and retain the signed review before replying. Return exit zero and one object containing the unchanged `request`, authenticated `reviewer`, and `verdict` and `findings` from `lung-agent review JOURNAL`. Never substitute a missing report with empty findings. The launcher, not the model, binds the report. A `fix` returns to the author; a new validation requires fresh reviews. This contract does not provide a deployment launcher or continuing reviewer sessions.

## Recovering a fuse-stopped candidate (0085)

For operator-profile pools apply [0085](migrations/0085_kept_candidates.json), refresh `pool/sql/lung.sql` and `pool/sql/grants.sql`, then upgrade workers and stewards before issuing recovery grants. A worker with permission to open a floor-cap ask stages the Git diff in private Postgres storage during its lease. The original outcome remains blocked. If staging is unconfirmed, check the retained evidence on the source host; a relative path alone is not a shared candidate. Do not grant readers access to `lung_worker.kept_patches`.

A current human `salvage_and_split` answer permits consideration, not spending. Compare the failed work with the current source and outstanding criterion first. Stop if superseded. For still-needed work, commission a **new** bound item with the usual named implementation terms, `kind: "salvage"`, its `item_id` UUID and a `salvage` object containing `ask_id`, `answer_id`, `sha256` (the stored `digest`), `target_base` (full reviewed Git commit), and `decision: "needed"`. The commissioning operator owns that judgment. Do not authorize protected edits or disclosure outside the original project. No automatic tranche or retry.

The store rechecks the answer, original fuse receipt and grant on send and read. Only the current claimant at the reviewed base gets the candidate as read-only evidence. The agent must reconcile it with current work; the host does not apply it. Normal gates still decide publication. Review again if the base moves before checkout. Withdrawal prevents a new read, not use of bytes already delivered.

## Authenticated domain views (0084)

Before upgrading the LAN or edge gateway, apply [0084](migrations/0084_domain_project_read.json) after 0052 and grant `EXECUTE` on `public.lung_gateway_project_read(uuid,text)` only to the trusted gateway database role. Check deployment-specific default privileges; do not expose this principal lookup to application users. Without the RPC or its grant, database-backed reads fail closed. Roll back callers before removing the RPC.

Send exactly one `project` (active project scope slug or UUID) in the gateway's configured tenant. The gateway checks `lung.check_access` for `read` before fetching or serving cached data. A portfolio grant reaches its descendants, not unrelated projects. No role or scope name is a wildcard. A custom edge `authenticate` adapter supplies approved, effective read memberships for that tenant, including inherited projects. The gateway does not expand that adapter's graph. An upstream application must independently enforce the requested scope; the domain proxy does not forward end-user credentials.

## Exhausted deliveries

Apply [0081](migrations/0081_retire_exhaustion_reset.json) before enabling the updated dispatcher. It removes the 0053 outcome trigger that reset delivery counts, not dependency pruning. An operator-profile dispatch tick runs `lung.reap` before reading the pool, including when no job can be selected. A scoped worker cannot do global maintenance; scoped-only installations still need an authorized operator to reap.

`runFailed` with typed cause `leaseLapsed` terminates the queue delivery, not necessarily the recipient effect. The steward does not automatically retry or decompose it. Inspect the recipient and reconcile any funding reservation before authorizing more work. Do not infer zero spend from a missing report.

## Steward commissioning and acceptance (0082)

Before rolling the steward, configure `task_budget` in an operator-managed `lung.project_provider_history.payload` for each project that commissions work. Supply both `allowance_usd` and `fuse_usd` as positive decimal strings, allowance at most fuse. Missing or invalid terms refuse a normal steward send. Wake and project-window budgets are not per-task grants. The worker independently enforces the routed ceiling. This is not an aggregate reservation across jobs. To revoke future steward sends, append an event with `"task_budget": null`; omitting the field leaves the last explicit terms in force.

For a supervised wave, put the terms **inside** `task_budget.assignments`, keyed by exact pool IDs, instead of setting a standing pair. Each entry contains `project` (slug), `criterion_revision` (UUID), `allowance_usd`, `fuse_usd` and either `kind: "plan_wave"` or `kind: "impl"` with `deliverable_id`. Give the planner the authorized item names and targets in the initiative brief. No other ID, revision or target is funded. Keep the same IDs across wake retries: the existing queue deduplicates them, and each named job gets one delivery. Review blocked work before commissioning anything else. Revoke the grant when done. This scopes ordinary steward sends, not other queue producers, publication permissions or the provider's final in-flight call.

**Mission and acceptance are not a queue.** `MISSION.md` and `USER_STORIES.md` are the authored sources. The LAN operator publishes a reviewed snapshot in the project scope's `metadata.mandate` (`revision`, `mission_blob`, `stories_blob`, `goals` keyed by goal UUID). `metadata.problem_statement` and the project statement carry the mission. The goal detail view and the steward read the same objective, result definitions, epics, story criteria, verdicts, qualifications and evidence. Epic history references existing initiative IDs; it does not reparent them. A goal's existing operating metric and target remain distinct from scorecard definitions. Register measurement definitions in `metric_definitions`; never invent readings, dates or targets to populate numerical `key_results`.

When either source blob changes, compare the published revision to the current files before relying on the snapshot. Reconcile by stable story identity, not position; preserve the old references and review changed links, exclusions and verdicts. Publish both pointers and their projection in one transaction against the previous snapshot. Check counts and exact text against the sources and trace the goal through both readers. Updating the snapshot does not activate initiatives, populate checklists, grant funds or mark work accepted.

**Idle project assessment (0053).** To request a recommendation without authorizing an edit, give the project exactly one entry in `task_budget.assignments`, keyed `direction-<project_id>-<criterion_revision>`. The entry has `kind: "direction"`, `project` (slug), `project_id`, `criterion_revision` (a fresh operator-issued reference for the review), `context` (nonempty public brief, sources and limits), `allowance_usd` and `fuse_usd`. On a live planning wake with goals and no active initiative returned for planning, the implicit project steward submits a read-only report via the ordinary pool. The same grant cannot pay for a second send. Inspect the finding by ID; it is not an approved initiative or a grant for engineering. Never put private material in the brief. Clear the grant with `task_budget: null` when finished.

**Reviewed verification → planning only.** `lung-steward --prepare-plan` reads one JSON object on stdin; it never connects to the store. Supply `project` (UUID), `goal` (slug), `goal_id` (UUID), `story`, `revision` (observed checkout) and `proposal` and `review` (each a JSON string encoding its own `project`, `goal`, `story`, `revision`, numeric pool `id` and raw `reply` string). A proposal reply carries `disposition: "propose"`, `scope: "isolated_verification"`, `goal`, `story`, `title`, `rationale`, `done_when`. An independent review reply carries `proposal_id`, `decision: "approve"`, `reason`. Any other decision or malformed input refuses with exit 2. No parsing of human reports.

This checks consistency, not provenance or permission. The commissioning operator must bind inputs to distinct archived findings and their original grants, verify that the reviewer received the exact proposal, and recheck the live project, goal, unmet criterion, source revision and holds before admitting the draft. Use the returned slug, `next_step: verify_outcome` and unchanged criterion. Issue a named `verify_outcome` grant keyed `verify-<initiative_id>-<criterion_revision>` with those database IDs, `project`, `project_id`, `kind`, `allowance_usd` and `fuse_usd`. The steward asks for a finding on the existing checklist and prior items, not a `plan_wave`. The worker cannot submit a DAG from that report. Leave proposed edits pending until independent evidence establishes a gap and separate authority permits the change. A new wake cannot reuse the same grant for a second delivery. Reconcile prior sends before retrying.

When applying 0082, update `lung-steward`, `lung-dispatch` and `lung-serve`. The pool loop runs `lung-serve`, which embeds the dispatcher. Updating only `lung-dispatch` can leave pool outcomes without the full `landedCommit` required for verification. The normal steward stamps the checklist revision onto the assignment. For a future landing, omit the commit from the requirement. Keep the expected artifact, path and verifier fixed. A trusted verifier can resolve `lung.bound_landing(initiative_id, criterion_revision, deliverable_id)` through its existing restricted port. It returns the full recipient commit only for one matching archived delivery and landed outcome. Null means no unique match, not permission to use HEAD. Verify the object and its inclusion in the intended repository independently. Do not give workers general mark authority. Deployment-specific pinned-target views must explicitly bind the new lookup before relying on future landings.

A final current verified mark closes an eligible active initiative in the same update, without a planner submission. All non-waived entries must have current linked passes, all work must be landed or cancelled, and no owner decision may be pending. This does not manufacture evidence for older marks or authorize publication.

## Targeting a checklist entry

Apply [0078](migrations/0078_item_deliverable.json) and upgrade the plan worker and steward before submitting bound plans. Set `deliverable_id` on the planned item to the exact `id` of a checklist entry in its initiative. An item slug is not a deliverable ID. Omit the field for unbound work. Existing rows are not inferred or backfilled. A replay cannot change an existing item's target.

Dispatch uses the checklist's current `done_when`, not planner-supplied text. A missing, ambiguous or blank criterion cannot dispatch as generic work. This association does not authorize acceptance or pin a requirement revision.

## Portable read-only worker inputs

`cloud/worker/Dockerfile` packages the task tools under `LUNG_TOOL_ROOT`. It does not supply an operator identity. Provide a readable mesh at `$HOME/.lung/mesh.json` or set `LUNG_MESH` to its absolute path **inside** the container. `LUNG_HOME` alone does not select a mesh. Supply the mesh as operator configuration, not a host checkout. The minimal isolated profile is illustrated in `scripts/test_cleanroom_db_bootstrap.sh`.

For a scope provider, `credentials.<ref>.scope.names` is the argv of a command that lists the key names, not a list of the names themselves. The command and `scope.launcher` must both be available inside the container. Keep actual credentials out of the profile. In `LUNG_WORKER_MODE=once`, verify the resulting report from the queue: successful supervisor exit alone can accompany a blocked assignment.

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

The worker requires an exact receipt before broker mint or orchestration. The transaction locks the allowance, rechecks the routing, balance and active pool lease, and records one reservation per message. The meter supplies a unique evidence reference and the observed integer picodollar total after terminal outcome; repeat only the same receipt. Record overrun in full. An unknown charge is not zero: leave the hold in place. Legacy reservations have no proof of non-use. Never relaunch them on a lost acknowledgment. Preserve the queue and message IDs, bindings and ledger across rollback. Drain before downgrade; never drop unresolved reservations.

**Boundary:** This protects reserved headroom, not provider-side enforcement of the last call's cost. The DB trusts the meter's observation. No production metering service, controlled credential ceiling, full queue isolation or signed end-to-end run is demonstrated by the isolated race. Keep paid admissions drained pending those checks.

### Interrupted Git work (0083, restricted `@db` workers)

Drain before applying [0083](migrations/0083_git_recovery.json) after 0075. Upgrade `lung-work`, `lung-orchestrate`, `lung-serve` and `lung-dispatch` together. On the scoped worker login replace the legacy `reserve_job` execution grant with `EXECUTE` on `lung_worker.reserve_job_prepare`, `lung_worker.start_job`, `lung_worker.pin_job` and `lung_worker.prior_job`. Keep the metering login separate. The orchestrator needs the same supervisor database connection as the worker. Do not pass it into the guest. Roll back the schema only before any prepared grant exists.

The store can transfer an unused preparation to a newer live generation under the same routing and money terms. The first successful start consumes it before credential mint or inference. The orchestrator records the validated candidate before sending the push. Configure the item's acceptance binding with the actual destination branch and the host with the corresponding credential-free repository URL. On redelivery, only the exact candidate at that remote branch tip establishes delivery. No new call, push, acceptance mark or settlement is implied by an observation. A moved ref, unavailable evidence or an uncertain start needs reconciliation; the original hold remains until the meter records actual spend. A verified delivery is not beneficiary acceptance.

### Acceptance lookup for restricted workers (0073)

Apply 0073 after 0058 and 0069, before upgrading database-backed workers. Grant only `EXECUTE` on `lung_worker.delivery_policy(jsonb)` to the enrolled login, not `SELECT` on `lung.acceptance_dispatch`. The session must own a live `pool` delivery at the requested generation and the current project policy must match the binding's tenant. The worker compares the returned body to the claim before checkout. Missing or ambiguous policy, a different envelope or a completed delivery cannot supply an exemption. This check does not authorize publication or isolate other queue operations. Drain dependent workers before removing the function; never substitute an administrative login.

### Scoped fixed-host queue (0075)

Apply [0075](migrations/0075_worker_queue.json) after the queue routines, 0058, 0060 and 0069. `lung-serve @db` now uses `lung_worker` for `draining()`, `snapshot(text)`, `outcomes(text)`, `claim(text,text,int)`, `renew(text,bigint,int,int)` and `finish(text,bigint,int,jsonb)`. Grant only those six queue functions plus the separate profile, routing, policy and funding access above. Do not grant `in_scope`, the global queue functions, `lung_host` membership or direct table access. Audit effective privileges including inherited roles. File-profile and administrative clients are not scoped by this change.

Require an enabled fixed capacity row and the enrolled host's active project and tenant policy. The canonical `pool` only is supported. Every admitted envelope needs matching project slug and UUID; a supplied tenant must also match. Missing or conflicting project coordinates stay invisible. Verify producer authentication and reconcile historical messages without tenant coordinates before any project reassignment. Archived outcomes depend on the original envelope remaining available. Cross-project dependencies require a separate authorized projection. Do not treat a filtered empty queue as proof of completion.

Unknown drain status stops new admissions. Rehearse a real claim, drain, renewal, terminal write and retry with the restricted login. The cleanroom supervisor checks an unplanned refusal, then runs a seeded, acceptance-exempt job through the compiled worker, orchestrator and jailed agent. The restricted login claims and reports it. A loopback model supplies two calls. The test checks the full commit and file at a disposable Git recipient, computes simulated charges from provider request bodies, then settles twice under a separate meter login and checks the balance. A second worker publishes to a distinct recipient ref, but the fixture withholds its report to simulate supervisor loss. Redelivery cannot fund another launch. After lease exhaustion the queue records a block, even though the recipient has the commit. The hold survives until the meter settles from the second pair of requests. Request order identifies the two jobs only in this serial fixture; production needs authenticated per-job receipts. The launcher, provider and publication port are fixtures. Run under the pinned toolchain environment. This does not demonstrate production credentials, independent acceptance, or a steward-to-worker handoff for that job. This is not complete job qualification. Drain before reverting; never compensate for missing grants with the global host role. Keep 0075 until no scoped caller remains.

### Remaining worker operations

Source baseline `8eeeb0c1`. This is a caller inventory for the first bounded job, **not grants to apply**. The existing queue derives `lung.host()` from `session_user` by removing `h_`; `HostProfileDb` resolves `LUNG_HOST` or hostname, and file profiles also exist. These can disagree. A name, matching prefix, successful connection or correctly shaped profile is not authorization.

Authenticate a dedicated login per tenant/project/host binding for the pilot. Resolve all current bindings from the database session, never by filtering with a requested host. Reject zero, duplicate, inactive, mismatched or ambiguous bindings before returning a profile. A privileged routine's effective role is not its caller. A pool that collapses callers onto one backend login must establish equivalent authenticated isolation or refuse this mode. Do not infer scope from environment, file, queue body or guest input.

| Operation / caller | Existing surface to trace | Minimum permission and paired refusal |
|---|---|---|
| Bootstrap: `lung-serve`, `lung-work` | [HostProfileDb](../spec/LungSpec/HostProfileDb.lean), `PoolQueue.hostsPorts`, `lung.schema_version()`, `host_profiles` (0002) | Read compatible schema and **own projected profile** only. No list, upsert, foreign repository or secret-bearing fields. Try a forged host and conflicting file profile. |
| Inspect and admit: `DispatchTick` | [PoolQueue](../impl/Lung/PoolQueue.lean) `snapshot`, `outcomes`, `capacity_pools`, `claim` (0017, 0059, 0060) | Scope queue rows and outcomes before exposure. Permit own heartbeat and atomic capacity-checked claim, not direct pool writes. Race the final slot and refuse while draining. Only enrolled workers fail closed on a drain query error. Never treat the precheck as a grant. |
| Lease and recovery: supervisor | [queue routines](sql/lung.sql) `renew`, `finish`, `hold`, `outcome`; [ServeMain](../impl/Lung/ServeMain.lean) reattachment; 0053 exhaustion handling | Require matching queue, message, host and current generation. Reconcile after expiry, prove stale completion refused and exhaustion terminal. Keep global release, cancellation, queue administration and repair privileges separate. |
| Route: `WorkMain` | [ProviderConfig](../spec/LungSpec/ProviderConfig.lean) provider and model-route reads (0030, 0033–0034), credential broker | Permit only assigned project routes and scoped execution credentials. Deny provider edits, other projects and credential administration. Confirm the selected model actually runs. |
| Budget: runtime and steward | [AllowanceWire](../spec/LungSpec/AllowanceWire.lean) allowance and ledger reads, version-fenced debit, shadow log (0011) | Resolve own allowance, permit only the intended accounting transition. Refuse wrong tenant, stale version and insufficient balance. No budget administration. Trace actual use rather than assuming every codec is called. |
| Plan and report: steward | [Steward SQL](../spec/LungSpec/StewardRun/Sql.lean) goals, initiatives, items, dependencies, asks, capacity projections, cursors, reports, incidents, deliverables, outcomes; 0054 plan submission | Use a separately scoped steward service for plan mutations, sends and reports. Worker may submit its result, not self-assign planning authority. Observe a complete plan and report, and deny unrelated reads/writes. |
| Publication and delegation | `lung.acceptance_dispatch` for policy lookup | No routine worker assessor, publisher, owner or identity-administration grant. The inline gate does not need the prototype reservation or challenge grants. |

**First isolated observations (schema through 0068):** Binaries built at `v0.2.0` could ping and snapshot under a non-admin host login but `lung-serve @db` was denied `host_profiles` and the steward was denied `goals`. [Cleanroom probe](../scripts/test_cleanroom_db_bootstrap.sh): a fixture-only row policy bound to the authenticated login allowed the intended profile and hid a second, existing host. The signed-tag build and candidate build passed this exercise. The subsequent steward still uses a provisioning identity and dispatch uses a file profile; neither counts as restricted end-to-end operation. The production reader now rejects ambiguous or wrong-host results, but that is not a database grant or a trusted binding. No deployment should copy the fixture as a migration.

**Remaining evidence:** On an isolated migrated database trace actual signed binaries, including children and retries. Record authenticated/effective roles, membership and role-switch closure, ownership, public and inherited grants, routine execution context, row policies, exact operations, typed refusals and recipient state, without credentials. Verify the login has no administrative, role-management or row-policy bypass powers. Test same-host cross-project and cross-tenant isolation, alias collisions, missing bindings and database failures. The migration numbers above are code landmarks, not a validated deployment sequence. Keep workers drained if restricted authorization cannot be established.

## Ask a worker for a text reply

From a trusted operator shell with the normal pool connection (`LUNG_Q` selects the queue binary), set `LUNG_PROJECT_ID` to the enrolled project's UUID. Use a unique, authorized item slug. Pass `-` if you recover by ID (as Pi does); the queue retains normal project steward routing. Replace `-` with a registered inbox name only if you consume its wakes:

```sh
pool/task --report demo question_1 - 'What does the release check verify? Cite the source.'
# Continue other work. Retrieve by ID:
pool/task --result question_1
```

Submission returns the ID immediately, not an answer. For `outcome_wake` messages on `pool`, `lung-serve` runs the steward only when the `steward` field is `steward:<project>` for the nonempty `project` field. A custom recipient needs its registered inbox. Otherwise the supervisor records a blocked `misdirectedWake` for the notification alone; the original result remains retrievable by ID. The normal `pool/loop` → `lung-serve` → `lung-work` path handles placement, checkout, routing, budget and cleanup. The worker uses a chat turn with a read-only worktree instead of the code orchestrator. It skips preparation and build hooks. The terminal `finding` outcome includes `body.reply` and `body.revision`, not a landed SHA. Code still requires a candidate. `pool/inbox take captain_1` leases a wake; acknowledge with `pool/inbox ack` after recovery. Wakes coalesce. Check every outstanding ID, not only the one in the wake. `--result` exits 10 if unavailable. Reuse the same ID after an uncertain send.

This is an operator client, **not** an access boundary: result lookup filters the ordinary pool outcomes locally. Only submit material appropriate for that queue. Existing project and item policy must allow ordinary execution; no command creates grants or overrides required software acceptance. Upgrade workers and their `scripts/task` together before use. The non-code marker keeps this work off dispatchers that understand the previous report-only refusal. No Pi/Agy plugin or separate service is required to invoke the shell command.

## Fixed-host claim admission (0059)

Two sessions can observe the same free slot. `lung.claim` now serializes `pool` claims on the existing `lung.capacity_pools` row for the login's fixed host (`lung.host()`), not the Captain, project or caller-supplied profile. A disabled, draining, zero-slot or stale host cannot take work. The ordinary snapshot/renew heartbeat still applies. A full host gets no claim: the message stays visible with its delivery count unchanged. Inbox queues remain independent.

A slot here counts a distinct outstanding `(host, pool, msg_id)` in `lung.hold`, not a physical process. Lease expiry by itself does not release it to unrelated work. The same message can be redelivered with a new generation. Terminal finish, cancellation or reaping clears its holds. This does **not** establish that an old worker stopped. It does not constrain unregistered logins, elastic starts, other queues, scope totals or spend. Do not enable concurrent fleet fan-out on this evidence.

Before rollout, verify login-to-host mapping, heartbeat and actual operator-approved `max_slots` (including historically seeded rows). Upgrade dispatchers before installing the new claim function: older drivers can busy-retry a visible but declined message. The driver rereads after a loss. With 0060 it excludes pending IDs already tried during this tick so another scope can make progress. Rehearse both [queue SQL](sql/lung.sql) and [migration 0059](migrations/0059_fixed_host_claim.json), which restores this definition after migration 0032 in bootstrap order. Rollback of 0059 restores the previous unfenced claim behavior; do not assume it preserves admission.

## Shared project slots (0060)

[Migration 0060](migrations/0060_shared_scope_claim.json) adds a second check to the same `lung.claim` transaction. A project consumes one slot in each containing scope, regardless of claimant login or Captain. Only `contains` edges propagate occupancy. A diamond counts a held message once per ancestor. No depth limit applies. An inactive ancestor or a full cap refuses the claim without consuming a delivery. A null cap imposes no numerical limit; zero admits nothing.

**Compatibility check before deployment:** once a project scope exists, every `pool` message naming a project must resolve by `project_id` or scope slug (both must agree if supplied). Inventory outstanding messages, including project-tagged wakes, and check the canonical project IDs from 0052 before enabling this on any host. Unknown or mismatched projects remain pending. Queue-only installations without project scopes, messages with neither identifier, and other queues are not covered by this guard. It is not authenticated engagement attribution. Do not treat a missing project tag as permission to run unscoped work.

Use `READ COMMITTED`. The function locks scope metadata against edits, takes bounded ancestor row locks in UUID order, then reads occupancy in a **new statement**. Locks last to transaction end. Keep transactions short. Occupancy comes from the current graph and distinct held message IDs, including expired but unsettled holds. Reconcile outstanding work before changing scope membership or shrinking caps. An old dispatcher can stall behind a refused priority item: upgrade dispatchers first. Reverting the migration restores 0059 and removes cross-host enforcement.

This boundary governs queue leases, not all worker starts. It does not reserve cloud instances, provider calls, memory or money. L25 in `conformance.sh` exercises the database boundary; the Lean dispatcher checks preserve held file keys and landed dependencies when deferring a refused item.

## Worker broker exposure and deadline

The worker sends the selected positive class fuse as decimal USD and exact string `limit_pico`. The [broker](../cloud/broker/src/index.ts) rejects decimal drift and replenishing limits for exact requests and uses the earlier of `expires_by` (Unix seconds) and the TTL. Legacy router requests remain one dollar. This constrains the request, not final billing.

## Upgrade: retired prototype

[0077](migrations/0077_retire_investigation_prototype.json) retires the separate investigation path. Stop old clients before upgrading. Do not reuse their broker deployment, grants or credentials. Fresh bootstrap omits the retired migrations; versioned history is unchanged. At pgroll completion removal requires **all twelve tables empty** and refuses unexpected dependencies. If blocked, stop for owner reconciliation; never purge records to pass the check. Old scoped journals cannot be reauthorized and are refused on continuation. Historical report outcomes remain readable, never proof of landed code.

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
  `.rN` renaming). Before archiving, `lung-work` opens the signed journal under a writer fence with the run's own key home.
  `PoolSession.terminalRecord` translates the final typed dispatcher report (including citations) into one run end only at a
  round boundary. Missing or malformed reports never close a run. A journal failure cannot undo or repeat publication.
  This closes the local session, not beneficiary acceptance or memory promotion. The item's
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
