# Memory rollout: enable memory slowly, one thing at a time, measured, starting empty

Status: a plan (documents only; nothing here turns anything on). Written 2026-11-22 for the owner. Every phase is the owner's switch: this page says what the switch is, what is read before and after it, and how it is undone.

Read with: `docs/decisions/0073-lung-memory-via-prospecta.md` (the provider, the banks, ZDR, the switch), `docs/decisions/0076-memory-is-judged-and-reflective.md` and `docs/studies/memory-integration/redesign.md` (recall is judged, retain reflects and stages), `docs/studies/memory-integration/README.md` and `slices.md` (the gaps and the slices that make the phases possible), `docs/memory-operations.md` (the service, the scratch-bank test, the checks), `docs/fleet-operations.md` (a host, a roll, a reboot), `spec/LungSpec/HealthReport.lean` and `lung-queue health` (the measurements the queue already gives).

## 0. The rules of this plan

- **One thing at a time.** A phase enables ONE capability, in ONE place (one project, one host), for as long as the comparison needs, and nothing else changes in that place meanwhile (no other profile change, no model change, no roll of the host's binaries, if it can be helped; when a roll cannot wait it is written in the phase's log and the comparison reads across it).
- **No numbers of our own.** No fixed count of items, no fixed length of a phase, no threshold that decides by itself (AGENTS.md; `docs/limits.md`). A phase ends when a measured comparison is clear or when the owner calls it. Whether a difference is "clear" is stated as a comparison with the spread the control stream shows on its own (section 3.4), never as a constant. The thresholds of the judge are profile data, probed on real inputs (redesign 6.2), not numbers written here.
- **Progress is a decision.** Whether a phase worked is read from typed records by a function or decided by the owner; it is never read from the prose of a report.
- **Flags have exits.** Each switch this plan introduces (the host profile's `memory` object, its capability keys, `memory.judge.mode`, `memory.reflect.mode`, `promote`, the tool list) is created with the phase that enables it and ends in one of two ways: it becomes plain host configuration when the phase passed, or it is deleted with the code behind it when the phase failed. The review of each is the phase-boundary decision, so no flag outlives the rollout by default.
- **Documents and data only here.** The plan asks for no new code. Where a phase needs something that does not exist, it is a readiness item of P0 and a slice already named in the study.

## 1. Where we are, and the owner's two corrections

Memory exists and is OFF everywhere: no host profile carries the `memory` object (`docs/pool-hosts.md` has the example, commented). What is built: recall before the first model call, an automatic retain of the typed outcome at a run's end, and two tools (`memory_search`, `memory_retain`) (0073, slices 1 to 10).

**Correction from the owner's review (2026-11-22).** What is built is not what is wanted:

- the recall injects UNJUDGED hits ranked by the provider; wanted: JUDGED recall (the provider's hits are candidates, a judge decides each, an empty set injects nothing);
- the retain writes VERBATIM run artifacts (the brief, the outcome line, the report); wanted: REFLECTIVE retain (a reflection formulates lessons, a judge checks and routes each, they land in a STAGING bank, a review promotes them).

Consequences for this plan, and they are not negotiable inside it:

1. **The current verbatim retain is not enabled in any phase.** A phase that attaches a write bank to a run is a phase of the reflective retain with staging (P2 on), never of `briefText`/`outcomeText`/`reportText`.
2. **The judged recall has landed before P1; the reflective retain with a staging bank has landed before P2** (redesign section 8: slice 13 before any recall, slice 17 before any write bank). Until slice 13, no profile may carry a `memory` object.
3. **The `memory_retain` tool as built writes straight to the bank workers recall from.** It is not enabled as built in any phase. In P3 it is enabled only in the form the redesign gives it (a proposal the reflection reads, writing to a staging bank or nothing); if that form is not what landed, the owner decides at the P3 boundary (section 4, P3).
4. **The lung-first rollout starts with NO seeds** (owner review, 2026-11-23): the oversight agent's 29 draft notes were reviewed under the admission test (section 5)—the procedures become skills in `.agents/skills/` (a separate queued item), the rules are already in charters or decisions, and four candidate facts failed because they are already in an indexed document (`docs/studies/memory-integration/design-docs-index.md`) or are procedures. The banks start empty and fill only through the staged reflective retain, owner-reviewed (P2). Section 5 states the admission test and the format if a future project ever seeds.

Decision 0076 is marked "proposed". This plan follows the owner's review, which states its requirement; the owner's acceptance of 0076 is the first readiness item of P0.

## 2. What the plan depends on that does not exist yet (P0 delivers it)

The study found (README sections 1 to 3, gaps G1 to G15, G23): memory is invisible to telemetry in the way that matters (no hit/miss, no time, no cost record), no health report can speak of memory, the pool cannot enable one capability alone (the `memory` object attaches three banks, a write bank and both tools together), nothing joins a retained note to an item (the run id is random), and there is no way to remove a note. The slices in `slices.md` (S0 to S13, W1 to W3) fix these; the redesign's slices 11 to 20 build the judged and reflective parts. P0 is "those have landed", item by item, not "the work is progressing".

## 3. The method, common to every phase

### 3.1 What is measured, and from which typed record

Everything below is read from typed records the system already writes or that a P0 slice makes it write. None is read from the text of a log or a report.

**The queue's own measures (the health report: `HealthReport.report`, `lung-queue health`)** per window, per project and per host, in integer arithmetic, `none` when there is no denominator:

| Measure | In the report |
|---|---|
| landed rate | `landed` against `rows`; failure share = blocked over landed plus blocked (cancelled excluded) |
| share landed on the first try | `firstTry`: landed rows whose `rounds` is 1 over landed rows that reported rounds |
| rounds | each row's `rounds` (distribution read from the rows; the report states the first-try share) |
| calls | `calls`, the sum of what rows reported |
| cost | `spentPico` (the run's own spend, never memory's) |
| wall time | `wallP50`, `wallP90` of landed rows |
| blocked share by kind | `notLanded`, one group per blocked kind with count and cost |
| cache share | `cacheShare`: cached over prompt tokens |
| busy workers | `busyMicro` |
| per host, per project | `hosts`, `projects` (rows, landed, blocked, cancelled, spend, calls) |

**Memory's own measures** (the typed records of the study and of the redesign; the memory section of the health module is `MemoryHealth`, slice S5):

| Measure | Record |
|---|---|
| recall latency: p50, p90, p99, max, by bank; calls ended `unavailable timeout` | `memory.call {op, bank, outcome, reason, retention, records, bytes, ms}` (S1, W1) |
| hit and miss: share of consulted recalls that found something, records per found recall, by bank (a bank that never hits is dead weight or mis-named) | `memory.call` |
| judged recall: candidates, injected, skipped, judge latency and cost | `memory.recall_judged` |
| recall precision: injected notes that bore on how the work went over injected notes; and, in shadow, missed help among skipped candidates | `memory.recall_judged` joined to `memory.helped` (a hindsight JUDGMENT by a decision model, never a read of the agent's words) |
| per-note recall accounting (section 5.5): `considered`, `recalled`, `used`, `failedAfterInject`, by `(project, class)`; evidence-gated review triggers (`MemoryMeasure.reviewTrigger`) | `memory.call`, `memory.recall_judged` joined to `memory.helped` and `lung.outcome` (`MemoryMeasure.noteAccounting`) |
| notes: reflected, judged, written to staging, dropped by reason; staged then promoted, held, rejected, deferred; owner reversals | `memory.reflected`, `memory.note_judged`, `memory.staged`, `memory.reviewed`, `memory.promoted`, `memory.rejected`, `memory.held` |
| failures by reason (the seven typed words: `transport timeout malformed scope cost provider retention`), unretained by reason, `scope` refusals, `retention` refusals, unattested replies per host | `memory.call`, `memory.unavailable`, `memory.unretained`, `memory.unstaged` |
| cost of memory, apart from the run's: calls, picodollars (or unreported, never zero), tokens, milliseconds, per phase (recall judge, reflect, note judge, review, stage); and its ratio to the run's own spend | `memory.cost`, `MemoryMeasure` |
| **extra prompt tokens**: for each treated run, the prompt tokens added by the injected block (the block's stored size, and the difference in prompt tokens per call against the control stream's runs of the same class), and the change in `cacheShare` | `memory.recall_judged` (injected set, handle sizes), the runs' `usage` records, the report's `cacheShare` |
| wall time added: before the first model call (recall plus judge) and at the end (reflection and judging; the report, outcome and exit code never wait on it) | `ms` of the records above, against `wallP50`/`wallP90` |
| coverage: runs in the window that had memory attached and left no memory record (a silent failure to try) | S9 marker against `memory.call` |

Until a record exists, its row of this table is not measured, and the phase that needs it does not start (P0).

### 3.2 The unit of comparison, and the arm

An **arm** is a stream of items, named by typed fields: a project, a host, and a window. The treated arm is the items of the phase's project claimed on the phase's host; the control is the same project's items on the other hosts (section 3.3). The arm of an item is a function of the host that claimed it and the project, recorded from the plan's typed data (the host profile has the `memory` object, with these capability keys: S9 marker), never inferred from the run's text.

### 3.3 The control, and how comparability is judged

The control for every phase is a **concurrent stream of items of the same project on hosts without the capability**, plus the treated host's **own baseline** taken in P0 before anything was on. Using both lets a host's speed or its habit be told from memory's effect (the treated host against its own past, and against the others' present, both read together).

Comparability is judged in two layers, and says what is a function and what is a judgment:

1. **Code, over typed fields.** Same project; same route class and level (the item's typed route); the same window; the two hosts' profiles equal in every typed field except the memory object (the model, the provider and the route, `verify_rounds`, `calls_per_hour`, the fuse, the worker-time settings: read from the profiles, compared as data); the same binaries (the roll's log). A difference is listed in the phase's record and is a reason to hold the comparison, not to explain it away. This is the point of requiring a host that does NOT also run a different model provider: the provider must not differ between the arms.
2. **What the fields cannot say** (are these items comparably hard?) is a judgment, not a count. The default is structure: the pool assigns an item to a host by the first claim, which does not read the item's content; P0 checks that no label or route sends different kinds of item to different hosts (if one does, the arms are not comparable and the host is not eligible). Beyond that the owner reads the two streams' typed mix (class, level, size of change) and decides at the boundary whether they are comparable. If the owner wants more, a decision-model question over the typed item fields through the Judge port, with a truth table in `spec/` that fails closed, is the only form allowed; it is not part of this plan.

Items are never matched by hand-picking and never by reading their briefs with a rule.

### 3.4 The exit criterion: a measured comparison, not a count

Each phase has a primary comparison and the others it must not harm:

- **Primary** (outcome quality): the failure share and the share landed on the first try, treated arm against control, with the treated host's own baseline beside.
- **Not to be harmed**: landed per day, calls, cost per landed item, wall time (p50 and p90), blocked share by kind (a kind that appears only in the treated arm is the signal to read first), cache share.
- **Memory's own**: its failures by reason, its added wall time and prompt tokens, its cost against the run's spend, and, once recall injects, its precision.

A comparison is **clear** when the difference between the arms on a primary measure is larger than the spread that measure shows on its own between comparable windows of the control stream (read from the P0 baseline and from the control as it continues), and keeps its sign across successive windows. It is clear in one of three ways: **helps** (better on the primary measures, nothing else harmed, memory's own failures explained), **no effect** (the difference stays inside the control's own spread), or **harms** (worse on a primary measure, or any harm event of section 6). The comparison stops when it is clear or when the owner calls it; there is no minimum or maximum number of items. "No effect" is a result: memory that does not help is not widened and its flag is deleted (it costs tokens and time on every run). "Helps" opens the next phase's readiness; it never opens the next phase by itself (section 4: the owner decides at every boundary).

A harm event is not a threshold: it is a typed record of a kind that is never acceptable unexplained (section 6), each of which stops the phase for the owner to read.

### 3.5 What every phase records

A dated entry (a record in the journal of the phase's own work item, not a new file in the repository): the phase, the host, the project, the profile keys changed (names, never values), the window the comparison reads from, the bank inventory with per-bank document counts before and after, the checksum of the verified dump taken at the start, the roll log of the host if any, and the typed verdict. A new document is not created for this: it is the health output and the journal.

## 4. The phases

Order is fixed: **no phase starts before the previous one ends with the owner's word.** Where a phase has a shadow step, shadow is first: the judge runs and records and nothing is injected or written.

### P0. Readiness

**Enabled**: nothing. No host profile carries the `memory` object at the end of P0.

**Where**: every host for the checks that read; the one host chosen for P1 for the exercise of the service.

**Readiness items** (each is a checkable fact; the owner signs the page as a whole):

1. **The integration slices of the study have landed**, in the study's own order: S0 (what is posted is what the journal holds: it still matters for any note the tool writes), S1 to S3 and W1 to W3 (`memory.call`, its telemetry kind, the store migration applied BEFORE any worker emits, the shipper's decoder rolled first), S5 (the memory health module), S6 and S7 (cost and score on the wire; cost absent is never zero), S8 (the run id is the item id, so a retained key joins an item), S9 (the run says it had memory), S10 (the `memory` object has per-capability and per-project keys: this is what lets recall be enabled without a write bank or a tool), S11 (visibility of a project, ZDR per project, memory requires telemetry), S12 and S13 (the documents say what the code does; the operations pages hold the note-removal procedure, the bank inventory, class-bank curation, monitoring, the version check, the egress statement per project class).
2. **The judged recall has landed** (redesign slices 11 to 13: `MemoryNote`, `MemoryRecallJudge`, `MemoryMeasure`, then the wiring with `memory.judge.mode = off | shadow | live`, default off, and the unjudged injection unreachable when set). **The reflective retain with staging has landed** (slices 14 to 17, and 18 for the review) before P2. The contract slice (19: the deletions) is NOT a precondition for P1/P2; because the lung-first rollout starts with no seeds, slice 19 is no longer held back for a seed run.
3. **The real service has been exercised with a scratch bank, end to end, from the host chosen for P1**, in this order, with a capped lung turn (`LUNG_MAX_TASKS=1`, a low `LUNG_CALLS_PER_HOUR`, a `timeout`, a watcher reading the first minute of records; `docs/memory-operations.md` section 4): the boot checks of section 5 of that page from that host; a `retain` creating a `lung-scratch-<tag>` bank (repeat: the same id); `search` finds it with all five fields; a mistyped bank is `unavailable scope`; a judged recall over the scratch bank in shadow and then live, reading `memory.recall_judged`; a reflective retain into a scratch staging bank, read back; `delete_bank` of every scratch bank, then `unknown bank`; no invalid index remains. **And the zero-retention REFUSAL, which has never been run against a real service** (`docs/memory-operations.md` section 9: tested against the stand-in only): with `memory_zdr` true against a deployment that does NOT attest, a recall is `unavailable retention` and a retain is `memory.unretained` with reason `retention`, the run goes on with today's report and exit code, and nothing was stored (read back from the scratch bank); then the attested path (`retention: attested`) against a deployment that does. Both are written to the phase's record as observed; until the refusal has run once the deployment is not eligible for any project that needs ZDR.
4. **A purge has been rehearsed**: a scratch bank deleted through the wire, and a bank purge by the operator rehearsed on a restored scratch database (section 7), and the nightly dump verified as `docs/memory-operations.md` section 5 item 6 asks.
5. **Telemetry is on** for the P1 host and for the control hosts (a memory run on a host that ships nothing is unobserved), and the operations checks pass from each.
6. **The baseline is taken** on the stream that will be the control: the health report (section 3.1 table) per project and per host over a window of the lung project's items, with each measure's spread between comparable windows (that spread is the yardstick of section 3.4). Also recorded: the typed profile of each host (section 3.3 layer 1), and the check that no label or route sends different kinds of item to different hosts.
7. **Eligibility of the P1 host**: it runs the same model provider and route as the control hosts. If no host qualifies, P1 does not start; the owner decides whether to change a host's provider first (a separate change, with its own comparison).
8. **What the banks already hold is known**: the inventory of banks and their document counts; whether the first live runs of 0073 left notes in a real bank (redesign doubt 7). Those notes, if any, are purged or confirmed empty so the lung-first rollout starts with clean, empty banks (no seeds are ingested).
9. **The tool list and the write bank are closable**: with S10 the P1 profile can say recall only, no write bank, no tools. Checked by reading the plan the pool produces for a lung item on the P1 host (`plan_env_off`-style: the environment of the agent holds the profile with no `memory_write_bank` and no tools).

**Measured**: nothing about effect; the baseline and the exercise.

**Control**: not applicable (baseline).

**Exit criterion**: every item above is a recorded fact, and the owner has accepted 0076.

**Rollback**: nothing was enabled; scratch banks were deleted by the wire.

**The owner decides**: accept 0076; the P1 host; what to do with any notes already in a real bank; when the exercise's record is enough.

### P1. Recall only (path & plumbing verification; empty lesson banks), for the lung project's workers

The owner's choice of first project (2026-11-22): the lung project: the most items, the heaviest, and the place to prove the recall path before retain fills it.

**Enabled**: judged recall, nothing else. The host profile's `memory` object on ONE host, restricted by the `projects` allow list to the lung project, with `recall` true, `retain` off (no write bank), tools off, no identity bank. Banks attached: `lung-domain-lung` (the lung project's domain bank) and `lung-class-engineer` (the engineer profile's class bank), both **empty** at the start of the lung-first rollout (no seeds; design documents and decisions are recalled via `design-docs-index.md` when enabled). Two steps: **P1a shadow** (`memory.judge.mode = shadow`: recall and judge are performed and recorded, nothing is injected), then **P1b live** (`live`: exercises empty-bank / non-injection invariants until P2 promotes the first notes).

**Where**: one host that is NOT also running a different model provider (section 3.3), and only for the lung project's items on it. The same host's items of any other project run with no memory.

**Measured**: all of section 3.1. In P1a especially: recall latency and the judge's, hit and miss by bank, the candidates, what the judge would have injected, and `memory.helped` for candidates both injected-in-hindsight and skipped (it measures missed help only in shadow). In P1b: precision of what was injected, the extra prompt tokens and cache share, wall time before the first call, and the primary comparison.

**Control**: lung items on the other hosts (concurrent), and this host's own baseline from P0 (section 3.3). P1a's shadow is itself a control for cost and latency: the host pays the calls and the outcome measures should not move.

**Exit criterion**: P1a: the shadow records (`memory.call`, `memory.recall_judged`) show recall is available (zero unexplained failures, `scope`/`retention` clean) and no harm event. P1b (with empty lesson banks): confirms zero-injection overhead (`ctx_unchanged_when_empty`: no block, no noise) and no harm to primary measures, clearing the path for P2 to populate the banks; precision and outcome-help comparisons over lesson notes begin in P2 once the first promoted notes land.

**Rollback**: remove the `memory` object (or set `recall` to false) from the host's profile; the next claimed item has no memory (the pool's agent environment has neither variable); in-flight runs finish with memory.

**What it implies that lung is the first project** (owner's choice; the points are the plan's, each with its control):

- **Lung is a private project.** Its domain bank may hold private operational facts (how the pool is run, what a host needs, what failed and why) and must NEVER be attached to a public project's workers. The control is typed: the project's `visibility` (S11) is `private`; the bank rule proves a project attaches only its own domain bank (`domainBank_inj`); the host's `projects` allow list names the lung project only; and the `scope` reason counter in the memory health report is an alarm (a nonzero count means a record came back labelled with a bank that was not attached). The class bank `lung-class-engineer` is attached by design to every project of that class, so it can reach other projects later (P4); **it holds nothing private from the start**, and the review asks the `private` question of every seed and every candidate for it.
- **The project is built partly by the workers that would recall (a feedback loop).** A wrong note about lung steers the next change to lung, and that change lands and is the next evidence, and may itself produce a note. The bounds, from the two things that stay: (1) a note enters a bank only through staging, review, the admission test, and owner promotion (P2 on; or owner-reviewed seeds if a future project uses them), so no worker's unreviewed output reaches a bank that workers recall from; (2) every injected note shows its provenance to the model (the bank, the source key, the date and, for notes written by the reflective retain, the first line of the text naming the run and its evidence), so the model weighs a quoted note as a quoted note, and the owner reading a run can see which note shaped it; (3) the judge asks `misleads` of every candidate for THIS task before it is injected; (4) a recalled note cannot start, steer or stop work (`memory_cannot_prompt`) and every change still has to pass the gates and the lander, which no note can switch off; protected paths stay the owner's. The feedback is still real: it is why P1 has no write bank (no loop through retain at all) and why the control is on other hosts. One contamination to name: lessons that land as changes to the repository reach the control hosts too; a note's influence through a landed change is not isolated by the control.
- **The metrics are the health report's, per project and per host**: here the project is the lung project and the host is the P1 host, against the other hosts' lung rows.

**The owner decides**: shadow to live (after reading the shadow records); the end of P1 (recall path clean, zero-injection overhead verified, ready for P2).

### P2. Retain into a staging bank, with a review before promotion

**Enabled**: the reflective retain, into STAGING banks only, in addition to P1's recall (still as it was left). `memory.reflect.mode = shadow`, then `stage`, on the same host and project. The verbatim retain is not reachable. Staging banks (`<stage_prefix><target bank>`, a profile prefix unrelated to the class, domain and identity prefixes) are never attached to a run and never recalled (`staged_never_recalled`). The reviewer runs as an ordinary pool item under a reviewer profile (a role is a profile), on a judge route different from the writer's, with `promote = owner`: the reviewer only recommends; the owner marks promote or reject. Automatic promotion is NOT part of P2.

**Where**: the same host and project as P1. The control hosts keep no retain at all (otherwise their staged notes would be a second source of lessons with no arm).

**What the reflective-retain judge and the reviewer check before a note is promoted** (code first, then the judge on another route; redesign 3.6): every candidate must pass the **admission test** (section 5.1)—it states `applies when`, the target `role`/class, and what that agent would do differently; it is **not already in an indexed document** (`design-docs-index.md`); and it is the right **kind** (`fact`, `observation`, or `preference`, never a procedure/skill or a rule). In addition: the note decodes and has evidence naming a run of this pool whose recorded outcome agrees; it is **durable** (not state: a branch, a count, today's red test; a note about a fact that decays carries an expiry set by its author or is not stored); **correct** (supported by the cited facts, not claiming more); **new** against what the target bank already holds, and **not contradicting** it (a contradiction is never settled by the machine: it is HELD for the owner); **no secret** (a judgment, never a pattern: the existing redaction of known values is only the first layer); **scope**: general (class bank) or specific to this project (domain bank), with the `private` question for the class bank; provenance present (the note shows its run, kind, evidence, decay). The reviewer's verdicts during calibration are recommendations; the owner reads the staged notes and the would-be verdicts.

**Measured**: all of 3.1 plus the notes row of the memory table: reflected, judged, dropped by reason (a drop is cheap, a wrong note is not: a high drop share is the design working), staged, reviewed, promoted, held, rejected, deferred; owner reversals (a note the reviewer recommended and the owner rejected, and the reverse); the extra wall time at a run's end and the reflection and judge cost against the run's spend. The outcome measures of the arm: the reflection runs after the typed outcome and changes no report, outcome or exit code, so the primary comparison is expected NOT to move because of the retain (it is a check that nothing moved).

**Control**: for the outcome measures, the P1 stream of the same host before P2 started (the retain's only claim is "no effect on the run") and the control hosts concurrently. For the notes' quality, no control arm exists: the control is the owner's reading and the reviewer's agreement with it, and a rate of reversals that falls.

**Exit criterion**: staging first: the owner has read the staged notes and the reviewer's would-be verdicts (including admission-test drops) and finds them right (the comparison here is reviewer against owner, with the typed reversals as the figure, until it is clear that the reviewer's recommendation can be followed), and no secret or private fact was staged unflagged. Then the first PROMOTIONS into the previously empty banks: the owner promotes in batches the owner chooses, each batch dated by its `memory.promoted` records, so that the first live recall injections, recall precision (`memory.helped`), per-note recall accounting (section 5.5), and any change in the primary comparison after a batch can be attributed to it (one change at a time again). P2 ends when promoted notes are shown, in the live recall comparison now populated, to be clear helps or no effect, and no harm event.

**Rollback**: set `memory.reflect.mode = off` (or remove the retain capability key); nothing more is written. Staged notes stay in staging banks, which are never read; they can be left or purged (section 7). **Promoted notes are in a bank workers recall from**: rolling back the retain does not remove them. Undo them by revoking them (the typed revoked list, a later slice) or by purging that bank back to the verified dump taken before the first promotion (section 7); the plan's rule is therefore that **a verified dump with per-bank counts is taken before every phase and before the first promotion** (section 3.5).

**The owner decides**: shadow to stage; each promotion batch (while `promote = owner`); the end of P2; whether `promote = auto` is ever switched (the owner's word only, after the staged notes and the would-be verdicts were read and found right; it is a separate decision after P2, not part of it, and it has its own exit: if it is switched it is compared against the owner-marked promotions as the control).

### P3. The two tools

**Enabled**, one at a time, on the same host and project, with P1 and P2 as they were left:

1. **`memory_search`**: the agent's own deliberate read of the attached banks, through the same scope check, ZDR rule and quote fence as the recall (ordinary tool output; not judged by us: the agent asked).
2. **`memory_retain`**, only as the redesign gives it (a proposal the reflection reads as one more typed input, never a direct write to a bank a worker reads). The tool as built writes directly to the domain bank: it is NOT enabled as built. If the redesigned proposal tool did not land, this step is not taken and the owner decides at this boundary whether to land it or to leave the retain to the reflection alone.

**Measured**: the tool-use row of the memory table (calls per run, hit and miss, bank, `ms`), the extra calls and prompt tokens the results add (they enter as ordinary tool output through the admission door; a long result becomes a pointer, never a cut), whether the model used what it found (the hindsight `memory.helped` judgment), the primary comparison; for the proposal tool: proposals per run as a DISTRIBUTION (a run with many is the signal of pollution; no cap is added: the control is that a proposal reaches a bank only through the reflection's judges, staging, review and promotion), how many proposals the judge drops by reason, and whether any proposal reads as a directive to later workers (the persistent-injection risk: a worker that read a hostile page proposes a directive; the `secret`, `supported` and `durable` judgments and the review are the defence, and a directive in staging is a harm event).

**Control**: the stream with tools off (the host's own P2 stream) and the control hosts.

**Exit criterion**: the comparison of 3.4 for each tool separately: the tool is used, what it returns is judged to have helped more than its calls and tokens cost, and nothing is harmed. A tool nobody calls or that does not help is deleted (its flag and its code; the study's rule: nothing added without deleting something).

**Rollback**: remove the tool from the profile's tool list (S10 key); the next item has no tool. Notes that came by a proposal live in staging or, if promoted, in the bank: section 7.

**The owner decides**: each tool separately; whether `memory_propose` exists at all; the end of P3.

### P4. Widen

In this order, each step its own comparison with its own control, one step at a time:

1. **More hosts for the lung project.** The control shrinks as hosts are added. Keep at least one concurrent control host for as long as comparison is wanted; when no host can stay out, the owner may set a `holdout` (an optional arm that withholds a judged injection for a share of items, to measure causal help) or decide the question is settled.
2. **More projects**, one project at a time. Each project gets its OWN domain bank (never another project's), seeded and reviewed as in section 5, and its project allow-list entry. A PUBLIC project's bank contains nothing private, and its workers are never attached to the lung project's domain bank or to any bank holding private facts; whether the class bank is attached to a public project is the next step, not this one. A confidential project (work for an employer or an organisation) runs memory only under `zdr = true` per project, only with the egress statement approved by its owner (what leaves the host: the task for the recall and the judge, the facts of the session for the reflection and the notes, all of it onward to the service's model providers), and only after P0's refusal exercise has passed against the deployment that serves it.
3. **Class banks**, one at a time (each class, with an owner and a rule: nothing private goes in; nothing in lung writes to a class bank except the promotion of a reviewed note routed there by the judge). A class bank crosses projects by design; its first attachment to a second project is a measured step with its own control (the second project's items without it).
4. **A project steward's own memory.** A steward is a profile (a role is a profile, never a code path). First READ: the steward profile recalls the project's domain bank, which is the accumulated lessons of the engineers who worked the project (the owner's example). Only afterwards its own reflective retain, into its own staged bank, reviewed as the others. Nothing here gives the steward a bank to write that workers read without the review.

**Measured / control / exit / rollback**: those of the step's own phase (3.1 to 3.4); for a new project, that project's own baseline and control hosts (the same comparison, repeated: memory working for lung is not evidence it works for another project).

**The owner decides**: each next host, project, class bank and steward; which projects are public, private or confidential; where a stream is judged comparable.

### P5. Identities (the owner's call, last)

An identity is a name for a memory (decision 0028): many instances of one identity may run at once. The identity banks that exist today are untouched until this phase. It is the owner's decision alone whether, which and when: nothing here schedules it. If taken: recall only from the identity's bank first, in shadow, then live; automatic writes to an identity bank are OFF by default and are enabled only by a profile that says so (the redesign: preference notes can go only to an identity bank, and are dropped when the profile does not allow it); the staging and review apply as to any bank, with the owner as the reviewer; the control is the identity's own past. The harm to name: an identity's memory is the most personal and the most reused; a wrong note there steers every instance.

## 5. Admission test, per-note recall accounting, and why lung starts with no seeds

### 5.1 The admission test (applied at RETAIN time and to any seed)

A memory nothing would ever search for is useless (owner, 2026-11-23). Applied at RETAIN time by the reflective-retain judge (`MemoryRoute`) and by hand to every candidate seed, a note is admitted **only if ALL hold**:

1. **Situation, role, and behavioural difference**: it states the non-empty **situation** in which a future agent would need it (`applies when`, a cue a recall can be judged against), the **role** or class that will be in that situation, and what that agent would **do differently** because of it.
2. **Not already indexed**: it is **not already in a document** that the design-documents index (`docs/studies/memory-integration/design-docs-index.md`) makes recallable (a charter rule in `AGENTS.md`, a decision record, a `spec/` module, or a skill). If it is, say so and refuse: the note is a pointer's worth at most.
3. **Right kind**: a **procedure** is a skill (an authored file in `.agents/skills/`), a **rule** is `AGENTS.md` or a decision record, and a **fact**, an **observation**, or a **preference** (identity banks only) is memory.

The three kinds side by side (one generic fleet example each):

| Kind | Where it lives | What it is | Fleet example |
|---|---|---|---|
| **Procedure** | Skill (`.agents/skills/`) | Ordered steps to execute a recurring task or recovery | *How to roll a worker host*: drain the pool, build `origin/main` in a throwaway worktree, install binaries with `.prev`, restart the loop unit, lift the drain |
| **Rule** | `AGENTS.md` or decision record | Binding constraint or policy governing every run | *No feature flags and no caps of our own*: never add a boolean implementation switch or a numeric limit on what a model reads or produces |
| **Fact / Observation / Preference** | Memory bank (`domain`, `class`, or `identity`) | Situated empirical finding, non-obvious hazard, or operator preference | *Fact*: a specific toolchain keyword (`given`) is reserved in Lean 4.35.0 and fails with a misleading parse error (`applies when`: writing a Lean spec parameter; `role`: `engineer`; `do differently`: name the parameter `supplied` instead) |

### 5.2 Why the lung-first rollout starts with NO seeds

The owner reviewed the oversight agent's 29 draft notes under this admission test (2026-11-23):

- the **procedures** become skills in `.agents/skills/` (a separate queued item);
- the **rules** are already written in `AGENTS.md` or decision records;
- **four candidate facts** failed the test because they are already in an indexed document (`design-docs-index.md`) or are procedures.

Accordingly, the lung-first rollout (`lung-domain-lung` and `lung-class-engineer`) **starts with NO seeds** and fills only through the staged reflective retain, owner-reviewed (P2). If a future project seeds a bank after passing the admission test, it uses the note format (`statement`, `applies when`, `role`/`class`, `do differently`, `verified where`, `date`, `confidence`, `kind`: `fact` | `observation` | `preference`, `belief` marking, `decays`: `durable` | expiry date | `state`, `target bank`, `scope`), owner review before ingestion, and an ordinary run (`LUNG_RUN_ID = seed-<bank>-<batch>`) verified against `memory.retained` and `memory.call`.

### 5.3 Per-note recall accounting (evidence-gated review, never a calendar)

From `memory.call` (which records `{op, bank, outcome, reason, retention, records, bytes, ms, cost_pico}` per provider call) joined with `memory.recall_judged` (candidates and injected indices), `memory.helped` (hindsight judgment), and `lung.outcome` (run fate), two pure functions in `spec/LungSpec/MemoryMeasure.lean` account for **every active note**, grouped by `(project, class)`:

- **`MemoryMeasure.noteAccounting`**: counts per note:
  - **considered**: judged recalls where the note appeared in `candidates` (rated for a situation);
  - **recalled**: judged recalls where the note appeared in `injected`;
  - **used**: injected recalls where typed data shows the note bore on the run—`memory.helped` is confidently `yes` (a hindsight judgment over `{task, outcome, report, note}`) OR the run's typed `lung.outcome` succeeded (`landed`), never read from prose;
  - **failedAfterInject**: injected recalls followed by a `blocked` or `harmful` typed outcome.
- **`MemoryMeasure.reviewTrigger`**: a pure function over `(considered, recalled, used, failedAfterInject)` against owner-configured evidence floors (profile data, never hardcoded, never a calendar day count or wall-clock age) that raises a note to the owner as a 7-part `DecisionCard` (**"rewrite its cue, merge, or delete"**) when:
  1. it has had enough `considered` opportunities and `recalled = 0` (never recalled);
  2. it is `recalled` repeatedly with `used = 0` (recalled and ignored); or
  3. it is `recalled` and followed by failure (`failedAfterInject`).
- **What any future seed run must write**: to make accounting work from the very first recall, a seed run must emit `memory.retained` (and `memory.call` on write) with `LUNG_RUN_ID = seed-<bank>-<batch>` and seed an initial zeroed accounting row in `MemoryMeasure` (`considered = 0, recalled = 0, used = 0, failedAfterInject = 0`) for each ingested note.

## 6. Rules, and what could make memory harmful

**Rules** (each is already proved or tested where noted; the plan states them so a phase boundary can check them):

1. **A bank is scoped to a project.** A project's domain bank is its own (`domainBank_inj`); class and domain banks are disjoint; a record from a bank that is not attached makes the whole call `unavailable scope` (proved); a staging bank is never attached.
2. **A public project's bank contains nothing private**, and its workers never attach a private project's bank. The class bank holds nothing private, ever.
3. **A note about a fact that decays carries an expiry set by its author, or is not stored.** Whether a note is still true is a judge's typed answer, not an age cut-off (no number of days, no count of runs).
4. **A recalled note can be wrong, so provenance is always shown to the model**: every injected record shows `id`, `bank`, `source` (the key naming the run, or the seed run) and `date`, inside the fence; notes written by the reflection also begin with their own provenance line; a seed is recognisable as a seed; a `belief` is marked.
5. **Memory failure never stops a run** (a failed lookup is one fixed line, a failed retain is a typed `unretained`): an unavailable service means a run with no memory, not a failed run.
6. **A recalled text cannot prompt**: it is quoted data in a fence that cannot be forged; it cannot start, steer or stop work (`memory_cannot_prompt`); the gates and the lander judge every change regardless.
7. **No cap of our own.** A note, a recall, a tool result are never cut by a number; a long result is a pointer. The controls below are measurement and review, not limits.

**What could make memory HARMFUL, and the control for each:**

| Harm | Control |
|---|---|
| **A stale or wrong note steering many workers** (one note, read by every run of a project; a seed that was wrong when written, or true then and false now) | the judge asks `misleads` before injection; a note enters a bank only through the owner's review (seeds) or staging, review and owner promotion; provenance and date shown; expiry on decaying facts; `memory.helped` in hindsight identifies a note that did not help or misled, and a note that does so repeatedly is HELD for the owner (a typed record, not a threshold); a note can be revoked (a typed list applied at recall) or purged (section 7); a verified dump is taken before each phase |
| **One project's memory in another's context** | banks per project (proved), the `projects` allow list, project `visibility` and the ZDR rule per project (S11), no identity bank on a host rule for every project (S10), the `scope` reason counter (a nonzero count is a harm event: the provider mislabelled a bank, trust-ledger T51), class banks nothing private and attached one project at a time |
| **A secret or a private fact in a note** | redaction of known values at every door (first, deterministic, best effort: it is a word filter and is not a proof); the judge's `secret` and `private` questions (judgments, never patterns); staging and review; a staged note judged to hold either is a harm event; the owner's review of seeds |
| **Persistent injection** (a worker that read a hostile page proposes a directive, which is then quoted to every later run) | no direct write to a bank workers read; proposals pass the reflection's judges, staging, review and promotion; the quote fence and `memory_cannot_prompt`; the per-run distribution of proposals; a directive in staging is a harm event |
| **The feedback loop on a project built by its own workers** | section 4 P1 (no retain in P1; review before every note; provenance; the control on other hosts); the gates still judge every change |
| **The cost of tokens recalled on every run** | MEASURE the extra prompt tokens (section 3.1: the injected block's size and the prompt-token difference against the control, and the change in cache share), the judge's and the reflection's cost against the run's spend (`memory.cost`), and the wall time before the first call and at a run's end; an empty injected set adds nothing to the context; memory with no effect is deleted, not widened |
| **Latency before the first call** (the provider's lookup, then the judge; both on the critical path) | measured per bank and overall from `memory.call.ms` and the judge's `ms`; the memory deadline (`memory_timeout_ms`, 30000 ms when absent) is reviewed against the recorded distribution after P1a, not against one observation |
| **The ZDR claim is the provider's word** (lung cannot check it) | P0's refusal exercise; the share of `unattested` replies per host, recorded even where ZDR is not required; a confidential project only with its owner's approval of the egress statement |
| **Provider and memory confounded in a comparison** | the P1 host runs the same provider and route as the control hosts (3.3) |
| **Memory and telemetry out of step** | memory requires telemetry (S11); the phase does not start on a host that ships nothing |

A **harm event** (a typed record, not a threshold) stops the phase for the owner to read: a `scope` refusal; a secret or private fact staged unflagged; a note judged misleading in hindsight that was promoted; a directive in staging; a kind of blocked outcome that appears only in the treated arm; a failure of the retention rule (an unattested reply accepted where ZDR is required, which the spec forbids: it would mean a bug).

## 7. Rollback, and the banks already written

**Turning a capability off** (the first rollback, always available, and it takes effect on the next claimed item): remove the capability's key (or the `memory` object) from the host's profile; the pool's agent environment then has neither `LUNG_MEMORY` nor `LUNG_MEMORY_PROFILE` (`plan_env_off`, proved); a direct run takes `LUNG_MEMORY=0`. Runs already started finish with memory. Nothing else needs undoing. **What was written stays.**

**What happens to banks already written:**

- A bank that is no longer attached is not read: turning a phase off ends its effect on runs at once. Staging banks are never read.
- Notes that reached a bank workers read (seeds, promoted notes) remain recalled while the bank is attached. To stop reading a bank: stop attaching it (a profile change). To remove one note: the typed revoked list (applied at recall by lung, a later slice; the service has no delete outside scratch banks) or, until it exists, the operator's removal.
- **How a bank is purged.** A scratch bank (`lung-scratch-*`) is deleted through the wire (`delete_bank`: the service refuses any other name). A real bank is purged by the operator, in the service's database, by the bank's name, after a verified dump has been taken and its checksum recorded; afterwards the bank is `unknown bank` until a retain creates it again, its indexes are gone, and the checks of `docs/memory-operations.md` section 5 (no invalid index; the per-bank counts, where the "only grow" rule is suspended for a purge the owner ordered and recorded) are run. The way back is a restore from the dump into the bank's rows (`docs/memory-operations.md` section 6); the off-box copy keeps the purged notes until its nightly overwrite, which is a property to state to anyone who asked for a note to be forgotten. The procedure is written into `docs/memory-operations.md` in P0 (study gap G13) and rehearsed on a restored scratch database.
- After a purge, the run keys of re-ingested seeds are idempotent: the same seed run writes once again, the same text.

**Each phase's own rollback** is in its section above; the general order is the reverse of the phases: tools, then the retain (and the promotions made so far, by revocation or by restoring the dump taken before the first promotion), then the recall, then the host's whole `memory` object.

## 8. What the owner decides, at each boundary (summary)

| Boundary | The owner decides |
|---|---|
| P0 to P1 | accepts 0076; accepts the exercise's record (the scratch end to end, and the zero-retention refusal observed); the P1 host; what to do with any notes already in a real bank (start empty) |
| P1a to P1b | reads the shadow records (what would have been injected, the judge's thresholds probed on real recalls, the recall's availability); switches shadow to live |
| P1 to P2 | confirms recall path clean and zero-injection overhead with empty lesson banks; whether to go on to P2 |
| P2 shadow to stage; each promotion batch; P2 to P3 | reads the shadow reflections, then the staged notes and the reviewer's recommendations; marks every promotion; whether `promote = auto` is ever allowed (separately, later) |
| P3, each tool | whether the tool exists; whether it paid |
| P4, each step | the next host, project, class bank, steward; each project's visibility and ZDR setting; whether a holdout arm is used |
| P5 | whether, which identity and when; whether any automatic write to an identity bank is ever allowed |
| Any time | calls the comparison; rolls back; orders a purge |

## 9. What I doubt, did not check, or leave to the owner

Not checked (documents only; no code was read for this page beyond what the named pages state, no build, no live call):

1. **That the study's slices and the redesign's slices will have landed in the order this page assumes.** The pages describe them as unbuilt at the time of writing (decision 0076 is `proposed`); I did not check the tree for which have landed. Each P0 item must be re-read against the landed code.
2. **Whether `lung-queue health` can report one host's rows for one project** (a stream), as the comparison needs; the report is a pure function over rows with groups by host and by project that carry counts, spend and calls, but the first-try share, wall quantiles and cache share are over all the rows given. If it cannot select a stream, that is a P0 readiness item (a typed filter in the program), not a script.
3. **That the pool assigns an item to a host independently of its content** (the claim): from `docs/fleet-operations.md` and `docs/pool-hosts.md` only; labels are a way to route and could break comparability.
4. **That the host profile can say "recall only, no write bank, no tools" and "this project only"**: that is slice S10, not landed per the study.
5. **That the provider's duplicate-text refusal and its creation of banks and staging banks behave as the redesign says** (redesign doubts 5 and 6).
6. **That the zero-retention refusal works against a real deployment**: it is tested against the stand-in only; P0 item 3 is to find out.
7. **The measures' yardstick** (the control's spread between comparable windows) assumes enough history in the control stream to see a spread; if the lung project's stream is too sparse in a window to show one, the owner calls it, as the plan allows.
8. **What the first live runs of 0073 left in a real bank**: not looked at; P0 item 8 checks and purges if needed so the rollout starts empty.
9. The thresholds of the judge (probed on real recalls and notes), the allowances of the new lines (`memory_judge`, `memory_reflect`, `memory_review`), the reviewer's route, the holdout, `promote = auto` and the identity phase are the owner's, left open here.
