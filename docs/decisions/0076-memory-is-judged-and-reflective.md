# 0076: Memory is judged and reflective

Status: **proposed** (2026-11-22; for the owner). Documents only: no spec, no code and no profile changes with this decision. It supersedes, in part, 0073 items 2 and 3 (recall "merged by the provider's score, no judgement of ours" and "what is retained: the brief, the outcome and the report") and 0073's slices 8 and 9 as far as they write to a bank. The rest of 0073 stands (the provider, the banks as scopes, ZDR, the switch, the money recorded apart). The design, precise enough to write specs from: `docs/studies/memory-integration/redesign.md`.

> **Rollout correction:** The [operating mandate](../../MISSION.md#operating-mandate-learn-from-real-work) supersedes the shadow-first instruction in item 10. Stage real lessons for independent review. This does not authorize automatic promotion or change access to any bank.

## Reflection and publication

**Accepted clarification.** [Reflection is common; judgment follows intended use](../../MISSION.md#reflection-judge-the-proposed-use). This supersedes any reading of the proposal below that makes independent approval a condition of remembering, reflecting, or revising one's private understanding. The proposed admission and promotion rules concern what others may be asked to rely on.

A story is more than a set of true statements. Before a journey ends, a return is anticipated. On arrival, it may deserve a welcome. Several days later the return is still true, but the people involved may already be making plans together. Remembering the date and knowing where we are in the story are different accomplishments. An expectation gives new evidence something to confirm or overturn. It can also tell us when a once-appropriate action no longer fits.

An engineering effort has a plot too. A change may settle one failure, expose a related one and leave its cause uncertain. A maintainer needs to know what remains broken. A steward may need to revise a delivery expectation. A future worker needs a reliable way to recognize a similar situation and act differently. The same experience can support the first two without supporting the third. Conversely, a Being offering technical guidance owes its readers the same care as any other author. Choose criteria by purpose and audience, not by a fixed list of agent kinds.

For judged work, put the criteria in the commission. Use one definition for production and evaluation. A reviewer receives the result, evidence and standard, not the producer's authority to declare success. A failed review limits the proposed use. It does not erase the source or grant permission to distribute it elsewhere. The [supervised engineering case](../memory-operations.md#engineering-lesson-criteria) is one application, not a universal rubric for a life.

The [memory theory](../theory/memory.md) separates reflection, radiation and integration. An insight can remain worth having even if every relevant destination already incorporates it. The decision at one destination does not settle any other.

### Begin with the occasion of use

**Accepted clarification.** Choose where learning belongs before judging a candidate for retention. The admission test below concerns proposed notes, not every useful result of reflection.

Suppose a release was published but the acknowledgement never arrived. The next publisher may ask “Did it go through?” rather than search for “uncertain external effects.” Keep the incident as evidence. If the publisher needs to check the recipient before retrying, put that instruction in the release skill they load. If the operation itself can always reconcile first, implement and prove it there. Do not also save a maxim just because it sounds broadly applicable.

A fact may be found by its subject. An open question may belong in the account of a project that a steward resumes. A friend's preference may come to mind through the relationship. A skill helps only if the agent actually loads it in time. Follow the chosen path to the next decision: what brought the insight to bear, and what changed? If nothing did, distinguish a failure to reach the agent from a failure of the advice itself.

### One worker, many contexts

**Experience is what happened. Reflection is what we make of it. Learning is what changes because of it.** Reflection starts with what, if anything, should change. It does not start with a commission to manufacture a note or edit a skill.

Keep four questions distinct: what was learned, who owns it, where it applies, and how it will reach the next decision. A worker moving between projects can use a shared release skill, a local exception to it, a person's preference about announcements and the current state of a particular release. Those four things do not travel together. Scope follows the knowledge, not the worker. A lesson can apply widely without its author having permission to share it widely.

Use the existing source of truth. A live fact may need a lookup rather than a copy. A relationship may call for an attributed, revisable preference. A story can carry an expectation; a commitment that must fire needs the actual work or scheduling system. When the question is who made the commitment, under which decision and on what evidence, preserve the links to those records. A graph can expose recorded relationships; similarity alone cannot establish them. Change a skill for recurring practice, and the implementation for behavior that should not depend on remembering. One experience may justify several consequences or none.

These are choices, not a taxonomy of agents or a bank per category. Preserve a Being's experience even when its future significance is unknowable. See the [current integration assessment](../mission-reconciliation.md#where-learning-reaches-a-decision).

## The owner's requirement (2026-11-22) and the finding

1. **Auto-recall**: given the TASK the agent is about to do, recall whatever from memory might be useful; if something is found AND THE JUDGE AGREES it is useful, it is injected.
2. **Auto-retain**: REFLECT on the agent's session and FORMULATE any useful memories for the various banks (general engineering knowledge, project-specific knowledge, ...).

Neither is what is built (read from the code, 2026-11-22):

- **Recall** (`MemoryPlan.combine`, `ranked`): one lookup per attached bank, the hits merged by the provider's score, "nothing added, dropped or re-judged", ALL injected through `inject`. "Is this useful for this task?" is a judgment, and nothing judges it. A weak hit enters the context of every run.
- **Retain** (`MemoryRetain.briefText`, `outcomeText`, `reportText`): three notes per run, `brief of run X: <brief>`, `outcome <word> of run X: <first line of the brief>`, `report of run X (<word>): <report>`, written to ONE configured write bank. They are the run's artifacts, verbatim: a log, not a lesson. Nothing reflects, distils, checks for a secret or routes to the right bank.

Enabled as built, this fills the banks with task logs and injects unjudged hits into every run. **No memory phase is enabled until the two changes below have landed.**

## Decisions

1. **Recall is judged.** The task is formed by a typed spec function from typed fields (the brief as given, the project, the class), never by a model of ours. The provider's ranked hits are only CANDIDATES. ONE decision-model request per recall asks, per candidate, two yes/no (`noul`) questions: is it USEFUL for this task, and could it MISLEAD for this task. A truth table in `spec/` injects a candidate only on a confident yes to the first AND a confident no to the second; an unsettled answer, a failed call, an undecodable reply, a candidate with no answer: not injected. Thresholds are profile data read by the table; there is no default of ours. An empty injected set injects NOTHING (no block, not even the "holds nothing relevant" line). Every injected note shows its provenance and bank (the fenced block does). Every judged recall writes ONE typed record: the candidates, the answers, the injected set.
2. **Retain reflects.** At the run's end, a REFLECTION step (a model of the writer class, its own route, its own accounting) reads typed facts of the session only (brief, typed outcome, report, typed highlights of the journal: gate results, rounds, failures by kind; never raw tool output or reasoning) and formulates CANDIDATE notes as a typed value (`Note`: statement, appliesWhen, targetRole/class, doDifferently, evidence, kind, bank, confidence, decays). A note without evidence, or with evidence that names no run, cannot be built.
3. **The judge decides each note against the admission test** (one request per note, independent yes/no questions plus `kind` and `bank` `choice`s; applied at RETAIN time and to any seed): a candidate is admitted **only if all hold**:
   - **Situation, role, and behavioural difference**: it states the non-empty SITUATION in which a future agent would need it (`appliesWhen`, a cue a recall can be judged against), the ROLE or class that will be in that situation, and what that agent would DO DIFFERENTLY because of it.
   - **Not already indexed**: it is NOT already in a document that the design-documents index (`docs/studies/memory-integration/design-docs-index.md`) makes recallable (a charter rule, a decision record, a spec, a skill); if it is, the judge refuses it (the note is a pointer's worth at most).
   - **Right kind**: a PROCEDURE is a skill (an authored file in `.agents/skills/`), a RULE is charter/decision prose, and a FACT, an OBSERVATION, or a PREFERENCE (identity banks only) is memory.
   - **Existing truth-table gates**: DURABLE, SUPPORTED by its evidence, NEW against what recall returned for the same task, no SECRET, no fact PRIVATE to this project when routed to a class bank, and `bank` (`domain`, `class`, or `identity`) is the judge's typed choice, not the reflector's proposal. A truth table writes or drops and fails closed toward DROPPING. Secrets and private facts are judgments, never a pattern match.

   The three kinds side by side (one fleet example each, generic):

   | Kind | Where it lives | What it is | Fleet example |
   |---|---|---|---|
   | **Procedure** | Skill (`.agents/skills/`) | Ordered steps to execute a recurring task or recovery | *How to roll a worker host*: drain the pool, build `origin/main` in a throwaway worktree, swap binaries with `.prev`, restart the loop unit, lift the drain |
   | **Rule** | Charter (`AGENTS.md`) or decision record | Binding constraint or policy that governs every run | *No feature flags and no caps of our own*: never add a boolean implementation switch or a numeric limit on what a model reads or produces |
   | **Fact / Observation / Preference** | Memory bank (`domain`, `class`, or `identity`) | Situated empirical finding, non-obvious hazard, or operator preference | *Fact*: a specific toolchain keyword (`given`) is reserved in Lean 4.35.0 and fails with a misleading parse error (`appliesWhen`: writing a Lean spec parameter; `class`: `engineer`; `doDifferently`: name the parameter `supplied` instead) |
4. **Accepted notes go to a STAGING bank**, never to a bank workers recall from. A staging bank can never be an attached bank (proved by its name rule). A note is PROMOTED to the bank it was routed to only after a REVIEW: an independent pass of code and judge (the evidence exists in the pool's own rows, the target bank holds no duplicate and no contradiction, the support and the secret check repeated on another judge route), run as an ordinary pool item under a reviewer profile (a role is a profile, 0006). A contradiction is never settled by the machine: it is HELD for the owner. During calibration the owner reads the staged notes and the review's would-be verdicts; automatic promotion is the owner's switch.
5. **What stays**: the wire and its fail-closed decoder, the scope check, the quote fence, `memory_cannot_prompt`, replay never calls the provider, the idempotent key, the zero-retention rule, the switch and its off-is-today law, the memory deadline, the bank rule. Judged recall and reflective retain only add steps between those parts.
6. **What is deleted** (nothing is added without deleting something; each deletion at zero references, after its replacement is wired): the verbatim `briefText`, `outcomeText`, `reportText` and `notesOf`'s three notes, the keys `lung:<run>:<brief|outcome|report>`; the unjudged `inject` of a whole recall and the "holds nothing relevant" line on the judged path; the single `memory_write_bank` that the run writes to directly (the writes go to staging banks); the direct bank write of the `memory_retain` tool (it becomes a PROPOSAL the reflection reads); `MemoryPlan`'s unused one-note `Run.note`/`retainActs` statement. The full list is in the redesign, section 4.
7. **New modules, each small, spec-first and UNWIRED until the owner enables a phase**: `MemoryNote`, `MemoryRecallJudge`, `MemoryReflect`, `MemoryRoute`, `MemoryStage`, `MemoryPromote`, `MemoryMeasure`. Their theorems and non-vacuity witnesses are in the redesign, section 5. Each lands as a proved, unwired module (branch by abstraction, AGENTS.md); a wiring change then switches `impl/` to it behind a flag defaulting OFF.
8. **Cost and latency**: one judge call per recall (before the first model call, on the critical path), one reflection call and one judge call per note at the run's end. Each is recorded as typed numbers (`memory.cost`: calls, picodollars, tokens, milliseconds), apart from the run's fuse, as 0073 item 6 already says for the provider; each draws on its own allowance line (`memory_judge`, `memory_reflect`: data per route). The ratio to the run's own spend is reported from typed records, so the owner can see whether memory pays.
9. **Telemetry and per-note recall accounting**: the typed events of the redesign, section 7 (`memory.recall_judged`, `memory.reflected`, `memory.note_judged`, `memory.stage`/`staged`/`unstaged`, `memory.reviewed`, `memory.promoted`, `memory.rejected`, `memory.held`, `memory.cost`, `memory.helped`), joined with `memory.call` (`MemoryObs`, which records `op`, `bank`, `outcome`, `reason`, `retention`, `records`, `bytes`, `ms`, `costPico`). Recall PRECISION is measured from `memory.recall_judged` against the hindsight label `memory.helped`, which is itself a judgment (never a read of the agent's words).
   - **Per-note accounting** (`MemoryMeasure.noteAccounting` / `MemoryMeasure.reviewTrigger`, pure functions in `spec/LungSpec/MemoryMeasure.lean`): for every active note in a bank, count by `(project, class)` from `memory.recall_judged` and `memory.helped` + `lung.outcome`:
     - **considered**: number of judged recalls where the note appeared in `candidates` (rated for a situation);
     - **recalled**: number of judged recalls where the note appeared in `injected`;
     - **used**: number of injected recalls where typed data shows it bore on the run—`memory.helped` is confidently `yes` (a hindsight judgment over `{task, outcome, report, note}`) OR the run's typed `lung.outcome` succeeded (`landed`), never by reading prose.
   - **Evidence-gated review (never a calendar)**: a typed pure function `MemoryMeasure.reviewTrigger` over `(considered, recalled, used, failedAfterInject)` against owner-configured evidence floors (data, never hardcoded) raises a note to the owner as a 7-part `DecisionCard` (`rewrite its cue, merge, or delete`) when: (a) it has had enough `considered` opportunities (`memory.recall_judged`) and `recalled = 0` (never recalled), (b) it is `recalled` repeatedly with `used = 0` (ignored), or (c) it is `recalled` and followed by `blocked` / `harmful` outcomes (`failedAfterInject`). No wall-clock age or calendar day count triggers review.
   - **Seed runs**: any future seed run must write `memory.retained` with `LUNG_RUN_ID` (`seed-<bank>-<batch>`) and an initial zeroed accounting row in `MemoryMeasure` (and `memory.call` on write) so accounting starts from the first recall.
   - **Spec note (to come)**: `MemoryNote` adds non-empty `appliesWhen`, `targetRole`, and `doDifferently` fields plus `Kind = Fact | Observation | Preference` (refining `Procedure`/`Rule` out of memory); `MemoryRoute` adds the admission-test truth-table clauses (`hasCueAndDiff`, `notIndexed`, `rightKind`); `MemoryMeasure` adds `NoteTally` and `reviewTrigger` with partition/monotonicity theorems and non-vacuity witnesses.
10. **Order and the rollout** (redesign section 8): the specs first (`MemoryNote`, `MemoryRecallJudge` and `MemoryMeasure`, then `MemoryRoute`, `MemoryReflect`, `MemoryStage`, `MemoryPromote`), then the judged-recall wiring, then the reflective-retain wiring with staging, then the contract (the deletions), then the review. **No memory phase may be enabled until the judged recall (for recall) and the reflective retain with staging (for retain) have landed**, and a phase is the owner's switch, shadow first (judge and record, inject or write nothing), then live. Until then `LUNG_MEMORY` stays unset in every profile, as it is today (no host profile carries the `memory` object). Any rollout plan for the memory phases is amended to this order.

## Why this and not something simpler

- **Not a threshold on the provider's score.** A similarity score is a number standing in for understanding ("is this useful for THIS task?"); 0073 itself says lung does not read the provider's ranking. The rule of this repository is that a judgment is a model's typed answer and the code is a truth table.
- **Not a heuristic secret filter.** "Is this a secret?" and "is this private to the project?" are judgments (AGENTS.md: no pattern match over text written for a reader). The existing redaction of known values stays as the first, deterministic layer; the judge catches what no list knows.
- **Not one call that writes lessons straight to the bank.** A wrong memory steers many workers; a lost lesson is cheap. So the table drops on any doubt, the write goes to staging and a review stands between staging and the banks.
- **Not a new agent kind.** Reflection is a function over typed data and one model call; the reviewer is an ordinary pool item with a profile.

## Consequences

- Runs gain latency before the first call (one parallel judge request after the recall) and at the end (reflection and judging), and a small cost; both are measured, not guessed.
- Recall injects less than today, by design; a missed help costs less than a misleading note.
- A new class of record in the journal and the telemetry; the existing wire, scope and ZDR checks are unchanged.
- The service side needs nothing new for the first phases (retain into a staging bank is a retain into a bank that is created by its first write). The review is queue-driven so that no `list` or `delete` operation is needed of the provider; revoking a promoted note is a typed list lung applies at recall (redesign 3.6 and 5.6), which is a later slice.
- 0073's state section and `docs/memory-operations.md` ("what leaves the host") are to be corrected by the slice that wires the retain, not before.

## Not decided here

The thresholds (they are data, set by probing real recalls and real notes, redesign section 6); the dollar allowances of the two new lines; the reviewer's route; whether the identity bank may ever be written automatically (the design offers it only when a profile says so, default no); who sets `holdout` (an optional control group that withholds a judged injection to measure causal help, redesign section 6, left to the owner).
