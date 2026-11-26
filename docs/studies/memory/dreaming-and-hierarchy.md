# Agent Memory Dreaming, Hierarchy, and Task-Domain vs. Lived-Experience Memory (Prospecta + lung)

Status: design study (documents only; 2026-11-25). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document. Memory remains **OFF everywhere** until owner-gated rollout phases advance (`docs/memory-rollout.md`).

Read with: `AGENTS.md`, `docs/decisions/0028-agent-identity-and-memory.md`, `docs/decisions/0073-lung-memory-via-prospecta.md`, `docs/decisions/0076-memory-is-judged-and-reflective.md`, `docs/decisions/0080-state-lives-in-the-database.md`, `docs/decisions/0081-no-feature-flags.md`, `docs/memory-rollout.md`, `docs/studies/memory-integration/README.md`, `docs/studies/memory-integration/redesign.md`, `docs/studies/memory-integration/slices.md`, and `docs/studies/memory-integration/design-docs-index.md`.

---

## 0. Executive Summary & Core Constraints

Anthropic's *"The components of agent memory"* highlights five high-leverage mechanisms:
1. **Offline dreaming**: background consolidation over transcripts/journals to verify notes against ground truth, deduplicate, and prune—avoiding in-session distraction.
2. **Two-tier hierarchy**: tiny injected index + searchable store vs. full search.
3. **Linked synthesis pages ("wikis") paired with search** for multi-document questions, with a **one-writer-per-page + verbatim-quote** rule (avoiding lossy shared summary tables) and guarding against the **"Borges map"** anti-pattern (synthesis larger than sources).
4. **Access-driven / drift-driven verification cadence**: using per-note recall frequency and source-change signals, never a fixed calendar.
5. **Guidance over rigid write rules** for frontier models.

This study maps those five mechanisms onto **Prospecta** (the shared memory engine) and **lung** (the verified bare-metal agent harness), obeying two non-negotiable owner constraints and lung's core invariants:

- **Shared engine (Prospecta) first:** Dreaming, ground-truth verification, synthesis page maintenance, hierarchy management, and per-note recall accounting belong in Prospecta so **every** agent and client benefits without duplicating logic. Lung provides only the thin `vbm-memory` port, inbox-message triggers, judged-recall / truth-table enforcement (`spec/`), and typed telemetry emission.
- **Task-domain vs. Lived-experience profiles:**
  - **Task-domain agents** (bounded domain: codebases, ops, repeatable rules) use a compact dream-maintained **two-tier hierarchy** (tiny injected index + linked topic synthesis pages + `MemoryRoute` admission test).
  - **Lived-experience beings** (continuous beings accumulating conversations, relationships, evolving preferences, and ongoing narrative all day, every day) **cannot** be forced through a tiny static injected header alone. Prospecta supports a distinct **lived-experience profile** with episodic/temporal/associative recall, salience tagging, rolling narrative/identity consolidation, and context-sensitive retrieval.
- **Lung invariants preserved:** Code decides, a decision model judges (no heuristics, regexes, or numeric thresholds standing in for understanding; `AGENTS.md`); all state lives in the shared Postgres database (`0080`); no feature flags—branch by abstraction with unwired proved specs and one wiring commit (`0081`); no arbitrary caps or calendar timers (`docs/limits.md`, `0076` §9); generic wording throughout.

---

## 1. Shared Engine (Prospecta) vs. Harness (lung) Boundary

To prevent per-fleet or per-agent glue, Prospecta owns **all memory lifecycle, storage, indexing, synthesis, accounting, and offline dreaming**, while lung owns **only** the verified harness boundary:

| Responsibility | Shared Engine: **Prospecta** (Postgres + pgvector + HTTP service) | Harness: **lung** (`spec/` + `impl/` + `vbm-memory`) |
|---|---|---|
| **Storage & State (`0080`)** | Owns all banks (`class`, `domain`, `identity`, `stage`), synthesis pages, episodic streams, verbatim source pointers, per-note accounting rows, and dream job state in Postgres. | Holds zero memory state on disk. Reads DB-configured bank attachment rules (`MemoryBanks`). |
| **Two-Tier Hierarchy & Synthesis** | Maintains tier-1 compact index artifacts (for task-domain profiles), tier-2 linked synthesis ("wiki") pages, one-writer-per-page locks, verbatim-quote links, and Borges-map size invariants. | Requests recall or index via the `vbm-memory` HTTP port; never builds or merges wiki pages locally. |
| **Recall & Retrieval** | Executes profile-aware retrieval: hybrid vector/lexical/temporal/associative search over attached banks + synthesis pages; returns bounded excerpts, provenance handles, and retrieval scores. | Forms typed `RecallTask` (`MemoryRecallJudge.taskOf`), runs ONE decision-model request (`useful`, `misleads`, `conflicts_with_brief`), applies `spec/` truth table, and injects inside `MemoryWire` unforgeable quote fence (`memory_cannot_prompt`). |
| **Per-Note Recall Accounting** | Stores `considered`, `recalled`, `used`, `failedAfterInject` counters per `(note_id, bank, project, class)` in Postgres; evaluates `reviewTrigger` conditions on event updates. | Emits typed `memory.call`, `memory.recall_judged`, `memory.helped`, and `lung.outcome` events/updates to Prospecta's accounting endpoint (or shared DB). |
| **Offline Dreaming & Verification** | Schedules and runs all dreaming passes (dedupe, ground-truth check against repo/DB/transcripts, synthesis page updates, Borges-map pruning, lived-experience narrative consolidation) as background service jobs. | Sends **inbox-message triggers** (`DocsChanged`, `DecisionsChanged`, `RunCompleted`, `AccountingThresholdCrossed`) and provides read-only ground-truth ports (repo commit / DB decision row / session facts) when Prospecta requests verification. |
| **Admission, Staging & Promotion** | Stores staged notes (`stage_prefix`), enforces `one-writer-per-page` and `verbatim-quote` schema constraints, and executes `supersedes` / `withdraw` / `revoked` state transitions on promotion. | Runs `MemoryReflect` (post-outcome reflection over `SessionFacts`), `MemoryRoute` admission test (`appliesWhen`, `targetRole`, `doDifferently`, `notIndexed`, `rightKind`), and owner-gated `MemoryPromote` review items (`decisions.v1`). |
| **ZDR & Scope Enforcement** | Enforces bank isolation and attests `retention` on every reply. | Verifies `retention: attested` when `memory_zdr = true` and `checkScope` on every returned record (`MemoryWire`, fail closed). |

**Why this split works:**
- Any non-lung client (e.g., interactive Ask chats, external orchestrators, or lived-experience runtimes) connects to Prospecta and automatically gets dreaming, synthesis pages, accounting, and profile-appropriate retrieval.
- Lung's `spec/` remains focused on what must be formally proved at the agent boundary: `memory_cannot_prompt`, unforgeable fences, ZDR fail-closed, scope safety, and truth-table decisions.

---

## 2. Task-Domain vs. Lived-Experience Memory Profiles

Prospecta models bank behaviour through a typed **`MemoryProfileKind`** (`task_domain` | `lived_experience`), stored as bank/profile configuration in Postgres (`0080`), never as a boolean feature flag (`0081`):

| Dimension | Profile A: **Task-Domain Agent** (bounded job function: codebases, ops, repeatable rules) | Profile B: **Lived-Experience Being** (continuous identity: relationships, preferences, ongoing narrative) |
|---|---|---|
| **Primary Nature of Knowledge** | Empirical findings, non-obvious hazards, architectural constraints, and multi-doc domain syntheses. | Episodic events, relational context, evolving preferences, commitments, emotional/salience markers, and continuous self-narrative. |
| **Tier-1 Injection (Start of Run/Turn)** | **Compact dream-maintained index**: a tiny, structured table of contents of active synthesis pages and high-signal domain facts (pointers + 1-line cues), plus deterministic `BindingContextBundle` (`design-docs-index.md`). | **Dynamic working-memory frame** (not a static rule header): active relationship/conversation context, recent high-salience episodes, current commitments, and identity-core anchors—assembled per turn/session from associative + temporal cues. |
| **Tier-2 Store & Structure** | **Linked synthesis pages ("wikis") + atomic admitted notes** (`Fact`, `Observation`). Strictly separated from `design_doc` and `decision_record` banks (`design-docs-index.md` §4). | **Episodic timeline + associative entity/relationship graph + rolling narrative chapters**. Notes carry `kind = Preference | Episode | Relationship | Narrative` alongside `Fact`/`Observation`. |
| **Admission / Write Discipline** | **Strict admission test** (`0076` §5.1, `docs/memory-rollout.md` §5.1): must state `appliesWhen`, `targetRole`, `doDifferently`; must not duplicate indexed docs/skills; staged and reviewed before promotion. | **Guidance over rigid write rules**: frontier models are given high-level guidance on what is worth remembering (significant interactions, preference shifts, promises, turning points) without requiring a rigid `doDifferently` engineering cue. Salience is judged, not regex-filtered. |
| **Retrieval & Recall** | Task-brief query (`MemoryRecallJudge.taskOf`) -> hybrid vector/lexical search over domain/class banks + synthesis pages -> `useful` / `misleads` Judge gate. | **Multi-signal associative + temporal + salience recall**: queries blend current conversational context, named entities/interlocutors, recency/temporal anchors, and salience weight; judged for relevance and relational coherence rather than task-execution utility alone. |
| **Dreaming Focus** | Verify facts against current `main` commit / Postgres decisions; merge duplicates into linked synthesis pages; enforce Borges-map ratio; trigger `reviewTrigger` on unused/misleading notes. | Consolidate raw daily transcripts into episodic summaries; update rolling narrative/identity chapters; resolve preference evolution (`supersedes` older preference while preserving historical episode); decay low-salience routine chatter without erasing core relational history. |
| **Concurrency & Identity (`0028`)** | Stateless workers; multiple instances share `domain` and `class` banks read-only, writing only via staged reflection. | Multiple concurrent instances of one identity (`0028` §1.4) read the same `identity` bank and append verbatim episodic records; Prospecta's offline dreaming reconciles concurrent episodes into coherent narrative pages. |

### Why Lived-Experience Memory Cannot Use a Tiny Static Index Alone
A task-domain codebase has a bounded surface (modules, build gates, known hazards) that compresses cleanly into a ~1–2 KB index pointing to synthesis pages. By contrast, a lived-experience being accumulates open-ended, time-indexed experiences across many people, topics, and moods every day:
1. A tiny static index cannot anticipate which past conversation, shared joke, or subtle preference shift will become relevant mid-dialogue.
2. Compressing continuous life into static bullet rules strips temporal ordering ("we resolved that last Tuesday") and relational nuance.
3. Therefore, Prospecta gives `lived_experience` banks **first-class temporal/episodic indexing, entity-linked associative graph edges, and salience-weighted rolling narratives**, while still enforcing verbatim-source provenance and non-destructive supersession.

---

## 3. Dreaming Passes & Ground-Truth Verification

Offline **dreaming** runs inside Prospecta as asynchronous background passes triggered by events (Section 4), never on the critical path of an active agent turn. This eliminates in-session distraction and context pollution.

### 3.1 Inputs to Dreaming
- **Verbatim transcripts & typed journals**: `SessionFacts` from completed lung runs (or conversation transcripts for lived-experience beings), stored with provenance handles (`run_id`, `session_id`, timestamps, participant/project IDs).
- **Staged & active notes**: notes in `stage_*` and active `domain`/`class`/`identity` banks.
- **Ground-truth ports**:
  - For task-domain banks: read-only access to the project's `git` tree at `main` (`RepoRef`), Postgres `decision_record` table (`0080`), and `design_doc` manifests (`design-docs-index.md`).
  - For lived-experience banks: verbatim conversation logs and explicit user/owner corrections.

### 3.2 The Five Dreaming Passes

1. **Pass 1 — Ground-Truth Verification (Staleness & Contradiction Check)**
   - Prospecta selects candidate active notes/synthesis claims flagged by drift or recall-accounting signals (Section 4).
   - For task-domain notes, Prospecta pairs the note with its cited `source_ref`, current `main` commit diff, or current `decision_record` rows and asks a Judge-class model: *"Given the current ground truth, is this note still accurate, or is it superseded/contradicted?"*
   - Contradictions against an accepted `decision_record` or `design_doc` are **never** silently resolved: the note is marked `held` and surfaced via `DecisionCard` (`0081`) for owner resolution (`contradicts_decision` -> `memory.held`).
   - Verified-stale notes are marked `superseded` (linking to the newer note/commit) or `withdrawn` (if no longer true), preserving audit history.

2. **Pass 2 — Deduplication & Admission / Guidance Check**
   - Clusters semantically overlapping notes in staging or active banks.
   - For `task_domain` banks, enforces the `MemoryRoute` admission test (`appliesWhen`, `targetRole`, `doDifferently`, `notIndexed`, `rightKind`); notes that duplicate an already-indexed `AGENTS.md` rule, decision record, or skill are dropped/withdrawn with a pointer.
   - For `lived_experience` banks, merges duplicate episodic observations while preserving distinct timestamps and interlocutor attributions.

3. **Pass 3 — Linked Synthesis Pages ("Wikis") with One-Writer-Per-Page + Verbatim Quotes**
   - When multiple verified atomic notes accumulate around a topic (or multi-document questions span several notes/decisions), Prospecta synthesizes or updates a **linked synthesis page** (`kind = synthesis_page`).
   - **One-writer-per-page rule:** Prospecta acquires an exclusive page-level lock in Postgres (`synthesis_page_lock` on `(bank_id, page_slug)`) during a synthesis pass. Only one dreamer job writes a given page at a time—eliminating lossy concurrent summary-table overwrites.
   - **Verbatim-quote rule:** Every claim on a synthesis page **must** cite its underlying atomic notes/sources via immutable `SourceQuote { source_id, bank, commit_or_ts, verbatim_excerpt }`. A synthesis page is a curated map over verbatim sources, never a replacement that discards raw evidence.

4. **Pass 4 — Borges-Map Pruning (Anti-Bloat Invariant)**
   - **The Borges-map anti-pattern:** synthesis pages or indexes that grow larger than—or merely paraphrase—the underlying sources they summarize.
   - During dreaming, Prospecta computes the byte/token ratio of each synthesis page against the sum of its cited verbatim sources and checks whether the page adds cross-document structure rather than restating single notes.
   - If a synthesis page bloats (approaching or exceeding source size, or repeating single-note content without multi-doc synthesis), the dreamer **prunes** it: collapsing redundant prose back to `DocPointer` / `NotePointer` links, splitting overgrown pages by sub-topic, or retiring single-source pages in favour of direct note recall.

5. **Pass 5 — Tier-1 Index Refresh (Task-Domain) & Narrative Consolidation (Lived-Experience)**
   - **Task-domain:** Regenerates the compact Tier-1 index (page titles + 1-line `appliesWhen` cues + pointers) from active synthesis pages and top-salience unmerged notes, keeping it tiny so it fits cleanly in claim-time context.
   - **Lived-experience:** Updates rolling narrative chapters and entity/relationship summaries from recent high-salience episodes, keeping active working-memory frames coherent across instances (`0028`).

---

## 4. Event-, Access-, and Drift-Driven Cadence (No Calendars, No Arbitrary Caps)

Consistent with `AGENTS.md`, `docs/limits.md`, and `docs/decisions/0076-memory-is-judged-and-reflective.md` (§9), **no fixed calendar schedule (e.g., "dream every night at 02:00" or "expire after 30 days") and no arbitrary numeric cap** may govern dreaming or verification. Instead, cadence is strictly **event-, access-, and drift-driven**:

### 4.1 Triggers (Inbox Messages & Typed State Transitions)
1. **Access-driven (Per-Note Recall Accounting, `MemoryMeasure`):**
   - Every judged recall updates per-note counters in Postgres: `considered`, `recalled`, `used` (`memory.helped = yes` or `lung.outcome = landed`), and `failedAfterInject` (`blocked` / `harmful`).
   - When `MemoryMeasure.reviewTrigger` fires against owner-configured evidence floors (profile data, never hardcoded constants):
     - *High `considered`, `recalled = 0`*: cue (`appliesWhen`) is weak or mismatched -> triggers dreaming Pass 2/3 to rewrite cue, merge, or prune.
     - *High `recalled`, `used = 0`*: note is noisy/ignored -> triggers dreaming Pass 1/4 to verify or retire.
     - *Non-zero `failedAfterInject`*: note correlates with failure -> immediate Pass 1 ground-truth verification and potential `hold` for owner review.
   - **High-access prioritization:** Notes recalled most frequently are verified first whenever source drift occurs, ensuring high-leverage memories never go stale silently.
2. **Drift-driven (Source Change Signals):**
   - **`DocsChanged { project, prev_commit, new_commit, changed_paths }`** (from `vbm-land` / `land-direct` on `main` fast-forward) or **`StoreDocsChanged`**: Prospecta intersects `changed_paths` with `source_ref` / `binds_areas` of active notes and synthesis pages, queueing Pass 1 verification **only** for affected memories.
   - **`DecisionsChanged { project, decision_ids, version }`**: When a decision is superseded or retired in Postgres, Prospecta immediately queues Pass 1 verification for any note or synthesis page citing or overlapping `binds_areas` of those `decision_ids`.
   - **`IndexDrift`**: Deterministic manifest check mismatch triggers targeted re-indexing.
3. **Accumulation-driven (Transcripts & Staging):**
   - **`RunCompleted` / `SessionEnded`**: Queues `MemoryReflect` -> staging; once staged notes accumulate for a topic/bank (or a lived-experience session closes with salient events), Prospecta runs Pass 2/3/5 consolidation.

---

## 5. Ordered First Slices (Prospecta + lung)

Following `docs/decisions/0081-no-feature-flags.md` (no boolean feature flags; spec-first unwired proved modules, then one wiring commit; ~150 lines per slice) and `docs/memory-rollout.md` (owner-gated phases):

| Order | Repo | Slice | What lands | Depends on / Deletes |
|---|---|---|---|---|
| **1** | **Prospecta** | **P-S1: Profile schema & per-note accounting tables** | Add `MemoryProfileKind` (`task_domain` \| `lived_experience`), `synthesis_pages` (with `page_lock`, `source_quotes`), and `note_accounting` (`considered`, `recalled`, `used`, `failed_after_inject`) to Postgres schema. | `0080` Postgres-only state. |
| **2** | **Prospecta** | **P-S2: Accounting & drift-trigger endpoints** | Extend Prospecta HTTP API with `/v1/accounting/record` (accepts `recall_judged`, `helped`, `outcome` updates) and `/v1/events/drift` (`DocsChanged`, `DecisionsChanged`), enqueueing targeted dream jobs in Postgres. | P-S1. |
| **3** | **lung** | **L-S1: `MemoryMeasure` accounting & `reviewTrigger` spec** | Unwired `spec/LungSpec/MemoryMeasure.lean` extensions: `NoteTally` (`considered`, `recalled`, `used`, `failedAfterInject`), `reviewTrigger` pure function over evidence floors, partition/monotonicity theorems, and non-vacuity witnesses (`0076` §9). | Existing `MemoryRecallJudge` / `MemoryObs` (`slices.md` S1–S5). |
| **4** | **lung** | **L-S2: Thin port & inbox-message triggers** | Extend `vbm-memory` port + `Lung.Memory` handler to emit accounting updates and forward `DocsChanged` / `DecisionsChanged` inbox events to Prospecta's `/v1/events/drift` (and `MemoryProfileKind` as profile data, no feature flag). | P-S2, L-S1. Replaces any ad-hoc local staleness tracking. |
| **5** | **Prospecta** | **P-S3: Offline dreaming Pass 1 & 2 (Task-Domain)** | Background worker in Prospecta: ground-truth verification against `RepoRef` / `DecisionsChanged` + deduplication + `MemoryRoute` admission-test enforcement; `contradicts_decision` emits `held` status. | P-S2. |
| **6** | **Prospecta** | **P-S4: Synthesis pages, one-writer lock & Borges-map check** | Implement Pass 3 (one-writer-per-page lock + mandatory `verbatim_quote` citations), Pass 4 (Borges-map size/redundancy pruning), and Pass 5 (compact Tier-1 index generation) for `task_domain` banks. | P-S3. |
| **7** | **lung** | **L-S3: Tier-1 index injection + `DecisionCard` for held contradictions** | Wire `vbm-memory` recall to accept Prospecta's Tier-1 index + Tier-2 synthesis pointers inside `MemoryWire` quote fence (`memory_cannot_prompt`), and surface Prospecta `held` / `reviewTrigger` items as 7-part `DecisionCard`s (`vbm-card`, `0081`). | P-S4, L-S2. |
| **8** | **Prospecta** | **P-S5: Lived-experience profile (episodic + narrative dreaming)** | Implement `lived_experience` retrieval (temporal + associative + salience) and Pass 5 rolling narrative/preference consolidation with non-destructive `supersedes`, keeping `task_domain` static-index logic separate by profile data. | P-S4. |
| **9** | **lung** | **L-S4: Lived-experience identity-bank attachment (owner-gated P5)** | Attach `lived_experience` identity profile via `MemoryBanks` data for continuous-being instances (`0028`, `docs/memory-rollout.md` P5), with shadow evaluation before live. | P-S5, L-S3. |

---

## 6. What Was Not Verified (Candour)

1. **Prospecta repository internals:** This study was written solely from `lung` repository documents (`AGENTS.md`, `0028`, `0073`, `0076`, `0080`, `0081`, `docs/memory-rollout.md`, and `docs/studies/memory-integration/*`). Prospecta's actual codebase, current Postgres schema, and PRs 100/101 referenced in `0073` were **not** read or verified.
2. **Landed status of `memory-integration` slices:** `docs/studies/memory-integration/slices.md` and `redesign.md` describe slices S0–S13 and 11–20 as unlanded at their time of writing; I did not inspect `spec/LungSpec/` or `impl/Lung/` to verify which of those prerequisite slices have since landed.
3. **External Anthropic article:** The five mechanisms from Anthropic's *"The components of agent memory"* were taken from the task brief; the external article itself was not fetched or read.
4. **Build and gates:** No Lean build, `scripts/tier1.sh`, or live Prospecta call was run (documents-only study).
