# Indexing Design Documents and Decision Records for Automatic Recall

Status: design study (documents only; 2026-11-22, corrected 2026-11-22). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document. The memory subsystem is **OFF everywhere**; enabling any part of it is the owner's decision (section 7).

Read with: `AGENTS.md`, `docs/decisions/0073-lung-memory-via-prospecta.md`, `docs/decisions/0076-memory-is-judged-and-reflective.md`, `docs/decisions/0080-state-lives-in-the-database.md`, `docs/memory-rollout.md`, `docs/studies/memory-integration/README.md`, `docs/studies/memory-integration/redesign.md`, `docs/studies/memory-integration/slices.md`, `docs/studies/shared-ui/gateway.md`, `docs/chat-agents.md`, `docs/instructions.md`, `scripts/generated-paths.txt`.

## 0. The Owner's Ruling (2026-11-22)

1. **Decisions are audit-trail records in the database; design documents are an independent thing.**
   - A **decision** (who decided what, when, on what grounds, what it supersedes and binds) is part of the project's audit trail and lives as a **record in the shared Postgres database** (`docs/decisions/0080-state-lives-in-the-database.md`) for **every project**—not all projects are software (a farm, a company, a household has decisions and no repository).
   - A **design document** (specification prose, theory, design study, charter prose) is authored markdown kept with the code in a software project's repository, and in another kind of project lives in that kind's own store, kept by pointer.
   - A decision record may point to design documents (by `path` and `commit` in a software project, or by a store pointer otherwise); **neither is a copy of the other**. Existing decision markdown in `lung` (`docs/decisions/*.md`) is imported into the database as decision records and stays in place as the design document each record points to.
2. **Two independent sources are indexed by memory.** A derived, rebuildable index over **decision records** (from the database) and **design documents** (from the repository or the project's document store) makes both available by **automatic, judged recall** to every agent (workers at claim time and during work) and to the **Ask chats** of the user interface (`docs/studies/shared-ui/gateway.md`, `docs/chat-agents.md`). A project without a repository gets the exact same recall over its database decisions and its own document stores.
3. **Same rules as the rest of lung.** Code decides; a decision model judges; no heuristics, regexes, or similarity thresholds stand in for understanding; no caps of our own (`docs/limits.md`); generic over any project and any project kind (paths, stores, document kinds, and areas are data, never hardcoded to `lung` or to software repositories).

---

## 1. Two Indexed Sources: Design Documents and Decision Records

Memory indexes **two independent sources** per project, in separate derived banks (`lung-docs-<project>` and `lung-decisions-<project>`):

1. **Design documents** — authored prose (specification prose, theory, design studies, charter prose). For a software project, they live in the repository (`git`); for a project without a repository (a farm, a company, a household), they live in that project kind's own document store, referenced by store pointer.
2. **Decision records** — audit-trail rows in the shared Postgres database (`docs/decisions/0080-state-lives-in-the-database.md`), present for **every project** regardless of whether it has a repository.

### 1.1 Source A: Design Documents (Repository or Project Store)

Which documents belong in the index is **project data** (an index manifest in the project's database configuration or repository config, e.g. include/exclude rules, store bindings, and kind mappings), never hardcoded to one repository or project kind.

For a software repository structured like `lung`, the authored design corpus is:

| Document kind (`DocKind`) | Typical paths (data) | Role |
|---|---|---|
| `charter` | `AGENTS.md`, nested `**/AGENTS.md`, `docs/worker-brief.md`, `docs/instructions.md` | Binding conventions for agents working in that scope |
| `spec_prose` | `docs/*.md` (e.g. `limits.md`, `trust-boundary.md`, `memory-operations.md`, `chat-agents.md`, `memory-rollout.md`) and imported `docs/decisions/*.md` prose | Authoritative design and operational prose (with `docs/decisions/*.md` remaining as design docs pointed to by database decision records) |
| `theory` | `docs/theory/*.md` | Conceptual models and formal framings |
| `study` | `docs/studies/**/*.md` | Design studies, audits, gap analyses, rollout plans |

For a non-repository project (e.g. a farm, company, or household), the manifest binds the project's document store(s) (object store, document table, or shared drive) with the same `DocKind` taxonomy (`charter`, `spec_prose`, `theory`, `study`).

**Excluded (never indexed as design documents):**
- **Generated views and artefacts**, as declared by `scripts/generated-paths.txt` (or the project's equivalent): generated registers/reports/decision views rendered from database rows, `docs/proof-ledger.md`, gate baselines (`scripts/*-baseline.txt`), `scripts/tests-map.txt`, generated Lean registries, and generated UI/vector artefacts.
- **Source code and structured runtime records**: `.lean`, `.c`, `.py`, `.sh`, `.sql`, and structured database state (queried directly by `TypedState`, never as prose design docs).
- **Binary / rendered artefacts** (unless text-extracted in a project's store manifest): `.pdf`, `.pptx`, `.svg`, `.png`.
- **Non-authored scratch/smoke logs**: e.g. `docs/runs/`, `docs/fleet-smoke/` (unless a project's manifest explicitly opts a directory in).

#### How a Design Document Chunk Is Shaped (`DocChunkMeta`)

Documents are chunked **by markdown section** (or store section), never by fixed byte/token windows or arbitrary character offsets:

1. **Heading path:** Every chunk carries its full `heading_path` from the document title down to the section's own heading, e.g. `["# 0076: Memory is judged and reflective", "## Decisions", "### 1. Recall is judged"]`.
2. **Section boundary:** A chunk contains the prose, lists, tables, and fenced code blocks belonging to that heading up to the next heading of equal or higher level (preamble before the first H2 becomes its own header/overview chunk).
3. **Oversized sections:** If a single section exceeds the embedding model's input window (a property of the model route, never a number of ours), it is split at **paragraph boundaries** while preserving the exact same `heading_path` and adding a `(part i of n)` ordinal. A section is never truncated or cut mid-sentence.

Every design-document chunk carries a closed, typed metadata record (`DocChunkMeta`):

| Field | Type / Values | Source |
|---|---|---|
| `project` | `String` (project id) | Project index config |
| `source_ref` | `RepoRef { path, commit }` or `StoreRef { store_id, object_id, version }` | `git` tree or project document store |
| `document_kind` | `charter \| spec_prose \| theory \| study` | Project manifest rule |
| `heading_path` | `List String` | Markdown AST / section parser |
| `part` | `Option (Nat × Nat)` | Present only if a large section was split across embedding windows |
| `areas` | `List String` (e.g. `spec`, `impl`, `substrate`, `pool`, `telemetry`, `memory`, `ui`, `gates`, or domain areas for non-software projects) | Declared in document header or mapped from project area table (data) |
| `visibility` | `public \| private \| confidential` | Inherited from project `visibility` (study slice S11) |

#### How Design-Document Recall Returns (Excerpt + Handle)

Consistent with `docs/decisions/0002-context-economy.md` (bounded admission, full content out of line) and `docs/decisions/0028-agent-identity-and-memory.md` ("reads are pointers"):

- **What recall returns:** A bounded **excerpt** of the matching section plus a **pointer handle**:
  ```
  DocPointer { project, source_ref (RepoRef | StoreRef), heading_path, line_start?, line_end?, document_kind }
  ```
- **What enters the context:** Inside the unforgeable quote fence (`MemoryWire.render`), the model sees the citation header (`bank=lung-docs-<project> ref=<path@commit | store:object@version> section=<heading_path> kind=<kind>`) and the bounded excerpt.
- **How the full document is read:** An agent or Ask chat that needs the full text reads `path` (or `git show <commit>:<path>`) in a repository project, or fetches `StoreRef` via the project's document-store port in a non-repository project. Memory never holds a second authoritative copy that can drift from the source.

---

### 1.2 Source B: Decision Records (Database Audit Trail for Every Project)

Every project—software or not—records its decisions in the shared Postgres database (`docs/decisions/0080-state-lives-in-the-database.md`). Existing `docs/decisions/*.md` files in `lung` are imported into this table as decision records and remain in `git` as the design documents those records point to.

#### How a Decision Record Is Shaped (`DecisionRecordMeta`)

A decision record is structured audit-trail data:

| Field | Type / Values | Notes |
|---|---|---|
| `project` | `String` (project id) | Any project (software or non-software) |
| `decision_id` | `String` (e.g. `"0076"`, `"0080"`, or project-scoped id) | Stable primary key in the decisions table |
| `title` | `String` | Short statement of what was decided |
| `who` | `String` (actor / owner identity) | Who made the decision |
| `decided_at` | `Timestamp` | When it was decided |
| `what` | `String` | The ruling itself |
| `grounds` | `String` | Rationale, evidence, or constraints |
| `status` | `proposed \| decided \| accepted \| superseded \| retired` | Closed enum; unknown status fails closed as `unclassified` and is surfaced |
| `supersedes` | `List String` (`decision_id`s) | Decisions this record replaces |
| `superseded_by` | `List String` (`decision_id`s) | Decisions that replace this record |
| `binds_areas` | `List String` | Areas / domains this decision governs |
| `doc_pointers` | `List DocRef` (`RepoRef { path, commit }` or `StoreRef { store_id, object_id, version }`) | Optional pointers to supporting design documents (never a copy) |
| `visibility` | `public \| private \| confidential` | Inherited from project `visibility` |

#### How a Decision Chunk Is Shaped

Unlike prose documents (which split by markdown heading), a decision record is **chunked as a single self-contained record** (`title` + `what` + `grounds` + `who`/`decided_at`), carrying the full `DecisionRecordMeta`:
- If `grounds` exceeds the embedding model's input window, `grounds` is split at **paragraph boundaries** into `(part i of n)` chunks, each repeating `decision_id`, `title`, `what`, `status`, `supersedes`/`superseded_by`, `binds_areas`, and `doc_pointers` so no chunk loses its ruling or provenance.

#### How Decision Recall Returns (Excerpt + Handle + Design-Doc Pointers)

- **What recall returns:** A bounded **excerpt** of the decision record (`what` and matching `grounds`) plus a **database handle** that carries its pointers to any linked design documents:
  ```
  DecisionPointer {
    project, decision_id, version, status, who, decided_at,
    supersedes, superseded_by, binds_areas, doc_pointers : List DocRef
  }
  ```
- **What enters the context:** Inside the unforgeable quote fence (`MemoryWire.render`), the model sees the citation header (`bank=lung-decisions-<project> decision=<decision_id> status=<status> who=<who> at=<decided_at> [superseded_by=<list>] [docs=<doc_pointers>]`) and the bounded excerpt.
- **How the full record and linked design docs are read:** An agent or Ask chat reads the full decision row from the database handle (`decision_id`) and, when deeper specification prose or theory is needed, follows `doc_pointers` to read the linked design document (`path` at `commit`, or `StoreRef`). Neither copies the other.

---

## 2. Freshness: Derived, Rebuildable, Event-Triggered

### 2.1 Derived Indexes, Never State of Record

Both indexes (`lung-docs-<project>` for design documents and `lung-decisions-<project>` for decision records) are **strictly derived** from their sources of record (`git` or the project's document store, and the shared Postgres database). Neither is state of record: either may be dropped in full and rebuilt deterministically from its source without losing any information.

### 2.2 Landing and Record Changes as Inbox Messages (No Timer, No Scan Loop)

Per `docs/studies/shared-ui/gateway.md` invariant 1 ("Every action is an inbox message or typed event"):

1. **Design-document trigger (software projects):** When `land-direct` (or `vbm-land`) fast-forwards `main` from `prev_commit` to `new_commit`, it emits a typed inbox message to the indexer profile:
   ```
   DocsChanged { project, prev_commit, new_commit, changed_paths }
   ```
   For a non-repository project, the project's document store emits the equivalent typed message on document write/delete:
   ```
   StoreDocsChanged { project, store_id, changed_objects }
   ```
2. **Decision-record trigger (every project):** When a decision row is inserted, amended, accepted, superseded, or retired in Postgres, the database transaction / gateway emits a typed event:
   ```
   DecisionsChanged { project, decision_ids, version }
   ```
   There is **no polling timer** and **no background scan loop** for either source.
3. **Exact incremental update:**
   - **Design documents:** Intersect `changed_paths` (from `git diff-tree --name-status prev_commit new_commit`) or `changed_objects` with the project's indexable-document rules. Added/modified documents are re-chunked at `new_commit` (or new `version`) and upserted while retiring prior chunks; deleted/renamed-away documents are immediately **withdrawn** (`withdrawn = true` / removed from active retrieval).
   - **Decision records:** Re-chunk only the affected `decision_ids` from Postgres (including `superseded_by` backlinks on any decision `A` when `B` is recorded with `supersedes: [A]`) and upsert into `lung-decisions-<project>`.

### 2.3 Handling Superseded and Outdated Decisions

- **Database truth & metadata propagation:** Supersession is first-class in the database audit trail. When decision `B` is recorded with `supersedes: [A]`, Postgres updates `A.status = superseded` and `A.superseded_by = [B]`, and `DecisionsChanged` propagates both `A` and `B` to `lung-decisions-<project>`.
- **Demotion in retrieval & recall:**
  - Active recall filters out `withdrawn` chunks unconditionally.
  - When a decision record has `status = superseded` or `retired`, it is **demoted** in candidate retrieval (ranked below active/accepted decisions, or excluded unless the query/task explicitly asks about history or the superseding decision `B` itself is also returned).
  - If a superseded decision `A` is ever included in a recall result (for instance, because an item cites its `decision_id`), the citation header **explicitly states `status=superseded superseded_by=<B>`**, and the recall judge is given both `A` (with its `superseded_by` and `doc_pointers`) and `B` so the judge sees `A` is no longer current.

### 2.4 Verification Against Both Sources

Because both indexes are derived, correctness against each source of record is verified deterministically in code (no prose check):

1. **Design documents (`indexMatchesSource`):**
   - For a repository project: compute the expected manifest from `git ls-tree -r <main_commit>` filtered by the project's indexable rules (`(path, blob_sha256)`) and compare against active entries in `lung-docs-<project>`.
   - For a non-repository project: compute the expected manifest from the document store's active object list (`(store_id, object_id, content_sha256, version)`) and compare against `lung-docs-<project>`.
   - Zero active chunks may exist for deleted or excluded paths/objects.
2. **Decision records (`indexMatchesDecisions`):**
   - Query `(decision_id, updated_at / version, status, content_sha256)` from the project's decisions table in Postgres and compare against active entries in `lung-decisions-<project>`.
3. Any mismatch (e.g. a dropped message or interrupted batch) emits a typed `IndexDrift { project, source_kind }` event and triggers a targeted re-index of the differing entries (or a full deterministic rebuild from the source).

---

## 3. Recall: Judged, Typed Claim-Time Bundle, Ask Chats, and Conflict Surfacing

### 3.1 Judged Recall (No Thresholds, No Keyword Matching)

Recall over both `lung-decisions-<project>` and `lung-docs-<project>` uses the **same judged-recall architecture** specified in `docs/decisions/0076-memory-is-judged-and-reflective.md` and `docs/studies/memory-integration/redesign.md` (§2):

1. **Typed task:** `MemoryRecallJudge.taskOf` builds the query from `{brief, project, class, areas}` (or `{user_message, project, areas}` for an Ask chat).
2. **Candidate retrieval:** The index/provider returns candidate chunks from `lung-decisions-<project>` (demoting `superseded`/`retired` records) and `lung-docs-<project>`. Retrieval ranking is only candidate generation—never the decision.
3. **Decision model judgment:** One Judge-port request asks two independent `noul` questions per candidate (`useful.<n>` and `misleads.<n>`). For a decision candidate, the state includes `decision_id`, `status`, `who`, `decided_at`, `supersedes`/`superseded_by`, `binds_areas`, `doc_pointers`, and excerpt; for a design-doc candidate, it includes `document_kind`, `source_ref`, `areas`, `heading_path`, and excerpt.
4. **Truth table in `spec/`:** Inject iff `useful` is `yes` AND `misleads` is `no` (and not `withdrawn`). Any failed, unsettled, or undecodable answer skips the candidate. Empty injected set injects nothing.
5. **Typed record:** Every judged recall writes `memory.recall_judged` with candidate handles (`DecisionPointer` / `DocPointer`), judge answers, thresholds, and injected indices.

### 3.2 What an Agent Receives at Claim Time

At claim/start time, a worker of **any project** (with or without a repository) receives two complementary things—neither is raw, unjudged prose:

1. **A typed `BindingContextBundle`** computed deterministically from the database for the item's `project` and `areas` (plus `AGENTS.md` hierarchy loaded by `Lung.Instructions` when the project has a repository):
   ```
   BindingContextBundle {
     project           : String,
     source_version    : Option String,          -- main commit SHA if repo project, else store snapshot
     areas             : List String,
     binding_decisions : List DecisionPointer,   -- accepted/decided database records whose `binds_areas` intersect the item's areas (each carrying its `doc_pointers`)
     charter_pointers  : List DocPointer         -- relevant charter docs from the repo or project store
   }
   ```
   This guarantees that hard constraints governing the item's area (e.g. "no caps of our own", "spec first", or a farm's grazing/water rules) are present by typed area membership, even if a semantic search query would not have surfaced them.
2. **Task-specific judged recall** (before the first model call): `MemoryRecallJudge` runs over the candidate chunks returned for the item's `brief` from `lung-decisions-<project>` and `lung-docs-<project>`, injecting only the excerpts the judge marks `useful = yes, misleads = no`, rendered inside the unforgeable quote fence with their handles (`DecisionPointer` including `doc_pointers`, or `DocPointer`).

### 3.3 What an Ask Chat Receives

An Ask chat (`docs/studies/shared-ui/gateway.md` §3, `docs/chat-agents.md`) is an ordinary lung session (`LUNG_SESSION=1`, read-only working copy at `commit` for a software project, or read-only store port for a non-repository project):

- Unlike a single-brief worker, a chat's topic changes on every user message. Therefore, judged recall runs **at the start of each user turn** (using `{user_message, project, session_areas}` as `RecallTask`), before the turn's first model call.
- The judged excerpts and handles (`DecisionPointer` with `doc_pointers`, and `DocPointer`) for that turn are injected into the turn's context inside the quote fence (and recorded in the session journal as `memory.recall_judged` + `memoryReply`), never prepended to the user's visible `user` event in `ChatTrace`.
- The Ask chat agent can inspect the full decision row in Postgres by `decision_id`, follow `doc_pointers` or `DocPointer` handles (`read(path)` in a repo project, or the document-store port in a non-repo project), and cite exact `decision_id`, `who`, `decided_at`, and `source_ref` + `heading_path` in its answer.

### 3.4 Surfacing Conflicts Between a Recalled Decision/Document and the Agent's Instruction

A recalled decision or design document must **never silently override** the agent's given instruction (brief), and an agent must **never silently ignore** a binding decision to push a violating change:

1. **`memory_cannot_prompt` holds:** Recalled text is quoted data inside the fence (`System.lean`); it cannot start, steer, or stop work by itself.
2. **Judge-level conflict detection:** When judging a `charter` document or a decision record whose `status` is `accepted`/`decided`, if it appears to **contradict** the item's brief/instruction, `misleads` must not silently drop a binding rule—instead, a dedicated typed question (`conflicts_with_brief.<n> : noul`) surfaces a typed **`ConflictNotice`** in the context:
   ```
   ConflictNotice { brief_ref, source_kind (Decision | DesignDoc), decision_id?, status?, doc_ref?, excerpt_handle }
   ```
   The notice explicitly tells the agent: *"This authoritative record/document conflicts with your brief; do not silently obey either."*
3. **Agent behaviour on conflict:** If an agent encounters a conflict between its brief and an accepted/decided decision or charter (whether from `ConflictNotice`, from `BindingContextBundle`, or from reading a pointed document):
   - It **surfaces the conflict** via `finish(needs_clarification)` (or `finish(blocked, kind: contradiction)` when no safe default exists), citing the exact `decision_id` (and `doc_pointers` / `source_ref` + `heading_path`).
   - It never silently alters the brief's goal, and never silently bypasses a binding decision.

---

## 4. Keeping Decisions, Design Documents, and Learned Lessons Apart

Decision records, design documents, and learned lessons are **separate kinds of knowledge** with different sources of truth, different lifecycles, and different banks:

| Property | Decision Records (`decision_record`) | Design Documents (`design_doc`) | Learned Lessons (`learned_lesson`) |
|---|---|---|---|
| **Source of truth** | Shared Postgres database (audit trail, every project) | `git` (software project) or project document store (non-repo project) | Pool runs (`SessionFacts` -> `MemoryReflect` -> `MemoryPromote`) |
| **Bank / Scope** | `lung-decisions-<project>` (derived index, read-only to agents) | `lung-docs-<project>` (derived index, read-only to agents) | `lung-stage-*` -> `lung-domain-<project>` / `lung-class-<profile>` / identity |
| **Provenance** | `project`, `decision_id`, `who`, `decided_at`, `status`, `doc_pointers` | `project`, `source_ref` (`RepoRef` \| `StoreRef`), `heading_path`, `document_kind` | `run_id`, `EvidenceRef` (`Brief \| Outcome \| Gate \| ...`), `decays` |
| **Freshness** | `DecisionsChanged` inbox/DB event -> re-index; supersession demotes | `DocsChanged` / `StoreDocsChanged` event -> re-index; delete withdraws | `decays: Durable \| Until Date`, `revoked` list |
| **Authority** | **Authoritative** ruling for the project (unless `superseded` / `retired`) | **Authoritative** specification/charter/study prose at `source_ref` | **Advisory** experience; never overrides a decision or design doc |

### Detecting and Holding a Lesson That Contradicts a Decision or Design Document

A learned lesson must never silently contradict or undermine an accepted decision record or authoritative design document:

1. **Include `lung-decisions-<project>` and `lung-docs-<project>` in `known` during retain & review:** In `redesign.md` (§3.4 and §3.6), both `MemoryRoute` (per-note judge at run end) and `MemoryPromote` (the independent reviewer item) query `known` before accepting or promoting a lesson. That `known` query **must search `lung-decisions-<project>` and `lung-docs-<project>` alongside the target lesson bank**.
2. **Typed contradiction check (`contradicts`):** The reviewer's judge request asks `contradicts` (`noul`) against existing lessons, returned `decision_record` chunks (carrying `decision_id` and `status`), and returned `design_doc` chunks.
3. **Fail closed to `hold`:** By `MemoryPromote.verdict`, if `contradicts` is `yes` or `unsettled` against an accepted/decided decision record or authoritative design document (or an existing lesson), the machine **never promotes** the lesson. It emits:
   ```
   memory.held { key, target_bank, reason: "contradicts_decision", decision_id?, doc_ref? }
   ```
   and surfaces the hold to the owner in `decisions.v1` (`docs/studies/shared-ui/gateway.md`).
4. **Owner resolution:** The owner inspects the held lesson against the cited decision/document and either:
   - **Rejects the lesson** (the worker/reflector drew a wrong or obsolete conclusion), or
   - **Records a superseding decision in the database** (and updates any linked design document in the repo/store if needed), then re-reviews the lesson.

---

## 5. Slices: Smallest First, Real Loop Early, and What Each Slice Deletes

Numbering continues cleanly alongside `docs/studies/memory-integration/slices.md` and `redesign.md` (§8). Every slice is spec-first, behind configuration defaulting **OFF**, and adds nothing without deleting manual decision/doc-reading machinery at zero references.

| Slice | What lands | Real thing / Measurement | What it deletes (at zero references) |
|---|---|---|---|
| **D1** | `spec/LungSpec/KnowledgeIndex.lean` (unwired): `SourceRef` (`RepoRef` \| `StoreRef`), `DocKind`, `DocPointer`, `DecisionRecordMeta`, `DecisionPointer`, `BindingContextBundle`, `ConflictNotice`, section/record chunking spec, `indexMatchesSource` / `indexMatchesDecisions` invariants, and non-vacuity witnesses. | Pure spec + proofs (`lake build` green, zero warnings). | — |
| **D2** | **Decision-record indexer + database event handler** (`DecisionsChanged {project, decision_ids, version}`): imports existing `docs/decisions/*.md` as database decision records (keeping the markdown files as the design docs each record points to), indexes `lung-decisions-<project>` with `status` and `superseded_by` propagation, and verifies `indexMatchesDecisions`. | 100% manifest match between Postgres decisions table and `lung-decisions-<project>` with zero drift; superseded records demoted. | — |
| **D3** | **First slice (shadow): recall of the decision records of one project for one worker class.** Index the database decision records of one project (`lung`) into `lung-decisions-lung`; run judged recall (`memory.judge.mode = shadow`) for **one worker class (`engineer`)**. | **Offline/replay evaluation on labelled past items:** take past `lung` items whose outcomes or diffs depended on a decision (e.g. items blocked by Tier 1 / lander for violating a decision, or items citing a decision) and measure with `memory.recall_judged` + `memory.helped` whether judged recall surfaces the right `DecisionPointer`s (with their `doc_pointers`). | — |
| **D4** | **Live decision recall + claim-time `BindingContextBundle` + `ConflictNotice`** for `lung` `engineer` workers (owner-switched after D3's measurement). | Live `memory.recall_judged` precision and `firstTry` / `landed` comparison against control hosts (`docs/memory-rollout.md` §3). | Deletes manual "read first" decision pointers from `docs/worker-brief.md` and ad-hoc brief templates that paste decision summaries by hand. |
| **D5** | **Design-document indexer (`lung-docs-<project>`) + Ask chat integration:** `DocsChanged` (repository) and `StoreDocsChanged` (non-repo store) handlers, section chunker, `indexMatchesSource`; per-turn judged recall over both `lung-decisions-<project>` and `lung-docs-<project>` wired into `chat.v1` (`docs/chat-agents.md`, `gateway.md`). | 100% `indexMatchesSource` match; real multi-turn Ask chat citing `DecisionPointer`s (`decision_id`, `doc_pointers`) and `DocPointer`s (`source_ref`, `heading_path`) accurately, including for a non-repository project. | Deletes static `docs/*` paths from `LUNG_ORIENT_FILES` where the bundle/index covers them (keeping `AGENTS.md` at workspace root and session disposition files), and deletes manual "Read with:" / "go read `docs/...` first" preambles in chat disposition files. |
| **D6** | **Lesson-vs-decision contradiction hold + widen:** Add `lung-decisions-<project>` and `lung-docs-<project>` to `known` in `MemoryRoute` / `MemoryPromote` (`contradicts_decision` -> `memory.held`); widen across all projects (software and non-software, respecting `visibility` and `zdr`). | Zero unflagged lessons contradicting accepted decisions or design docs promoted; full dual-source corpus indexed and verified on every decision or doc change. | Deletes remaining manual doc-index tables / "read these N files before starting" instructions in `AGENTS.md` and `docs/memory-rollout.md` (keeping `AGENTS.md`'s own charter principles). |

---

## 6. What I Doubt or Did Not Check

1. **One-time import of `docs/decisions/*.md` into Postgres:** Existing `docs/decisions/*.md` headers vary in formatting (e.g. `0076` uses `Status: **proposed**` while `0001` uses `Status: accepted`, and most lack explicit `binds_areas` or `who` fields). The D2 import needs a strict parser (failing closed to `unclassified` for manual review on unknown shapes) checked against every existing `docs/decisions/*.md` file.
2. **`docs/studies/state-db/`:** Does not exist in this tree yet (`0080` notes it as queued), so exact Postgres table/column names for the decisions audit-trail table and non-repo document store bindings are left aligned with `0080` and `gateway.md` (`TypedStatePort`) rather than pinned to a landed DDL.
3. **Prospecta metadata filtering & `delete`/`withdraw` semantics:** `docs/memory-operations.md` notes that Prospecta currently only exposes `delete_bank` for `lung-scratch-*` and has no per-note `delete` on the wire (`slices.md` L1). Withdrawing a deleted design doc or demoting a superseded decision in D2/D5 either needs L1 (`delete_note` / `withdraw` on the service) or an active-manifest filter in lung until L1 lands.
4. **Non-repository project store ports:** No non-software project's document store implementation exists in `lung` yet; `StoreRef` and `StoreDocsChanged` define the port contract so non-repo projects work identically once a store adapter is bound.

---

## 7. Decisions Left to the Owner (Memory Is OFF Everywhere)

Nothing in this design turns memory on. Every activation below requires the owner's explicit word:

1. **Approve the corrected two-source design** (`design-docs-index.md`) alongside `0076-memory-is-judged-and-reflective.md`, `0080-state-lives-in-the-database.md`, and `docs/memory-rollout.md`.
2. **Choose the first project and worker class** for Slice D3 (proposed: `lung` project, `engineer` worker class, recalling database decision records from `lung-decisions-lung` in shadow).
3. **Approve the labelled benchmark set and precision bar** for D3 shadow evaluation before switching D4 to live recall.
4. **Decide the withdrawal/demotion mechanism** in D2/D5: wait for service-side `withdraw`/`delete_note` (L1), or filter against the active Postgres / `git` / store manifest in lung at recall time.
5. **Decide when to enable D5 (design-doc index + Ask chats)** and **D6 (contradiction hold + widening to all projects, software and non-software)**, and approve each deletion of manual decision/doc-reading instructions at zero references.
