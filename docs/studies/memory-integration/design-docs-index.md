# Indexing Design Documents in the Repository for Automatic Recall

Status: design study (documents only; 2026-11-22). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document. The memory subsystem is **OFF everywhere**; enabling any part of it is the owner's decision (section 7).

Read with: `AGENTS.md`, `docs/decisions/0073-lung-memory-via-prospecta.md`, `docs/decisions/0076-memory-is-judged-and-reflective.md`, `docs/memory-rollout.md`, `docs/studies/memory-integration/README.md`, `docs/studies/memory-integration/redesign.md`, `docs/studies/memory-integration/slices.md`, `docs/studies/shared-ui/gateway.md`, `docs/chat-agents.md`, `docs/instructions.md`, `scripts/generated-paths.txt`.

## 0. The Owner's Ruling (2026-11-22)

1. **Design documents stay in the repository.** Decision records, specification prose, theory, design studies, and charter documents (`AGENTS.md`) remain authored markdown in `git`, versioned alongside the code they govern.
2. **They are indexed by memory.** A derived, rebuildable index makes them available by **automatic, judged recall** to every agent (workers at claim time and during work) and to the **Ask chats** of the user interface (`docs/studies/shared-ui/gateway.md`, `docs/chat-agents.md`).
3. **Same rules as the rest of lung.** Code decides; a decision model judges; no heuristics, regexes, or similarity thresholds stand in for understanding; no caps of our own (`docs/limits.md`); generic over any project (paths, kinds, and areas are data, never hardcoded to lung).

---

## 1. What Is Indexed, How It Is Chunked, Metadata, and the Pointer

### 1.1 What Is Indexed (and What Is Excluded)

Which files belong in the index is **project data** (an index manifest in the project's config/charter, e.g. include/exclude globs and kind mappings), never hardcoded to one repository. For a repository structured like `lung`, the authored design corpus is:

| Document kind (`DocKind`) | Typical paths (data) | Authority |
|---|---|---|
| `charter` | `AGENTS.md`, nested `**/AGENTS.md`, `docs/worker-brief.md`, `docs/instructions.md` | Binding rules for agents working in that scope |
| `decision` | `docs/decisions/*.md` | Accepted/decided architectural and process rulings |
| `spec_prose` | `docs/*.md` (e.g. `limits.md`, `trust-boundary.md`, `memory-operations.md`, `chat-agents.md`, `memory-rollout.md`) | Authoritative operational and design prose |
| `theory` | `docs/theory/*.md` | Conceptual models and formal framings |
| `study` | `docs/studies/**/*.md` | Design studies, audits, gap analyses, rollout plans |

**Excluded (never indexed):**
- **Generated files**, as declared by `scripts/generated-paths.txt` (or the project's equivalent): `docs/proof-ledger.md`, gate baselines (`scripts/*-baseline.txt`), `scripts/tests-map.txt`, generated Lean registries (`spec/LungSpec.lean`, `impl/Lung/Registry.lean`), and generated UI/vector artefacts (`types.generated.ts`, `vectors.generated.json`).
- **Source code and build/runtime artefacts**: `.lean`, `.c`, `.py`, `.sh`, `.sql`, `.json` charters/backlog items (structured data queried directly by `TypedState` / `QueueDB`, not prose design docs).
- **Binary / rendered artefacts**: `.pdf`, `.pptx`, `.svg`, `.png`.
- **Non-authored scratch/smoke logs**: e.g. `docs/runs/`, `docs/fleet-smoke/`, `docs/queue-seed/` (unless a project's manifest explicitly opts a directory in).

### 1.2 Chunking: By Section, With the Heading Path

Documents are chunked **by markdown section**, never by fixed byte/token windows or arbitrary character offsets:

1. **Heading path:** Every chunk carries its full `heading_path` from the document title down to the section's own heading, e.g. `["# 0076: Memory is judged and reflective", "## Decisions", "### 1. Recall is judged"]`.
2. **Section boundary:** A chunk contains the prose, lists, tables, and fenced code blocks belonging to that heading up to the next heading of equal or higher level (preamble before the first H2 becomes its own header/overview chunk).
3. **Oversized sections:** If a single section exceeds the embedding model's input window (a property of the model route, never a number of ours), it is split at **paragraph boundaries** while preserving the exact same `heading_path` and adding a `(part i of n)` ordinal. A section is never truncated or cut mid-sentence.

### 1.3 Metadata Each Chunk Carries

Every indexed chunk carries a closed, typed metadata record (`DocChunkMeta`):

| Field | Type / Values | Source |
|---|---|---|
| `project` | `String` (project id) | Project index config |
| `path` | `String` (repo-relative path) | `git` tree |
| `commit` | `String` (40-char git SHA) | The `main` commit indexed |
| `document_kind` | `charter \| decision \| spec_prose \| theory \| study` | Project manifest rule |
| `heading_path` | `List String` | Markdown AST / heading parser |
| `part` | `Option (Nat × Nat)` | Present only if a large section was split across embedding windows |
| `areas` | `List String` (e.g. `spec`, `impl`, `substrate`, `pool`, `telemetry`, `memory`, `ui`, `gates`) | Declared in document frontmatter/header or mapped from path/project area table (data) |
| `visibility` | `public \| private \| confidential` | Inherited from project `visibility` (study slice S11) |
| `decision` | `Option DecisionMeta` (present iff `document_kind = decision`) | Parsed from the decision's structured header |

Where `DecisionMeta` holds:
- `number : String` (e.g. `"0073"`, `"0076"`)
- `status : proposed | decided | accepted | superseded | retired` (closed enum; unknown status fails closed as `unclassified` and is surfaced)
- `supersedes : List String` (decision numbers/paths this decision replaces)
- `superseded_by : List String` (decision numbers/paths that replace this decision)

### 1.4 The Pointer Returned (Never a Copy That Can Drift)

Consistent with `docs/decisions/0002-context-economy.md` (bounded admission, full content out of line) and `docs/decisions/0028-agent-identity-and-memory.md` ("reads are pointers"):

- **What recall returns:** A bounded **excerpt** of the matching section plus a **path-and-commit handle**:
  ```
  DocPointer { project, path, commit, heading_path, line_start, line_end, document_kind, decision_status?, superseded_by? }
  ```
- **What enters the context:** Inside the unforgeable quote fence (`MemoryWire.render`), the model sees the citation header (`bank=lung-docs-<project> path=<path> commit=<sha> section=<heading_path> kind=<kind> [status=<status>] [superseded_by=<list>]`) and the bounded excerpt.
- **How the full document is read:** An agent or Ask chat that needs the full text uses its file-reading tool on `path` (or `git show <commit>:<path>` if the local working tree is at a different commit) rather than relying on a cached copy in memory. Memory never holds a second authoritative copy that can drift from `git`.

---

## 2. Freshness: Derived, Rebuildable, Landing-Triggered

### 2.1 Derived Index, Never State of Record

The document index (e.g. bank `lung-docs-<project>` in Prospecta) is **strictly derived** from the repository's `git` history. It is **not** state of record: it may be dropped in full and rebuilt deterministically from `git` at any commit `C` without losing any information.

### 2.2 Landing as an Inbox Message (No Timer, No Scan Loop)

Per `docs/studies/shared-ui/gateway.md` invariant 1 ("Every action is an inbox message or typed event"):

1. **Trigger:** When `land-direct` (or `vbm-land`) fast-forwards `main` from `prev_commit` to `new_commit`, it emits a typed inbox message (or event) to the indexer profile:
   ```
   DocsChanged { project, prev_commit, new_commit, changed_paths }
   ```
   There is **no polling timer** and **no background filesystem scan loop**.
2. **Exact incremental update:** The indexer computes the intersection of `changed_paths` (from `git diff-tree --name-status prev_commit new_commit`) with the project's indexable-document rules:
   - **Added / Modified:** Re-chunk only those files at `new_commit`, recompute `DecisionMeta` (and update `superseded_by` backlinks if a newly landed decision declares `supersedes`), and upsert the new chunks keyed by `(project, path, new_commit, heading_path, part)` while retiring the prior commit's chunks for `path`.
   - **Deleted / Renamed away from indexable set:** Immediately **withdraw** all chunks for `path` (mark `withdrawn = true` / remove from active retrieval). A deleted file is never returned as current.

### 2.3 Handling Superseded and Outdated Decisions

- **Metadata propagation:** When decision `B` lands with `supersedes: [A]`, the indexer updates `A`'s chunk metadata to `status = superseded`, `superseded_by = [B]`.
- **Retrieval & recall preference:**
  - Active recall filters out `withdrawn` chunks unconditionally.
  - When a `decision` chunk is `superseded` or `retired`, it is **demoted** (or excluded unless the query/task explicitly asks about history or the superseding decision itself is also returned).
  - If a superseded decision is ever included in a recall result (for instance, because an item mentions its number), the citation header **explicitly states `status=superseded superseded_by=<B>`**, and the recall judge is given both `A` (with its `superseded_by` field) and `B` so the judge sees `A` is no longer current.

### 2.4 Verification Against the Repository

Because the index is derived, correctness against `main` is verified deterministically in code (no prose check):

1. Compute the expected manifest from `git ls-tree -r <main_commit>` filtered by the project's indexable rules: a sorted list of `(path, blob_sha256)`.
2. Query the index's stored manifest for `(project, active = true)`: `(path, indexed_commit, content_sha256, chunk_count)`.
3. **Match invariant (`indexMatchesRepo`):**
   - Every active path in the index is in the `git` manifest with identical `content_sha256` and `indexed_commit == main_commit` (or the latest commit that touched `path` is consistent with `main_commit`).
   - Zero active chunks exist for paths absent from the `git` manifest (no lingering deleted or generated files).
4. Any mismatch (e.g. a dropped landing message or interrupted batch) emits a typed `DocsIndexDrift` event and triggers a targeted re-index of the differing paths (or a full `rebuild_from_git(project, main_commit)` if the gap is large).

---

## 3. Recall: Judged, Typed Claim-Time Bundle, Ask Chats, and Conflict Surfacing

### 3.1 Judged Recall (No Thresholds, No Keyword Matching)

Repository document recall uses the **same judged-recall architecture** specified in `docs/decisions/0076-memory-is-judged-and-reflective.md` and `docs/studies/memory-integration/redesign.md` (§2):

1. **Typed task:** `MemoryRecallJudge.taskOf` builds the query from `{brief, project, class, areas}` (or `{user_message, project, areas}` for an Ask chat).
2. **Candidate retrieval:** The index/provider returns candidate document chunks for `lung-docs-<project>`. Retrieval ranking is only candidate generation—never the decision.
3. **Decision model judgment:** One Judge-port request asks two independent `noul` questions per candidate (`useful.<n>` and `misleads.<n>`). The state includes the candidate's `document_kind`, `status`, `supersedes`/`superseded_by`, `areas`, `heading_path`, and excerpt.
4. **Truth table in `spec/`:** Inject iff `useful` is `yes` AND `misleads` is `no` (and `status` is not `withdrawn`). Any failed, unsettled, or undecodable answer skips the candidate. Empty injected set injects nothing.
5. **Typed record:** Every judged recall writes `memory.recall_judged` with candidate handles, judge answers, thresholds, and injected indices.

### 3.2 What an Agent Receives at Claim Time

At claim/start time, a worker receives two complementary things—neither is raw, unjudged prose:

1. **A typed `BindingDocsBundle`** computed deterministically from the item's `project` and `areas` (plus the repo's `AGENTS.md` hierarchy already loaded by `Lung.Instructions`):
   ```
   BindingDocsBundle {
     project : String,
     commit  : String,
     areas   : List String,
     binding_decisions : List DocPointer,  -- accepted/decided decisions whose `areas` intersect the item's areas
     charter_pointers  : List DocPointer   -- relevant charter docs (e.g. `docs/limits.md`, `docs/worker-brief.md`)
   }
   ```
   This guarantees that hard constraints governing the item's area (e.g. "no caps of our own", "spec first") are present by typed area membership, even if a semantic search query would not have surfaced them.
2. **Task-specific judged recall** (before the first model call): `MemoryRecallJudge` runs over the candidate chunks returned for the item's `brief`, injecting only the excerpts the judge marks `useful = yes, misleads = no`, rendered inside the unforgeable quote fence with their `path` and `commit` handles.

### 3.3 What an Ask Chat Receives

An Ask chat (`docs/studies/shared-ui/gateway.md` §3, `docs/chat-agents.md`) is an ordinary lung session (`LUNG_SESSION=1`, read-only working copy at `commit`):

- Unlike a single-brief worker, a chat's topic changes on every user message. Therefore, judged recall runs **at the start of each user turn** (using `{user_message, project, session_areas}` as `RecallTask`), before the turn's first model call.
- The judged excerpts and `DocPointer` handles for that turn are injected into the turn's context inside the quote fence (and recorded in the session journal as `memory.recall_judged` + `memoryReply`), never prepended to the user's visible `user` event in `ChatTrace`.
- Because the chat's working copy is read-only at `commit`, the Ask chat agent can immediately `read(path)` to inspect the full section or surrounding decision when a pointer is relevant, and cite exact `path` + `heading_path` + `commit` in its answer to the user.

### 3.4 Surfacing Conflicts Between a Recalled Document and the Agent's Instruction

A recalled document must **never silently override** the agent's given instruction (brief), and an agent must **never silently ignore** a binding decision to push a violating change:

1. **`memory_cannot_prompt` holds:** Recalled text is quoted data inside the fence (`System.lean`); it cannot start, steer, or stop work by itself.
2. **Judge-level conflict detection:** When judging a `charter` or `decision` chunk whose `status` is `accepted`/`decided`, if the chunk appears to **contradict** the item's brief/instruction, `misleads` must not silently drop a binding rule—instead, a dedicated typed question (`conflicts_with_brief.<n> : noul`) or conflict flag surfaces a typed **`ConflictNotice`** in the context:
   ```
   ConflictNotice { brief_ref, doc_path, doc_commit, decision_number, status, excerpt_handle }
   ```
   The notice explicitly tells the agent: *"This authoritative document conflicts with your brief; do not silently obey either."*
3. **Agent behaviour on conflict:** If an agent encounters a conflict between its brief and an accepted/decided charter or decision (whether from `ConflictNotice` or from reading a pointed file):
   - It **surfaces the conflict** via `finish(needs_clarification)` (or `finish(blocked, kind: contradiction)` when no safe default exists), citing the exact `path`, `commit`, `heading_path`, and `decision_number`.
   - It never silently alters the brief's goal, and never silently bypasses a binding decision.

---

## 4. Keeping the Two Kinds of Knowledge Apart

Repository documents and learned lessons are **separate kinds of knowledge** with different sources of truth, different lifecycles, and different banks:

| Property | Repository Documents (`repo_doc`) | Learned Lessons (`learned_lesson`) |
|---|---|---|
| **Source of truth** | `git` (authored markdown, versioned with code) | Pool runs (`SessionFacts` -> `MemoryReflect` -> `MemoryPromote`) |
| **Bank / Scope** | `lung-docs-<project>` (derived index, read-only to agents) | `lung-stage-*` -> `lung-domain-<project>` / `lung-class-<profile>` / identity |
| **Provenance** | `project`, `path`, `commit`, `heading_path`, `decision.status` | `run_id`, `EvidenceRef` (`Brief \| Outcome \| Gate \| ...`), `decays` |
| **Freshness** | Landing inbox message -> re-index changed paths; delete withdraws | `decays: Durable \| Until Date`, `revoked` list |
| **Authority** | **Authoritative** for the project at `commit` (unless `superseded`) | **Advisory** experience; never overrides a repo doc |

### Detecting and Holding a Lesson That Contradicts a Decision

A learned lesson must never silently contradict or undermine an accepted repository decision:

1. **Include `lung-docs-<project>` in `known` during retain & review:** In `redesign.md` (§3.4 and §3.6), both `MemoryRoute` (per-note judge at run end) and `MemoryPromote` (the independent reviewer item) query `known` before accepting or promoting a lesson. That `known` query **must search `lung-docs-<project>` alongside the target lesson bank**.
2. **Typed contradiction check (`contradicts`):** The reviewer's judge request asks `contradicts` (`noul`) against both existing lessons and the returned `repo_doc` chunks (carrying their `decision.number` and `status`).
3. **Fail closed to `hold`:** By `MemoryPromote.verdict`, if `contradicts` is `yes` or `unsettled` against an accepted/decided repository document (or an existing lesson), the machine **never promotes** the lesson. It emits:
   ```
   memory.held { key, target_bank, reason: "contradicts_decision", doc_path, doc_commit, decision_number }
   ```
   and surfaces the hold to the owner in `decisions.v1` (`docs/studies/shared-ui/gateway.md`).
4. **Owner resolution:** The owner inspects the held lesson against the cited decision and either:
   - **Rejects the lesson** (the worker/reflector drew a wrong or obsolete conclusion), or
   - **Updates the repository** (lands a new decision superseding the old one, if the codebase genuinely moved on and the doc was stale), then re-reviews the lesson.

---

## 5. Slices: Smallest First, Real Loop Early, and What Each Slice Deletes

Numbering continues cleanly alongside `docs/studies/memory-integration/slices.md` and `redesign.md` (§8). Every slice is spec-first, behind flags defaulting **OFF**, and adds nothing without deleting manual doc-reading machinery at zero references.

| Slice | What lands | Real thing / Measurement | What it deletes (at zero references) |
|---|---|---|---|
| **D1** | `spec/LungSpec/DocIndex.lean` (unwired): `DocKind`, `DecisionMeta`, `DocPointer`, `BindingDocsBundle`, `ConflictNotice`, section-chunking spec, `indexMatchesRepo` invariant, and non-vacuity witnesses. | Pure spec + proofs (`lake build` green, zero warnings). | — |
| **D2** | Derived indexer + landing inbox handler (`DocsChanged {project, prev_commit, new_commit, changed_paths}`): markdown section chunker, decision header parser, `lung-docs-<project>` upsert/withdraw, `rebuild` and `verify` (`indexMatchesRepo`). | Can index `lung` at `main` and verify 100% manifest match with zero drift. | — |
| **D3** | **First real loop (shadow):** Index **only `docs/decisions/*.md` and `AGENTS.md` of one project (`lung`)**; run judged recall (`memory.judge.mode = shadow`) for **one worker class (`engineer`)**. | **Offline/replay evaluation on labelled past items:** take past `lung` items whose outcomes or diffs depended on a decision (e.g. items blocked by Tier 1 / lander for violating a decision, or items citing a decision) and measure with `memory.recall_judged` + `memory.helped` whether judged recall surfaces the decisions the item needed. | — |
| **D4** | **Live judged recall + claim-time `BindingDocsBundle` + `ConflictNotice`** for `lung` `engineer` workers (owner-switched after D3's measurement). | Live `memory.recall_judged` precision and `firstTry` / `landed` comparison against control hosts (`docs/memory-rollout.md` §3). | Deletes manual "read first" doc pointers from `docs/worker-brief.md` and ad-hoc brief templates that paste decision summaries by hand; removes static `docs/*` paths from `LUNG_ORIENT_FILES` where the bundle covers them (keeping `AGENTS.md` at workspace root and session disposition files). |
| **D5** | **Ask chat integration:** Per-turn judged recall over `lung-docs-<project>` wired into the chat session profile (`docs/chat-agents.md`, `gateway.md` `chat.v1`). | Real multi-turn Ask chat conversation citing `DocPointer`s (`path`, `commit`, `heading_path`) accurately. | Deletes manual "Read with:" / "go read `docs/...` first" preambles in chat disposition files (`LUNG_ORIENT_FILES=<disposition>.md`). |
| **D6** | **Lesson-vs-decision contradiction hold + widen:** Add `lung-docs-<project>` to `known` in `MemoryRoute` / `MemoryPromote` (`contradicts_decision` -> `memory.held`); widen index manifest to `docs/studies/`, `docs/theory/`, `docs/*.md`, and additional projects (respecting `visibility` and `zdr`). | Zero unflagged lessons contradicting accepted decisions promoted; full corpus indexed and verified on every landing. | Deletes remaining manual doc-index tables / "read these N files before starting" instructions in `AGENTS.md` and `docs/memory-rollout.md` (keeping `AGENTS.md`'s own charter principles). |

---

## 6. What I Doubt or Did Not Check

1. **Decision header uniformity:** I assumed `docs/decisions/*.md` headers consistently carry `Status:` and `Supersedes:` in a parseable form; `docs/decisions/0076` uses `Status: **proposed**` while `0001` uses `Status: accepted`. A small strict header grammar (failing closed to `unclassified` on unknown shapes) should be checked against all existing `docs/decisions/*.md` files in D2 before assuming uniform parsing.
2. **`docs/studies/state-db/`:** Named in the task prompt as "(if landed)"; it does not exist in this tree, so any `TypedState` table names for `DocsIndexManifest` or `ConflictNotice` are left aligned with `docs/studies/shared-ui/gateway.md` (`TypedStatePort`) and not pinned to a state-db schema.
3. **Prospecta metadata filtering & `delete`/`withdraw` semantics:** `docs/memory-operations.md` notes that Prospecta currently only exposes `delete_bank` for `lung-scratch-*` and has no per-note `delete` on the wire (`slices.md` L1). Withdrawing a deleted repo doc in D2 either needs L1 (`delete_note` / `withdraw` by `(path, commit)` on the service) or a derived-bank swap/active-manifest filter in lung until L1 lands.
4. **Whether `docs/decisions/*.md` `areas` metadata exists today:** Existing decision files do not carry an explicit `areas:` field; D1/D2 must either require an `Areas:` header line (added incrementally) or map paths/files via a project-level area map in data.

---

## 7. Decisions Left to the Owner (Memory Is OFF Everywhere)

Nothing in this design turns memory on. Every activation below requires the owner's explicit word:

1. **Approve the design** (`design-docs-index.md`) and its placement alongside `0076-memory-is-judged-and-reflective.md` and `docs/memory-rollout.md`.
2. **Choose the first project and worker class** for Slice D3 (proposed: `lung` project, `engineer` worker class, indexing `docs/decisions/*.md` + `AGENTS.md` only).
3. **Approve the labelled benchmark set and precision bar** for D3 shadow evaluation before switching D4 to live recall.
4. **Decide the withdrawal mechanism** for deleted/updated repo docs in D2: wait for service-side `withdraw`/`delete_note` (L1), or filter against the active `git` manifest in lung at recall time.
5. **Decide when to enable D5 (Ask chats)** and **D6 (contradiction hold + widening to studies/theory and other projects)**, and approve each deletion of manual doc-reading instructions at zero references.
