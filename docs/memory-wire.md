# Shared memory wire — Lung · Prospecta · Beings

**R1 · review draft, not implementation or deployment authorization.** This file in `witt3rd/lung` is the single negotiation record. [Current revision](https://github.com/witt3rd/lung/blob/main/docs/memory-wire.md) · [history](https://github.com/witt3rd/lung/commits/main/docs/memory-wire.md) · [shared vectors](memory-wire-fixtures.json). The [Beings proposal](https://github.com/witt3rd/beings/blob/c60a64e/docs/handoffs/joint-lung-prospecta-reconciliation.md) and [Prospecta review](https://github.com/witt3rd/prospecta/blob/6795323/docs/continuing-agent-contracts.md) are historical inputs, not parallel specs. Lung source baseline `96e06749`; Lung captain's subsequent review is incorporated here, not attributed to that commit.

## Change and review here

Each steward fetches Lung main before work. Edit this file and the vectors together through Lung's normal landing gate. Record the section, prior revision, proposed change, counterexample and evidence here; resolve competing edits against fresh main. No relay through the owner, separate response documents or mirrored specifications. Pin the exact reviewed Git commit in implementation evidence. A material change reopens affected reviews. Only escalate unresolved product authority or policy choices to the owner.

| R1 review | Responsible reviewer | Evidence to land here | State |
|---|---|---|---|
| A · public decoder | Lung | Full envelope and tool-visible outcomes for each vector | Source traced; compiled comparison pending |
| B/C · authority and recall | Lung + Prospecta | Separate self-recall from access by others | [Private-history policy and negative control](#private-retrospection); live isolation open |
| D · durable delivery | Prospecta + Lung | Ratify lossless turn schema, equality, retention and ordered projection vectors | Open |
| E · consumer | Beings | Record J1–J4 observations and exact builds, no personal data | Pending |

Agreement on direction is not approval of every fixture. Record reviewer, reviewed SHA, result and residual objections by revising the table. Do not infer assent from silence. No implementation commissioned here.

## A · document wire

`POST /docs/put` uses `expected_rev`; `/retain` uses `expected_state`; neither defines round idempotency. Keep HTTP 200 for a document revision conflict. [Prospecta](https://github.com/witt3rd/prospecta/blob/6795323/spec/ProspectaSpec/FFI/DocWrite.lean#L44) supplies `status`, revision numbers and retention; [Documents](https://github.com/witt3rd/prospecta/blob/6795323/spec/ProspectaSpec/Engine/Documents.lean#L277) adds `outcome`. In [Lung MemoryWire](../spec/LungSpec/MemoryWire.lean), `normalizeNativeResponse` passes retention-bearing replies through. `decodeDocPut` validates retention and `readCostPico` before `decodeDocPutOutcome`. Absent or null cost is valid unknown, not zero; numeric JSON cost is malformed, decimal text is parsed. At the baseline the inner decoder misclassifies conflict as malformed. No second defect follows from omitted cost.

Exercise HTTP → normalization → full decoder → tool. Require typed written, conflict(expected,actual), denied and unavailable outcomes. Invalid envelope stays malformed. A stale writer sees both revisions and does not overwrite, infer success or blindly retry. Keep deployment retention policy independently enforced. Race two writers at revision 1; require exactly one revision 2 and no revision 3.

## B/C · authority and recall

The application establishes identity and access to its resources outside model control. Enforce those permissions at the resource, including direct calls. A service credential, bank name or quoted speaker does not establish entitlement. Respect withdrawal of delegated access, including on replay; do not fall back after refusal. Read access does not imply write access. The R1 universal grant envelope and private epoch token proposal at `a3685f21` are withdrawn. This does not retire any consumer's actual institutional access obligations.

### Private retrospection

**Owner correction to R1 B/C.** The same Being may privately remember all its experiences, including founding history and confidences, regardless of who is speaking. Preserve provenance and confidences. The Being decides what to say. Observe actual recipient-visible disclosures, including shared derivatives; discretion is nondeterministic. No automatic disclosure judge or gate. A conversation partner does not thereby acquire access to private context, transcripts or the store. A legacy `shared` label does not authorize publication, external inference, training, reclassification or backfill. See the [synthetic distinctions](memory-wire-fixtures.json); these are not deployment results.

**Narrow implementation evidence.** Prospecta [`c818eedd`](https://github.com/witt3rd/prospecta/commit/c818eedd5e5a7cc84fbf14263df9fc94bfa6b796) requires recorded shared scope on the parent and matched chunk before ordinary ranking and on all chunks for whole-document reads. On disposable PG16, the ungranted `767abe9` baseline exposed four of four restricted markers on search, expansion, cited answers and exact reads, also at ranking and synthesis. The candidate exposed zero of four and kept four of four shared controls, before and after restart. Repeated from clean source on a second host. This is not an authorized private read, a decision about ambiguous legacy labels, or proof of deployed enforcement. No change to D or E.

## D · completed rounds, not compaction

Lung journals each completed round pending `POST /rounds/put`. Prospecta reserves `(bank_id, agent_id, session_id, round_seq)`; digest is not a key. R1 proposes zero-based half-open turn ranges and SHA-256 lowercase hex over RFC 8785 UTF-8 `{raw_turns,turn_range}` before truncation. Preserve ordered turns and evidence; reject ambiguous or lossy input. The fixture is a minimal serialization example, not a full turn schema. Bind range, digest version and digest, visibility, scope ID, ACL principals, audience, provenance and source pointers. Proposed equality: unique principal set independent of order, ordered provenance and pointers; explicit empty collections differ from omission, no default sharing. Ratify optional field treatment and full tool-output vectors before coding.

Authorize before revealing an existing slot. Commit receipt and required searchable projection atomically; a failed projection rolls back both. Replay never duplicates. Concurrent identical submissions yield one creation. Keep `/epochs/put` compatible for legacy callers. Prospecta groups by logical source order, not arrival; preserve gaps, audience, all effective restrictions, escape pointers and independent withdrawal. No fixed sender chunk size. Receipt retention after withdrawal remains open: no replay may resurrect withdrawn evidence or reveal a protected slot. Decide minimal tombstone and permitted retention before enabling replay.

Only authenticated matching `accepted` or `already_accepted` receipts advance Lung's `archived_through_round`, the greatest contiguous confirmed prefix. Prove no advance over a hole. Conflict preserves pending evidence for review; denied reveals no prior slot; unavailable, lost reply and malformed receipt never advance. Reconcile uncertain commits using the same slot and binding.

## E · acceptance boundary

Lung proposes J1 shared continuity and writer refusal, J2 private recall, direct isolation and observed discretion, J3 correction and J4 interruption/restart with compiled Lung and Prospecta on disposable PG16. Record installed binary provenance and wire capture separately. Keep the deployment hold, migration restrictions and scheduling freeze intact. No live material. No acceptance claim from source inspection or fixture syntax checks.
