# Publish a software project's mandate

Use the application's own authorized control plane. This is the existing data contract, not a command that grants access. A framework upgrade installs guidance; it does not publish the product. Never copy another project's IDs, grants, private evidence or credentials.

## Prepare without changing the database

- Pin the reviewed source: `git rev-parse REV^{commit} REV:MISSION.md REV:USER_STORIES.md` (replace REV). Read those blobs, not a dirty checkout. Keep the previous published revision and the approved change in view. Resolve differences with the editorial owner; do not infer verdicts from prose or commits.
- For a fresh application, first provision its project and root scope per [application setup](../../lung-new-cloud-app/SKILL.md). For an existing one, verify project, tenant, database and the unique active project scope. Use existing IDs. Do not reinitialize. Without appropriate ports or privileges, give the authorized operator the proposed diff and stop.
- With read authority inventory `lung.projects`, `lung.scopes`, `lung.goals`, goal measurements, initiatives, items, asks and the current mandate for this project. Compare by UUID and stable ID. Identify historical references, active claims, overlapping work, missing evidence and affected consumers. Do not overwrite a real operating metric with a scorecard label.

## Map the approved records

`lung.projects.problem_statement` and the project scope's `metadata.problem_statement` carry the same mission. One `lung.goals` row per objective carries project ID, goal UUID, stable slug, title, priority and horizon. For an unmetered objective use the KR reference in `metric` and SQL NULL in `target`, not a sentence and a fictitious 1. For a live scalar use its actual metric key and approved target. `lung.metric_definitions`, `lung.metric_readings` and numeric `lung.key_results` are for real instrumentation, not copies of the narrative results.

Set `lung.scopes.metadata.mandate` on the project scope. The following is a synthetic shape, not seed data. Replace the placeholders and line locators with verified values. Key `goals` by the actual goal UUID, not the slug.

```json
{
  "revision": "<commit>", "mission_blob": "<mission blob>", "stories_blob": "<stories blob>",
  "goals": {
    "<goal UUID>": {
      "slug": "O1", "title": "Reliable orders", "objective": "Buyers can confirm a single order", "line": 12,
      "results": [{"id":"KR1.1","line":14,"label":"Retry safely","target":"A retry returns the original order without another charge","kpi":"Duplicate charges per retried order","baseline":"Unmeasured","metric_key":"<project-specific key>","current":null,"evaluated_at":null}],
      "epics": [{"id":"E1","line":16,"title":"Checkout","scope":"Sandbox only","results":["KR1.1"],"history":[],
        "stories":[{"id":"S01","line":19,"verdict_line":19,"story":"As a buyer I can resume checkout after disconnection.","done_when":"Lose the confirmation, retry, and reconcile one order and one charge with the recipient.","verdict":"Unverified","evidence":"No recipient observation yet","qualification":"No live charges authorized"}]
      }]
    }
  }
}
```

`history` entries take `{"initiative_id":"<UUID>","slug":"<existing slug>"}`. They link work, not acceptance. Preserve original parentage. Do not create a proposed initiative per epic. Keep cross-cutting engineering obligations linked to the journeys they support, not a competing queue.

## Native publication for an existing project

Use the matching `lung-queue` binary and a trusted operator checkout at the reviewed commit (PostgreSQL 16+, canonical project scope ID). Confirm the project UUID and repository independently. The approved mission must already agree on the project and scope. Provision or reconcile the goals separately. The command changes only the scope's mandate, its prior snapshots in `metadata.mandate_history` and `updated_at`. No grant, enrollment, migration or dispatch is implicit.

```sh
# card.json is the mandate above, not a wrapper or a Markdown file.
umask 077
lung-queue mandate preview "$project_id" card.json > plan.json
# Inspect BOTH expected and candidate in the private plan. Obtain approval
# for these exact bytes, checkout, database and project before continuing.
lung-queue mandate publish "$project_id" plan.json
lung-queue mandate verify  "$project_id" plan.json
```

Preview and verify are read-only. The mutation requires effective membership in the scope table's owning role, in addition to normal privileges. Use only an existing approved operator connection; never grant ownership to a worker. This narrows the CLI; it neither changes direct SQL permissions nor authenticates an editorial decision. Keep the reviewed plan private and immutable. A preview is neither a signature nor a grant.

All three operations bind to `HEAD`, `HEAD:MISSION.md` and `HEAD:USER_STORIES.md`, not uncommitted edits. The command checks the declared IDs, required fields and links against the active non-archived goals and project initiatives. An authorized reviewer must still verify source lines, meaning, preservation of obligations, evidence, and the intended recipient. A matching revision alone cannot establish those facts.

Publish compares the expected project, mission, goal identities and titles, initiative bindings, prior mandate and history generation in a serializable update. It verifies the resulting state on a fresh connection. Already-current state is success without a write. A receipt describes observed state, not who caused it. On a missing acknowledgment, run verify against the same plan and checkout before any retry. On disagreement inspect the recipient, preview again and obtain fresh approval. A source change or intervening publication can invalidate an old plan, even after a successful delivery. Do not store secrets or private source material in the mandate or its history.

## Publication review checklist

1. Review the exact diff including removals, changed criteria and counts. Reject stale revisions, duplicate IDs, unresolved result links, foreign goals or initiatives, missing source locations, and unsupported verdicts. Archive obsolete goals only after mapping obligations and checking dependents. `horizon='archived'` alone does not hide them from every reader. Keep measurements and prior evidence. Do not close asks or modify assignments as a side effect.
2. Rehearse against an isolated recipient first. Use the native operation for the mandate. Changes to mission or objective rows require their own authorized transaction and concurrency checks. Do not grant additional privileges or change a schema to force publication.
3. Read back from a fresh connection. Compare mission, source hashes, IDs, criteria, verdicts, evidence, history and counts to the approved projection. Check `goal.v1` by goal UUID and the steward's project goal input where installed. Missing scope access is not an empty product. Report which readers were actually exercised. On unknown commit outcome reconcile before retry. Restore a previous reviewed projection only against the expected current state with separate authority.

## Record and inspect independent assessments

For an independent assessment, attach `assessment` to the story before preview. Copy `story`, `done_when`, `verdict`, `evidence` and `qualification` exactly from the assessed story. Add `project_id`, `goal_id` (UUIDs), `epic_id`, `scope` (the epic's exact scope) and `story_id`. Include the following fields, replacing every illustrative value with the assessor's own account:

```json
{
  "producer": "maker-identity", "assessor": "reviewer-identity",
  "independence_basis": "Separate observer checked recipient records, not the producer's logs",
  "product_revision": "<full Git commit of the product exercised>",
  "assessed_at": "2027-01-01T00:00:00Z", "evidence_ref": "sandbox:orders:case-1",
  "observation": "One order and one charge after retry",
  "control": "Dropped confirmation after recipient commit; retry found the original order",
  "result": "passed"
}
```

Use `passed`, `failed` or `unknown` for the scoped observation. A declared `Satisfied` assessment requires `passed`; a passing observation does not imply that the whole story is satisfied. Preserve adverse results, limits and corrections. Use stable canonical principal IDs. The publisher must authenticate the assessor, check actual independence, dates, source, tested build, positive and adverse observations, and confirm access to the cited evidence. Lung checks distinct identifiers and record consistency, **not** identity, truth, chronology, or whether a product commit is deployed. Do not copy sensitive material into the scorecard.

```sh
lung-queue mandate history "$project_id" S01
```

Read `publications` in generation order, ending at `current_generation`. Each entry pins the publishing source; the assessed `product_revision` can differ. `record: null` means absent in that snapshot. `unattributed` means no structured assessment, even if the recorded verdict says Satisfied. Never invent an assessor from Git authorship or a landing. `declared` means publisher testimony, not independently authenticated proof. Repeated records are not additional reviews. This is retained publication history, not a complete audit of edits before publication, direct database changes or earlier versions that were never captured. Publish a new reviewed account for a regression; do not rewrite the old one.

## Trace current work without changing acceptance

When commissioning against a published story, include its exact `story_id` in the initiative's deliverable checklist entry alongside the entry's own `id` and `done_when`. Keep the assignment's `deliverable_id` equal to that entry's `id`, not necessarily the story ID. Include the initiative UUID and slug in the epic's reviewed `history`. Verify the stored checklist and criterion revision; do not edit a historical criterion just to manufacture a link.

```sh
lung-queue mandate trace "$project_id" story S01
lung-queue mandate trace "$project_id" item "$item_uuid"
lung-queue mandate trace "$project_id" commit "$full_landed_commit"
```

Use an operator connection with authorized read access to the project, scope, work, marks, lineage, pool archive and outcomes. The command reads the **published** mandate, not your checkout. Check the revision, story evidence and qualifications. Both directions require the current objective, epic history and a unique checklist entry. `explicit` means the current checklist names the story. `same_id_only` is a lead for older checklists without `story_id`, never proof of intent. Neither establishes that the story was the same at dispatch.

`attempts` reports matching archived pool outcomes (including failures), not all possible activity. It requires exact assignment, project, goal, initiative, current criterion revision and text, and matching message generation. Cost fields are reported observations, not settlement. Reverse commit lookup uses the full landing reported by an attempt, not a short SHA or independent Git verification. `marks` are current deliverable checks; `lineage` reports recorded task relationships separately. Do not infer a recovery from a later similar change. A story with no visible matches has `work: []`; an unmatched reverse lookup refuses. Check for stale criteria, missing links, access limits or out-of-band deliveries before deciding what remains. Never treat these as automatic grounds to repeat work.

## Hand off only an authorized gap

For example, first obtain the missing sandbox observation for S01. If a second charge occurs, preserve that failure. Only then consider a correction. Bind authorized work to the goal, story, exact deliverable and current criterion revision. `lung.initiatives`, `lung.items`, `lung.work_deliverables` and `lung.deliverable_marks` track execution. Require independent recipient evidence before revising the story. A successful correction does not erase the failed attempt or establish a production KPI.
