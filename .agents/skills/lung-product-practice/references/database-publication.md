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

## Hand off only an authorized gap

For example, first obtain the missing sandbox observation for S01. If a second charge occurs, preserve that failure. Only then consider a correction. Bind authorized work to the goal, story, exact deliverable and current criterion revision. `lung.initiatives`, `lung.items`, `lung.work_deliverables` and `lung.deliverable_marks` track execution. Require independent recipient evidence before revising the story. A successful correction does not erase the failed attempt or establish a production KPI.
