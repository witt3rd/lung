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

## Publish only with explicit write authority

1. Review the exact diff including removals, changed criteria and counts. Reject stale revisions, duplicate IDs, unresolved result links, foreign goals or initiatives, missing source locations, and unsupported verdicts. Archive obsolete goals only after mapping obligations and checking dependents. `horizon='archived'` alone does not hide them from every reader. Keep measurements and prior evidence. Do not close asks or modify assignments as a side effect.
2. Use the authorized operator's transaction. Lock the project scope, compare the complete expected prior state and affected goal rows, and abort on concurrent changes. Scope every write by project and exact row identity. Preserve unrelated metadata, update only the approved mission, goals and mandate, verify row counts and references before commit. Rehearse with rollback first. Do not invent a CLI, grant additional privileges or change a schema to force publication.
3. Read back from a fresh connection. Compare mission, source hashes, IDs, criteria, verdicts, evidence, history and counts to the approved projection. Check `goal.v1` by goal UUID and the steward's project goal input where installed. Missing scope access is not an empty product. Report which readers were actually exercised. On unknown commit outcome reconcile before retry. Restore a previous reviewed projection only against the expected current state with separate authority.

## Hand off only an authorized gap

For example, first obtain the missing sandbox observation for S01. If a second charge occurs, preserve that failure. Only then consider a correction. Bind authorized work to the goal, story, exact deliverable and current criterion revision. `lung.initiatives`, `lung.items`, `lung.work_deliverables` and `lung.deliverable_marks` track execution. Require independent recipient evidence before revising the story. A successful correction does not erase the failed attempt or establish a production KPI.
