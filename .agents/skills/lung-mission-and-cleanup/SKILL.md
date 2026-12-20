---
name: lung-mission-and-cleanup
description: >-
  Establish a project's Mission, OKRs/KPIs, Epics, and User Stories in Lung, prevent over-engineering and scope spirals, and run a retroactive audit and cleanup of recent commits, specs, and migrations against those objectives. Use when setting up a new project, resetting direction, or auditing/cleaning up accumulated machinery before adding new features.
---

# lung-mission-and-cleanup

Use this skill when setting up a project's direction, translating a roadmap into bounded work, or auditing recent work to remove unjustified machinery before building new features.

## 1. Craft the Mission (`MISSION.md`)

A mission states **who benefits** and **what real outcome they achieve** - not the architecture or technology stack.

- **People or organizations as beneficiaries.** Software only counts when it improves real outcomes for real users, operators, or downstream applications.
- **Outcomes, not activity.** Name results in the world, never "build N specs/tables/services."
- **Technology as means.** Languages, databases, and harnesses are how you earn trust or speed, not the mission.

Include a **Practical Resource Test** in `MISSION.md`. Before starting any effort, ask:
1. **Who benefits?** Which specific user, operator, or consumer sees an improvement?
2. **Incremental outcome vs. baseline:** What real end-to-end capability works that did not work before?
3. **Total cost:** Money, time, operational drag, ongoing maintenance, and human attention.
4. **Simpler alternative:** Is there a lower-machinery path using what already exists?
5. **Proof:** What observable end-to-end journey shows it worked - or did not?

## 2. Map Goals, OKRs, Epics, and User Stories into Lung

Lung's control plane (`lung.goals`, `lung.initiatives`) is intentionally unopinionated. A project can apply Epics and User Stories as a working discipline without changing Lung's schema:

- **Goals (Objectives) -> `lung.goals`:** 3–5 qualitative, user- or operator-facing outcomes tied directly to `MISSION.md`.
- **Key Results (KPIs) -> `lung.goals.metric`:** Observable, verifiable outcomes (never activity counts). Keep wording honest (for example, "source-grounded, attributable answer" rather than "verified answer" on pass 1).
- **Epics -> `lung.initiatives`:** A bounded capability slice under one Goal.
- **User Stories -> `lung.initiatives.summary` / `deliverables`:** 3–7 concrete stories in the form:
  > *As `<who>`, I can `<do what>`, so that `<outcome>`.*
  > **`done_when`:** `<one concrete, observable end-to-end result>`
  > **`not_required_for_this_pass`:** `<explicit exclusions>`

Always check live Postgres (`lung.goals`, `lung.initiatives`) before starting work so parallel sessions share one plan and do not duplicate machinery.

## 3. Prevent Over-Engineering and Scope Spirals

Work spirals when each completed step opens new directions without a hard stop. Enforce four rules:

1. **Breadth first, iterative deepening.** Make the simplest coherent end-to-end journey barely work before deepening any component.
2. **Hard `done_when` stop.** Before every change, ask: *Which part of the stated `done_when` fails without this change?* If none, leave it out. Stop as soon as `done_when` is met and move across the roadmap.
3. **Use existing primitives first.** Extend the existing queue, worker, ledger, or schema before adding a new table, service, or subsystem.
4. **Proportional threat model.** Design for real operational failures (crashes, retries, accidental leaks). Do not invent elaborate defenses against hypothetical adversaries or future scale unless the current story requires them.

## 4. Retroactive Review and Cleanup Procedure

When a project has accumulated fast, loosely bounded commits, run this audit **before** adding new features:

1. **Lock the target first.** Write or confirm `MISSION.md`, Goals (OKRs/KPIs), Epics, and User Stories with crisp `done_when` criteria.
2. **Determine the audit window.** Find the last deployed release or migration across all target environments (do not guess; query actual deployed state).
3. **Inventory the diff.** List all commits, new migrations, new spec files, and new modules since that baseline, grouped by stream.
4. **Diff against User Stories.** For every artifact, classify it:
   - **Keep:** Directly required by an active User Story's `done_when`.
   - **Simplify:** Serves a real story but carries unnecessary ceremony or defensive overhead.
   - **Delete / Prune:** Unwired specs (imported by nothing), retired prototypes, duplicate subsystems, or speculative machinery serving no story.
5. **Execute cleanup in order:**
   - First: zero-risk deletions (dead/unwired files, stale docs, missing inert doc mappings in `.land/areas.json`).
   - Second: codify the lessons in `AGENTS.md` and skills so the failure mode cannot recur.
   - Third: simplify ceremony and prune/squash un-deployed junk migrations (only after confirming zero deployments on every target environment).
6. **Close the cleanup Epic** when its `done_when` checklist is green, then resume breadth-first feature delivery on the highest-priority User Story.

## Verify

- `MISSION.md` exists and passes the 5-question resource test.
- Live Postgres `lung.goals` and `lung.initiatives` reflect the current Goals, Epics, and User Stories.
- Every active Epic has explicit `done_when` and `not_required_for_this_pass` boundaries.
- Dead/unwired files identified in the audit are removed and Tier 1 passes.
