---
name: lung-mission-and-cleanup
description: >-
  Establish a project's Mission, OKRs/KPIs, Epics, and User Stories in Lung, prevent over-engineering and scope spirals, and run a retroactive audit and cleanup of recent commits, specs, and migrations against those objectives. Use when setting up a new project, resetting direction, or auditing/cleaning up accumulated machinery before adding new features.
---

# lung-mission-and-cleanup

Use this skill when setting up a project's direction, translating a roadmap into bounded work, or auditing recent work to remove unjustified machinery before building new features.

## Product discovery and acceptance audit

For a new mission, product retrofit or `USER_STORIES.md` assessment, use the [product audit protocol](audit.md) first. Produce or reconcile `MISSION.md`, `USER_STORIES.md` and `docs/product-reconciliation.md` in the target repository. Preserve independent beneficiary discovery: keep live initiatives and implementation inventories out of that pass. Stop for owner review before translating proposed outcomes into execution. An audit alone does not authorize queue changes or cleanup.

The following sections cover mission essentials and **authorized execution** following review.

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

- **Goals (Objectives) -> `lung.goals`:** Qualitative, user- or operator-facing outcomes tied directly to `MISSION.md`.
- **Key Results (KPIs) -> `lung.goals.metric`:** Observable, verifiable outcomes (never activity counts). Keep wording honest (for example, "source-grounded, attributable answer" rather than "verified answer" on pass 1).
- **Epics -> `lung.initiatives`:** A bounded capability slice under one Goal.
- **User Stories -> `lung.initiatives.summary` / `deliverables`:** Only the stories the outcome needs, in the form:
  > *As `<who>`, I can `<do what>`, so that `<outcome>`.*
  > **`done_when`:** `<one concrete, observable end-to-end result>`
  > **`not_required_for_this_pass`:** `<explicit exclusions>`

Before starting authorized delivery, obtain explicit live-read authority or pause delivery. Only with that authority, check live Postgres (`lung.goals`, `lung.initiatives`) so parallel sessions share one plan and do not duplicate machinery.

## 3. Prevent Over-Engineering and Scope Spirals

Work spirals when each completed step opens new directions without a hard stop. Enforce four rules:

1. **Breadth first, iterative deepening.** Make the simplest coherent end-to-end journey barely work before deepening any component.
2. **Hard stop.** Apply [acceptance and necessity](../lung-steward-practice/SKILL.md#acceptance-and-necessity) before adding machinery and again before closing. When both pass, stop.
3. **Use existing primitives first.** Extend the existing queue, worker, ledger, or schema before adding a new table, service, or subsystem.
4. **Proportional threat model.** Design for real operational failures (crashes, retries, accidental leaks). Do not invent elaborate defenses against hypothetical adversaries or future scale unless the current story requires them.

## 4. Retroactive Review and Cleanup Procedure

When a project has accumulated fast, loosely bounded commits, run this audit **before** adding new features:

1. **Lock the target first.** Write or confirm `MISSION.md`, Goals (OKRs/KPIs), Epics, and User Stories with crisp `done_when` criteria.
2. **Determine the audit window.** Find the last deployed release or migration across all target environments (do not guess; query actual deployed state).
3. **Inventory the diff.** List all commits, new migrations, new spec files, and new modules since that baseline, grouped by stream.
4. **Compare the outcome and the machinery separately.** Apply both tests to existing artifacts. Trace the real caller, external consumers and proof obligations. An unimported spec could be a missing feature, a proof-only dependency or obsolete code. A second implementation can pass acceptance while failing necessity.
5. **Simplify only on evidence.** Preserve the required behavior and replay its acceptance case after subtraction. Never rewrite migrations without verifying deployment history on every target and obtaining the required authority.
6. **Close the cleanup Epic** when its `done_when` checklist is green, then resume breadth-first feature delivery on the highest-priority User Story.

## Verify

- `MISSION.md` exists and passes the 5-question resource test.
- Audit only: use the [field checks](references/field-checks.md); no live control-plane access is required.
- Delivery only, with explicit live-read authority: compare `lung.goals` and `lung.initiatives` to approved work. Report discrepancies; reading does not authorize synchronization.
- Every active Epic has explicit `done_when` and `not_required_for_this_pass` boundaries.
- State the acceptance evidence and independent necessity judgment separately. Required checks pass; unresolved obligations remain visible.
