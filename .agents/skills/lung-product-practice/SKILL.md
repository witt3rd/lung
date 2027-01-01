---
name: lung-product-practice
description: Define or reassess a software product, establish its mission and acceptance scorecard, and publish the reviewed mandate to its Lung project. Use for new products, existing applications and roadmap cleanup.
---

# Lung product practice

**Mission → Objectives → Key Results → Epics → User Stories → Acceptance Evidence**

Operational initiatives and engineering assignments serve that structure. They are not a competing roadmap. A product can have unmet obligations and no authorized work. A successful build, publication or assignment does not accept a story.

## Establish the product

1. Start with the owner and beneficiaries. Write [MISSION.md](templates/MISSION.md): who benefits, what changes for them, what must not happen. Establish authority and exclusions. Do not derive demand from the code or work queue.
2. Use [USER_STORIES.md](templates/USER_STORIES.md) for the single scorecard. Give each enduring objective an observable key result. Name the journey (epic), beneficiary, stable story ID, observable `done_when`, failure control and limits. A story may support several results; count it once. Do not reuse IDs for different promises.
3. Separate [outcomes, acceptance cases and diagnostics](references/measures.md). A KR can be a demonstrated result. A KPI needs a defined population, source and window. Keep missing readings unknown. A green diagnostic is not acceptance.
4. For a new product, start with the first useful journey, not an infrastructure inventory. For existing software follow the [audit](audit.md): discover needs independently, inspect actual behavior, then crosswalk old goals, metrics, work and evidence to stories or explicit exclusions. Preserve history. Do not implement a capability merely because its evidence is missing.
5. Record `Satisfied`, `Partial`, `Missing`, `Unverified` or `Deferred` with [evidence](references/acceptance-evidence.md), revision and qualifications. Challenge both necessity and acceptance independently. Preserve failures and regressions. Have the owner resolve material tradeoffs and approve direction before commissioning work.

Examples: [application](examples/agricultural-position.md), [library](examples/reusable-library.md), [specialist handoff](examples/specialist-handoff.md).

## Publish and use

Git holds the authored product definition. Follow [database publication](references/database-publication.md) for the reviewed projection in the project's own control plane. An audit does not authorize live reads, publication, cleanup, dispatch or spending. These require separate authority. If only authoring was requested, stop at the reviewable documents.

[Steward practice](../lung-steward-practice/SKILL.md) selects the next worthwhile gap. Trace each initiative to the story and criterion, assignments to deliverables, and independent observations back to the story. Keep production feedback with the local orchestrator. Reassess at [meaningful checkpoints](references/maintenance.md), not every commit. Stop at the agreed result or a named blocker. No work is a valid decision.
