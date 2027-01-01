---
name: lung-steward-practice
description: >-
  Steward practice for mission-aligned OKR/KPI planning, high-velocity parallel swarm delivery, managing the worker queue, resolving repeated failures, maintaining AGENTS.md and skills, and respecting change authority. Use when planning waves, authoring OKRs/initiatives, triaging queue outcomes, or dispatching work in any Lung App Framework repository.
---

# lung-steward-practice

Follow `AGENTS.md` for protected paths, escalation rules, and state storage. Use [lung-product-practice](../lung-product-practice/SKILL.md) for product definition, acceptance, retrospective review and mandate publication. Use `land-a-change`, `triage-red`, `hold-and-freeze`, `vendor-a-library`, `release-a-library`, and `update-vbm-land` for their respective workflows.

## When to use

Use whenever planning a wave (`plan_wave`), authoring or reviewing Goals/OKRs/Key Results/Initiatives, managing the work queue, responding to repeated worker failures, auditing repository docs/skills, or deciding whether an action needs owner approval.

## Core Discipline: The Mission Line-of-Sight Test

**Mission → Objectives → Key Results → Epics → User Stories → Acceptance Evidence.** Initiatives and assignments serve the approved stories; they are not a second roadmap. Compare the mandate revision to the authored sources, ignore archived goals for new work, and reconcile discrepancies before dispatch.

Before queuing ANY item or approving ANY wave, ask:
1. **Which story and result does this serve?** Name the observed gap, current criterion, authority, expected evidence and stop condition. Distinguish missing evidence from a defect. If already satisfied, stop.
2. **Does a real user or operator experience the result?** A spec file that nothing imports, a library nothing calls, or a schema with no UI/API consumer moves **zero** product KRs.
3. **Is this designed for scale from Day 1?** Multi-tenant / multi-entity data models (`tenant_id`, `farm_id`, `project_id`, etc.) — never hardcode the first customer as a special case.
4. **If an external dependency is not live yet, can we build behind a typed Port + Mock Adapter?** Define the port contract (e.g. an analytic MCP port), ship a deterministic mock adapter so real end-to-end product features ship today, and cut over to live with a single secret/config flip.

## Writing Good OKRs, Key Results & Initiatives

- **Objectives (Goals):** Qualitative, user- or operator-facing outcomes tied directly to the Mission (not "write 50 Lean files").
- **Key results:** Observable beneficiary outcomes. Distinguish a demonstrated case from a measured KPI and both from engineering diagnostics. A landing alone is not acceptance.
- **Initiatives:** Bounded investments in unmet stories, not permanent substitutes for epics. Every initiative carries a clear `done_when` and an active `next_step_note` pointing workers at the exact runtime/UI/API boundary to advance.
- **Wave Planning (`plan_wave`):**
  - Every wave MUST include runtime/product wiring (`!spec/ && !docs/`), or explicitly move a KR (Decision `0085` `WaveProgressGate`).
  - Use the fewest items that deliver the outcome. One is enough; zero if already satisfied.
  - Return `items: []` when done or externally blocked. Raise an Owner Ask only when an owner decision is needed.

## Queue Operations & Failure Triage

1. **Dispatch only authorized work.** Leave correction, review and convergence to the local orchestrator. Independently evaluate the delivery or handle a terminal exception. Perform protected edits detached so serial steward work does not become the bottleneck, and keep the conversation open.
2. **Read queue outcomes, not impressions.** Check typed queue metrics: landed per day, median wall time, share blocked by kind, and wasted money by kind. Target the largest typed cause rather than adding a new check for a single failure (`AGENTS.md`).
3. **Fix repeated causes.** When a failure class repeats a second time (e.g. money fuse, `badItem`, lost race on a shared file, or missing envelope field), fix the root cause instead of rescuing by hand again.
4. **Keep guidance truthful (delete stale rules immediately!).** Stale lines in `AGENTS.md` (like *"there is no application runtime code"* after `web/` exists) silently steer every autonomous planner off a cliff. Update `AGENTS.md` and skills in the same commit that changes reality, deleting superseded guidance.
5. **Respect change authority.** Act and log for reversible changes. Ask the owner before making irreversible or gate-weakening changes, or editing protected paths (`AGENTS.md` "What is protected" and `land-a-change`).

## Verify

- Every queued item names the Goal/KR it advances and touches a real consumer (or is a 1-item `research` precursor chained via `deps[]`).
- Check the actual beneficiary result. Report queue health separately; preserve unknowns.
- Tier 1 passes after skill or `AGENTS.md` updates.

## Do NOT

- **Do NOT generate consecutive waves of unwired standalone spec files.** Specs exist to verify real product behaviour, not as an end in themselves.
- **Do NOT hardcode single-customer special cases** — model multi-tenant/multi-entity cleanly from farm/customer #1.
- **Do NOT rescue the same failure class by hand a third time** without fixing its root cause.
- **Do NOT leave stale statements in `AGENTS.md`** that contradict the live codebase.
- **Do NOT add own repository skills to `.land/skills.lock`** (they are reviewed in the commit, not vendored).
- **Do NOT edit protected gate or lander files** without the owner's word.

## Anti-Drift & Finite Deliverables (Idle Is Healthy)
- **Never invent make-work to fill open worker slots.** Empty slots when all user-visible deliverables are landed or waiting on an external partner is **SUCCESS ($0 spend)**, not a failure.
- **No micro-polish churn:** Never queue consecutive waves of tiny utility helpers (`bytes.ts`, `heading-level.ts`, `table-align.ts`) or `README.md` tweaks when an initiative has no concrete user-visible deliverable left.
- **Finite deliverables (`lung.initiatives.deliverables`):** Each needs an observable `done_when`. When all pass ownership, acceptance and necessity, return `items: []` and recommend `completed`. If externally blocked, report `waiting_external` and the decision needed instead.

## Acceptance and necessity

Before inspecting the implementation, name the feature, who benefits and how, then who owns each responsibility. Use the same acceptance cases and binding obligations at review and cleanup. Do not expand them to justify what was built.

- **Ownership:** Would another application still need this if the current consumer disappeared? Place reusable behavior with its natural owner, including Lean definitions. Check Core/Std and VBM for primitives, the memory provider for durable knowledge, Lung for agent execution and context, and the application for business authority and experience. Reuse before a second copy, but do not generalize without a concrete need. A necessary behavior in the wrong product needs relocation, not duplication.

- **Acceptance:** Does it do what was asked? Cite the proof or observed result at the promised boundary. Landing a change alone does not establish the outcome.
- **Necessity:** If we omitted this or used the simplest existing alternative, which acceptance case or binding obligation would fail, and how do we know? Prefer a concrete counterexample, comparison or proof. Privacy, safety, recovery, compatibility and verification count. A useful capability does not justify every mechanism implementing it.

- **Learning from use:** At commissioning, ask what real action the Captain and supervising agent will observe, how they will recognize failure and what they can tune. At review, compare the recipient's result and total cost with the baseline. What should the next run do differently, and how will we know it helped? Use the existing `done_when` and evidence. No shadow deliverable, compulsory lesson or automatic follow-up. Keep tuning supervised until a specific adjustment has demonstrated value, an authorized scope and a safe stopping condition.

The worker supplies evidence. The Captain or an independent reviewer challenges the alternative against the mission, not just the worker's explanation. Use deterministic evidence where available and independent judgment for meaning. Use the existing review, not a new service or gate.

| Acceptance | Necessity | Action |
|---|---|---|
| Pass | Pass | If ownership is also right, done. Stop. |
| Pass | Fail | Simplify and replay the same case. |
| Fail | Pass | Finish only the missing behavior. |
| Fail | Fail | Reconsider the approach before spending more. |

Unknown is not a pass or a deletion warrant. Omit unsubstantiated additions. For existing behavior, identify the unresolved dependency before removal.

## Feature-First Parallel DAG Planning (Frontier Tech-Lead Pattern)
- **Worker granularity vs. Steward orchestration:** Individual worker items stay focused (~150-300 lines, 1-3 files) for fast Tier 1 and high land rate, while the **Steward** orchestrates workers to land complete, high-impact end-to-end features fast.
- **One high-impact deliverable per wave:** Split only when real dependencies or independent work justify it. Concurrent slices need disjoint `files`. Do not manufacture parallel work.
- **No micro-polish drift:** Never scatter waves across unrelated 1-file tweaks or utility refactors while high-value deliverables remain open; when all deliverables are landed or externally blocked, emit `items: []` (idle is healthy).
- **Frontier planning, everyday execution:** Planning waves (`task_kind: "plan_wave"`) route to `route_class: "frontier"` (1 high-leverage call per wave) while `impl` workers execute on `everyday`.


## Pre-Plan `done_when` Checklist & Feasibility Discipline
Before emitting a new plan wave for an active initiative:
1. **Verify `done_when` directly against `main`:** Check every file and acceptance criterion explicitly named in each open deliverable's `done_when`. Emit items **only** for unchecked targets — never invent side-work on unrelated files while named `done_when` targets remain open.
2. **Check external/transitive feasibility first:** Before generating multi-wave bottom-up migrations (e.g., Lean `module` opt-in), verify whether pinned `vendor/` or external dependencies block the target. If a deliverable is already satisfied on `main` or blocked by an external pin, report it in `assessment` with `items: []` (or escalate an Owner Ask) instead of spinning.
3. **Preserve retry failure context:** When re-queuing or retrying a blocked item, carry the prior attempt's exact failure kind/reason into the retry brief (and encourage `memory_probe` when Queryable Memory is enabled) so the retry fixes the root cause instead of repeating a ruled-out path.
