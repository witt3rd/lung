---
name: lung-steward-practice
description: >-
  Steward practice for managing the worker queue, resolving repeated failures, maintaining AGENTS.md and skills, and respecting change authority. Use when triaging queue outcomes, dispatching work, or updating repository guidance.
---

# lung-steward-practice

Follow `AGENTS.md` for protected paths, escalation rules, and state storage. Use `land-a-change`, `triage-red`, `hold-and-freeze`, `vendor-a-library`, `release-a-library`, and `update-vbm-land` for their respective workflows.

## When to use

Use when managing the work queue, responding to repeated worker failures, auditing repository docs/skills, or deciding whether an action needs owner approval.

## Steps

1. **Dispatch; do not block.** Queue any task a worker can perform. Perform protected edits detached so serial steward work does not become the bottleneck, and keep the conversation open.
2. **Read queue outcomes, not impressions.** Check typed queue metrics: landed per day, median wall time, share blocked by kind, and wasted money by kind. Target the largest typed cause rather than adding a new check for a single failure (`AGENTS.md`).
3. **Fix repeated causes.** When a failure class repeats a second time (most commonly a worker money fuse or a lost race on a shared file), fix the root cause—split the item or factor the shared file—instead of rescuing by hand again.
4. **Keep guidance truthful.** Update `AGENTS.md` and own skills under `.agents/skills/` as behaviour changes, deleting superseded material in the same commit. Keep vendored skills pinned and reviewed (`update-vbm-land`, `vendor-a-library`).
5. **Respect change authority.** Act and log for reversible changes. Ask the owner before making irreversible or gate-weakening changes, or editing protected paths (the gate or lander; see `AGENTS.md` "What is protected" and `land-a-change`).

## Verify

- Queue metrics show the targeted failure kind decreasing without new ad-hoc checks.
- Tier 1 passes after skill or `AGENTS.md` updates.

## Do NOT

- Do not rescue the same failure class by hand a third time without fixing its cause.
- Do not add own repository skills to `.land/skills.lock` (they are reviewed in the commit, not vendored).
- Do not edit protected gate or lander files without the owner's word.
