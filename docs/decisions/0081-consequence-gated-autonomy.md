# 0081: Consequence-gated autonomy and adaptive learning (`vbm-impact`, `vbm-card`)

Status: proposed (2026-11-22). Builds on 0026 (Judge), 0032 (Spend), 0053 (project steward), 0059 (stewardship theory), 0062 (placement questions), 0070 (self-healing), 0075 (flags have exits), 0080 (state lives in the database). Studies: `docs/studies/impact/model.md`, `docs/studies/impact/learning.md`, `docs/studies/impact/libraries.md`.

> **Rollout correction:** The [operating mandate](../../MISSION.md#operating-mandate-learn-from-real-work) supersedes the proposed parallel shadow scoring and shadow-first rollout below. Keep consequential decisions with the authorized person until delegation is justified. Required approvals, safety floors and the ability to stop remain binding.

## Decision
For every action any agent (worker, steward, investigator, or being) proposes, **who decides** (`agent`, `delegate`, or `human`) is determined by a proved specification of consequence-gated risk and adaptive learning from human feedback:

1. **Two cohesive family libraries** (directories of the public `vbm-*` hub):
   - **`vbm-impact`**: ordinal consequence scales, non-compensatory floors (`unbounded`, rank 4), monotone risk table as data, hierarchical `effectiveCut`, event-sourced adaptive `cut` learning (`cut ≤ cap ≤ 3`), windowed anti-splitting, shadow scoring, kill switch, and deterministic log explanation.
   - **`vbm-card`**: 7-part typed `DecisionCard` with total validation, 4-stage lifecycle (`proposed → authorized → executed → verified`), non-approval-by-silence (`wait` or `declineAndPark`, never `accept`), append-only answer superseding, rubber-stamp flagging, and card-budget batching.
2. **Product-specific bindings in `LungSpec` and `impl/Lung/`**: the 17-class action catalogue, deterministic rule-based floor extractors (protected paths from `origin/main`, exact `Spend.Pico` against `LUNG_FUSE_USD` and `unpriced`, verified reversibility via `git revert`), blind independent `Judge` assessor wiring (failing closed to `unassessed`), independent outcome recorders (`recorder_id ≠ acting_agent`), and channel adapters (shared UI `decisions.v1` and Telegram, parsing zero prose).
3. **Exact state in Postgres, every action an inbox event**: `impact_policy`, `impact_assessment`, `impact_decision`, `impact_answer`, `impact_outcome`, and `impact_preference_event` live in typed database tables (`0080`), never in repo JSON files or fuzzy memory. Static `"autonomy"` lists in `docs/charters/*.json` and legacy `LungSpec.Asks` are deleted once migrated.
4. **No hardcoded tuning limits**: all thresholds (`min_frontier_evidence`, `card_budget`, `silence_default`, shadow agreement target) are owner-owned data; observation windows and decay cadences are measured from project cadence (`LungSpec.Flow`) and confirmed by `Judge`. Money (`LUNG_FUSE_USD`) remains the only hard cap.
5. **Shadow-first rollout with kill switch**: every class and every new assessor model starts in shadow mode, gated by 0 missed must-asks on labelled replay (seeded from the owner's repeated corrections and historical reverts/`red_main`) and live shadow scoring. `impact_shadow_all` returns routing to `human` immediately.

## Consequences
- **Safety proved**: floors (`floor-protected-path`, `floor-credential`, `floor-unrecoverable`, `floor-outside-project`, `floor-cap`, `floor-rule-meaning`, `floor-commitment`) and `unassessed` actions are unreachable by learning or delegation (`floor_survives_learning`, `floor_never_delegate`).
- **Asymmetric learning**: one independent harm on an autonomous decision lowers `cut` immediately; raising `cut` requires consecutive clean frontier answers by the accountable human (never a delegate, never rubber-stamped) plus a sampled audit pass, bounded by the owner's `cap`.
- **Owner attention protected**: plain-language cards without numeric scores, card budgets with batching, delayed-message reminders without polling timers, and deterministic explanations from the event fold.
