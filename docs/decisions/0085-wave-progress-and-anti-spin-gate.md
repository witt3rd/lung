# 0085 — Wave Progress & Anti-Spin Gate

- **Status:** Accepted (spec first; wiring next)
- **Date:** 2026-12-05
- **Supersedes:** none
- **Related:** 0007 (system proof architecture), 0026 (Judge port), 0053 (steward duties), 0083 (Lung as an Application Framework)

## Context

Observed on a live autonomous cloud factory (2026-12-05): six unblocked initiatives landed **220 commits ($58.62)** in 7 days, producing **244 pure-Lean spec modules** (including 56 files for a single sub-topic) while **zero** of those modules were wired into `impl/`, `web/`, or any running binary, and while the parent Goal's Key Results stayed at `0%`. A simultaneous audit of `lung` itself showed `I-03` (9 wired / 0 spec-only) and `I-14` (16 wired / 0 spec-only) making real progress, while `I-12` (memory, currently off) was 0 wired / 11 spec-only.

Why OKRs, initiatives, and Tier 1 failed to stop this:
1. Tier 1 verifies **local soundness** (compiles, zero warnings, proofs check) — it cannot tell whether a wave moves a Goal's Key Results or ships wired product behaviour.
2. `plan_wave` received neither the Goal's Key Result progress nor the initiative's recent wired-vs-spec-only streak, and was never instructed to stop (`items: []` + Owner Ask) when real-world inputs or wiring targets are missing.
3. No wave-boundary Judge evaluated whether completed waves were advancing a KR, needing wiring, or spinning speculatively.

## Decision

**Code decides; a model judges; no heuristics.** We add a two-part **Wave Progress & Anti-Spin Gate** (`spec/LungSpec/WaveProgressGate.lean`) evaluated by the steward before dispatching the next `plan_wave` for any initiative:

1. **Deterministic progress accounting (Code):**
   Each completed wave of an initiative records two typed facts from git + Postgres:
   - `krMoved : Bool` — whether any Key Result of the initiative's Goal improved since the previous wave.
   - `wiredTouch : Bool` — whether at least one landed commit in the wave touched a runtime/product boundary (`impl/`, `web/`, `ui/`, `gateway/`, `cloud/`, `pool/`, `substrate/`), rather than `spec/`-only or `docs/`-only.

   A wave counts as **productive** iff `krMoved || wiredTouch`.
   The steward tracks `consecutiveUnproductiveWaves : Nat` per initiative.
   When `consecutiveUnproductiveWaves < reviewAfterWaves` (default `2`, data — never a hard cap on model thinking, only the cadence of wave review), planning proceeds automatically.

2. **Wave-boundary Semantic Judge (Model via Judge port, decision 0026):**
   Once `consecutiveUnproductiveWaves ≥ reviewAfterWaves`, **code halts automatic `plan_wave` dispatch** and requires a typed Judge verdict (`WaveJudgeVerdict`):
   - `advancingKr` — genuine multi-wave foundation moving toward the KR → allow next wave.
   - `wiringNeeded` — enough unwired specs exist → dispatch a **wiring-only** wave (must wire existing specs into `impl/`/`web/`).
   - `speculativeSpin` — inventing abstractions without real data or product impact → **auto-pause initiative** and open a 7-part Owner Ask.
   - `missingExternalInput` — blocked on missing real-world data, credentials, or external system access → **auto-pause initiative** (`waiting_on_kind = 'ask'`) and open a 7-part Owner Ask.
   - `unavailable` / undecodable judge → **fail closed**: pause initiative and escalate to Owner Ask.

3. **Prompt & Goal context for `plan_wave`:**
   Every `plan_wave` task must include the Goal's current Key Results (current vs target), the initiative's wave count, its `consecutiveUnproductiveWaves`, and explicit permission to return `items: []` with an Owner Ask when external inputs are missing.

## Consequences
- Spec-only spin is caught after **2 waves** instead of 13+ waves.
- Initiatives that genuinely wire into `impl/`/`web/` or move Key Results (like `I-03` and `I-14`) never hit the brake.
- Applies uniformly to every Lung App Framework product (`lung`, `loamis`, `co-opt`, and any future app).
