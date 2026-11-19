# 0064: the floor is the absolute unspecified mass, and deciding mass 0 (not the specified share)

Status: accepted (2026-11-19). Amends 0047 (the scoreboard) and 0058 (its floors); applies 0062 (core first).

## Why: a ratio ratchet punishes consolidation (measured 2026-11-19)
A bisect across the core-first migrations: replacing our ten hand-written sorts by core's `List.mergeSort` (0062) LOWERED `lung-work`'s specified share from 71.07% to 70.37%, although NO unverified code was added. The share is spec mass / executed mass (spec + refined + handler + boundary + UNVERIFIED; the toolchain is outside), so DELETING verified code shrinks the numerator and the denominator together and the share FALLS (70 of 100 becomes 60 of 90). A ratio ratchet punishes consolidation and rewards writing more specification: the opposite of the rule (0062: never reimplement what the core provides). The ratchet's own mechanism made the right change look like a regression.

## The floor
Per shipped binary, two numbers, both measured by `scripts/ClosureGate.lean` over that binary's entry:
1. **Deciding mass: 0, never more** (unchanged).
2. **Unspecified mass: refined + handler + boundary + UNVERIFIED expression nodes** (executed mass minus spec mass; exactly what the gate already counted as not specified. The toolchain, the C substrate and the Python guest stay outside, as before). A number that may only FALL.

`scripts/scoreboard.sh --check` fails when a binary's unspecified mass is above its floor or its deciding mass is above 0; `--write` records a lower unspecified mass and never a higher one (and always deciding 0). The baseline format is `name unspecified-mass deciding`. The closure gate's own ratchet line in `scripts/closure-baseline.txt` is `unspecified_mass U` (it replaces `specified_share S T`; there it is reported, as the closure ratchets are, and the scoreboard gates it). The **specified share stays REPORTED**, in the scoreboard table and in the closure gate's line (`specified share P% | unspecified N (floor M)`), and is compared with nothing.

Self-tests (each check is shown able to fail; `scripts/scoreboard.sh --selftest`, run first by `--check`, and the closure gate's `--selftest`): a planted rise of unspecified mass fails; a rise of deciding mass fails; a DELETION of spec mass with the unspecified mass unchanged passes (70 of 100 to 60 of 90: the old floor `60 * 100 < 70 * 90` failed it, and the test asserts that, so it is not vacuous); a relabel between non-spec classes changes neither number; `--write` refuses to raise a floor.

## Re-banked (no weakening: the same classes, a different unit)
The old floor was a share in hundredths of a percent; the new one is a mass. The new numbers are the measured mass of the tree at the change; the shares are the diagnostic beside them (the old floor, then the measured share and the new unspecified mass floor):

| binary | old floor (share) | share now | new floor (unspecified nodes) |
|---|---:|---:|---:|
| lung-agent | 80.70% | 80.70% | 63076 |
| lung-orchestrate | 83.77% | 84.01% | 14982 |
| lung-dispatch | 76.92% | 76.92% | 17726 |
| lung-queue | 73.55% | 73.30% | 9528 |
| lung-work | 71.07% | 70.37% | 15133 |
| lung-serve | 75.30% | 75.11% | 23009 |
| lung-protected | 90.90% | 90.90% | 1086 |

Deciding is 0 for every binary, as before. (Three old share floors, those of lung-queue, lung-work and lung-serve, were already above the measured share on this tree: the old check was red there. The new floors are met by construction, because they are the measure.)

## What it does not claim
- It does not say a smaller binary is a better one: the unspecified mass can fall by deleting a needed feature. The gates for behaviour (proofs, the process-boundary tests) stand beside it.
- It does not reward writing spec: adding spec mass leaves the floor where it was. Moving code INTO `spec/` (so that it leaves the unspecified classes), or deleting executed non-spec code, is what lowers it.
- It does not measure the C substrate or the guest, as before; and a relabel (handler to refined, boundary, UNVERIFIED) neither lowers nor raises it.
- Deciding mass 0 is a floor for the shipped binaries: a binary above it fails the check until the deciding code goes back into the spec. (`lung-serve`'s deciding mass is the separate item that restores it to 0; this change records 0 for it.)

## Consequence for the family scorecard
The `vbm-scoreboard` library's metrics are natural numbers with a direction, so `unspecified-mass` with direction LOWER fits as is: the scoreboard's per-binary reading is `NAME.unspecified` (lower) and `NAME.deciding` (lower, floor 0). The share is an optional higher-is-better metric with no floor. `spec/LungSpec/Scoreboard*.lean` states the ratchet generically over metrics with a direction, so its theorem statements are unchanged; only `ScoreboardFormat`'s pinned example of the legacy file (`fromLegacy`, the file as it stood) still shows the old text, which is what it pins.
