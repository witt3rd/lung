# 0048. A landing is not validated again when the base moved in nothing it touches

Status: accepted (2026-11-17). Builds on 0044 to 0047 and vbm-land 0.21.

## Decision

The lander validates a change once, on the combination it will land. When the base moves while it does (a lost race, or a move during Tier 1) it used to validate again, every time: measured 7.2 attempts per landing in the soak, and a Tier 1 of 200 seconds each. The owner's rule: re-running Tier 1 is necessary only when the rebase touches what the change touches.

With `LAND_REUSE=1` the lander compares what moved (`previous base..new base`) with the paths the change touches. No overlap, and nothing either side affects in the other, and the earlier verdict stands: it pushes, and the summary says `"validation":"reused"`. For lung "affects" is `scripts/lean-affects.sh`: a Lean module affects the modules that import it, transitively; the build, the toolchain, the vendored libraries, the substrate, the scripts, the ledgers and the settings affect everything (a run).

## Why this is safe enough

Landing is best-effort (vbm-land README 4.8, AGENTS.md): a push to main is not a promise of a green main. The release candidate runs the full suite, so a break the rule lets through is an escape, caught before release and counted, and each escape says what the provider missed. The rule fails toward running (settings moved, a provider that fails, a regenerated file, a protected path touched).

## What it does not cover

Behavioural coupling that no import shows: a test script that runs a binary built from modules another change edited. Those are the escapes the release candidate exists to find.

## Measure

`"validation":"reused"` against `"tier1"` in the landing summaries and the metrics log. The target is that the re-validations of a disjoint batch (the six-item batch of 2026-11-16 landed with about one retry each) fall to the overlapping ones.
