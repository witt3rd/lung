#!/usr/bin/env bash
# The build of everything the gates read. Tier 1 step 2, the finish gate (scripts/gate-finish.py) and the pool's prebuild (lung-work) all run THIS, so the order cannot drift between them.
# TEMPORARY(until: vbm-json's build file reaches vbm-simd's modules by one path; vbm-json issue 1, listed in docs/temporary.md): the vendored libraries are built FIRST and alone, objects included (:static),
# because vbm-json's link objects name vbm-simd's modules a second way (`@vbm-simd/+VbmSimd.X:o`), and two jobs of one module writing at once in one lake run corrupt its output (a truncated .setup.json, a missing .olean
# or .c.o: the failed CI runs of d37dbf0 and 5506f77, a lander run on x, a pool prebuild on chef). Built here, they are up to date for the one build below.
# (The hooks log to ~/.cache/lung-warm/hook.log; on-run needs the lander's hooks directory to survive Tier 1.) A lander or pool worktree starts from a warm copy of the last landed build (.land/land.d/prepare, refreshed by .land/land.d/on-run): the build below then rebuilds only what changed.
# Run from anywhere inside a lung tree (a worktree, a base checkout): it builds the tree it is run in.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
scripts/gen-aggregates.sh   # spec/LungSpec.lean and impl/Lung/Registry.lean are generated and not committed (decision 0047): a change that adds a module edits no file another module-adding change edits
lake build VbmSimd:static LeanJson:static VbmLlm LandLedger
lake build Lung LungSpec lung-agent lung-orchestrate lung-queue lung-steward lung-dispatch lung-work lung-serve lung-protected lung-judge-report lung-telemetry lung-onboard lung-sim lung-check skeleton lung-footprint   # every binary the pool runs: a break in an entry point must fail the gate, not a canary
# dbg
# t
