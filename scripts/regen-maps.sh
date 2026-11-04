#!/usr/bin/env bash
# Regenerate the generated maps that Tier 1 only CHECKS (no build needed): the test->dependency map (scripts/select-tests.sh) and the two aggregates
# (scripts/gen-aggregates.sh). Two PRs that each regenerated correctly can still disagree once both are on main (a test added by one changes what the
# other's map should say); scripts/land runs this after every rebase, before Tier 1, so the landed tree is always the regenerated one.
# Run from the repo root (mise exec -- scripts/regen-maps.sh). Listed in scripts/generated-paths.txt: tests-map.txt, spec/LungSpec.lean, impl/Lung/Registry.lean.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/gen-aggregates.sh
scripts/select-tests.sh --write-map
