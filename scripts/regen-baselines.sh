#!/usr/bin/env bash
# Regenerate the generated paths (scripts/generated-paths.txt) from the tree as it is: build, then each gate's own --write (improvements only).
#   scripts/regen-baselines.sh      exit 0: written (or unchanged); exit 3: a gate does NOT pass against the baseline on disk, i.e. the measured value is WORSE
#                                   than the baseline (or the gate is broken): nothing of that gate is written. A deliberate worsening is a re-base with a recorded
#                                   target (`--rebase --target N` / `--write --target N`) made by the PR's author, never by this script.
# Used by scripts/land after it took main's version of a conflicting baseline. Run from the repo root (mise exec -- ...).
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/regen-maps.sh                                                           # the maps first: the build reads the aggregates
lake build Lung LungSpec lung-agent lung-sim lung-check skeleton lung-footprint >/dev/null     # fresh .olean/IR: the gates read what the build just produced
worse() { echo "regen-baselines: $1 does not pass against the baseline on disk: the measured value is worse (or the gate is broken); not written" >&2; exit 3; }
python3 scripts/cgate.py >/dev/null || worse scripts/cgate-baseline.txt
python3 scripts/cgate.py --write >/dev/null
scripts/fgate.sh >/dev/null || worse scripts/footprint-baseline.txt
scripts/fgate.sh --update >/dev/null
python3 scripts/fbip.py >/dev/null || worse scripts/fbip-baseline.txt
python3 scripts/fbip.py --write >/dev/null
lake env lean --run scripts/ClosureGate.lean >/dev/null || worse scripts/closure-baseline.txt
lake env lean --run scripts/ClosureGate.lean --write >/dev/null
lake env lean --run scripts/LedgerGate.lean >/dev/null || worse scripts/ledger-baseline.txt     # also renders docs/proof-ledger.md
lake env lean --run scripts/LedgerGate.lean --write >/dev/null
echo "regen-baselines: ok"
