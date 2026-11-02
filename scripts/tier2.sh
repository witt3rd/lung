#!/usr/bin/env bash
# Tier 2 (assurance gate, slower than Tier 1; run before merge):
#  1. Tier 1 (forbidden constructs, build, self-tests, scale smoke).
#  2. The independent kernel re-check: `leanchecker --fresh` replays every declaration of LungSpec in a
#     fresh environment (guards against a tampered or stale .olean).
#  3. The axiom gate: every LungSpec constant depends only on propext, Classical.choice, Quot.sound.
#  4. An independent external checker (nanoda) over the exported proof of LungSpec and its dependencies.
# Not done yet: the symbol gate for the C substrate, and the FBIP / zero-allocation check of the hot path.
set -euo pipefail
cd "$(dirname "$0")/.."
LEAN_PREFIX=$(lean --print-prefix)

scripts/tier1.sh
echo "tier2: leanchecker --fresh LungSpec"
lake env "$LEAN_PREFIX/bin/leanchecker" --fresh LungSpec
echo "tier2: leanchecker --fresh Lung (implementation refinement proofs)"
lake env "$LEAN_PREFIX/bin/leanchecker" --fresh Lung
echo "tier2: axiom gate"
lake env lean --run scripts/AxiomGate.lean
echo "tier2: external checker (nanoda) over the exported proof"
exp=$(mktemp); cfg=$(mktemp)
trap 'rm -f "$exp" "$cfg"' EXIT
lake env "$LEAN_PREFIX/bin/leanexport" LungSpec Lung > "$exp"
cat > "$cfg" <<JSON
{"export_file_path":"$exp","permitted_axioms":["propext","Classical.choice","Quot.sound","Lean.trustCompiler"],"unpermitted_axiom_hard_error":false,"nat_extension":true,"string_extension":true,"print_success_message":true}
JSON
out=$("$LEAN_PREFIX/bin/nanoda_bin" "$cfg" 2>&1) || { echo "$out"; exit 1; }
echo "$out" | grep -q "with no typechecker errors" || { echo "$out"; exit 1; }
echo "$out" | head -1
echo "tier2: ok"
