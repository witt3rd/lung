#!/usr/bin/env bash
# Tier 2 (assurance gate, SLOW checks only; run on main after a merge):
#  1. Tier 1 (forbidden constructs, build, self-tests, scale smoke, and every quick ratchet: the C substrate symbol gate, the generated-C gate
#     (scripts/cgate.py), the closure gate incl. handler mass (scripts/ClosureGate.lean) and the ledger gate). The ratchets live in Tier 1 so a PR that
#     raises one fails before it merges; Tier 2 re-runs them as part of Tier 1 and cannot be red for a ratchet Tier 1 let through.
#  2. The independent kernel re-check: `leanchecker --fresh` replays every declaration of LungSpec and Lung in a fresh environment
#     (guards against a tampered or stale .olean).
#  3. The axiom gate: every LungSpec constant depends only on propext, Classical.choice, Quot.sound (~30 s, so kept out of the pre-merge gate).
#  4. An independent external checker (nanoda) over the exported proof of LungSpec and its dependencies.
#  5. The acceptance run, mock leg (scripts/test_e2e_bootstrap.sh, minutes): one ask through chief, steward, crew, the mechanical validator and the PR, scripted,
#     offline; plus the three FAIL twins (protected edit, red Tier 1, judge FAIL) that must deliver nothing.
# Not done yet: a zero-allocation proof; the ring mailbox that would reach it.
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
grep -q "with no typechecker errors" <<<"$out" || { echo "$out"; exit 1; }
echo "$out" | sed -n 1p
echo "tier2: acceptance run, mock leg (scripts/test_e2e_bootstrap.sh: chief -> steward -> crew -> validate_gate -> PR, and the three FAIL twins)"
scripts/test_e2e_bootstrap.sh
echo "tier2: ok"
