#!/usr/bin/env bash
# Tier 2 (assurance gate, slower than Tier 1; run before merge):
#  1. Tier 1 (forbidden constructs, build, self-tests, scale smoke).
#  2. The independent kernel re-check: `leanchecker --fresh` replays every declaration of LungSpec in a
#     fresh environment (guards against a tampered or stale .olean).
#  3b. The closure gate (scripts/ClosureGate.lean): every definition `main` reaches, as spec / refined / boundary / toolchain / UNVERIFIED; the unverified count per module may only fall.
#  3. The axiom gate: every LungSpec constant depends only on propext, Classical.choice, Quot.sound.
#  4. An independent external checker (nanoda) over the exported proof of LungSpec and its dependencies.
#  5. The C substrate symbol gate: no unbounded/unsafe libc symbol (scripts/symbols.deny) in the objects.
#  6. The allocation ratchet (scripts/alloc_ratchet.py): the allocation sites in the compiled C of the hot path may not increase.
#     (It is a ratchet, not a proof of zero allocation: the array runtime still allocates, and the target is 0.)
# Not done yet: a zero-allocation proof; the ring mailbox that would reach it.
set -euo pipefail
cd "$(dirname "$0")/.."
LEAN_PREFIX=$(lean --print-prefix)

scripts/tier1.sh
echo "tier2: C substrate symbol gate"
for o in .lake/build/substrate/*.o; do
  if nm -u "$o" | awk '{print $2}' | grep -qxFf <(grep -v '^#' scripts/symbols.deny); then
    echo "denied symbol in $o:"; nm -u "$o" | awk '{print $2}' | grep -xFf <(grep -v '^#' scripts/symbols.deny); exit 1
  fi
done
echo "tier2: allocation ratchet (hot path)"
python3 scripts/alloc_ratchet.py
echo "tier2: leanchecker --fresh LungSpec"
lake env "$LEAN_PREFIX/bin/leanchecker" --fresh LungSpec
echo "tier2: leanchecker --fresh Lung (implementation refinement proofs)"
lake env "$LEAN_PREFIX/bin/leanchecker" --fresh Lung
echo "tier2: axiom gate"
lake env lean --run scripts/AxiomGate.lean
echo "tier2: closure gate (what main executes; the unverified set may only shrink)"
lake env lean --run scripts/ClosureGate.lean
lake env lean --run scripts/ClosureGate.lean --module Lung.CoreMain --baseline scripts/closure-baseline-core.txt
# the gate can fail: against an empty baseline every module is new unverified code (docs/studies/check-failure-modes.md, test 2)
if lake env lean --run scripts/ClosureGate.lean --baseline /nonexistent >/dev/null 2>&1; then echo "tier2: the closure gate cannot fail" >&2; exit 1; fi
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
