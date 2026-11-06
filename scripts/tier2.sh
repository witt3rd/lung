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
#  6. The footprint gate, process half (scripts/fgate-slow.sh, ~10 s): the resident memory of a parked agent and of a tool-using agent; the pure and allocation
#     numbers of the footprint gate (scripts/fgate.sh) are in Tier 1.
# Not done yet: a zero-allocation proof; the ring mailbox that would reach it.
# Each check is a named step (STEPS below). A failure prints `tier2: FAILED step=<name>` on stderr (the watchdog parses it from the run log), and
# `scripts/tier2.sh --only <name>` runs just that step (the watchdog re-runs the failing step on main's tip and bisects with it: scripts/tier2-revert.sh).

set -euo pipefail
cd "$(dirname "$0")/.."
STEPS="tier1 footprint-slow leanchecker-spec leanchecker-impl axioms nanoda e2e pool-conformance"
only=
case "${1:-}" in
  --only) only=${2:?usage: tier2.sh [--only <step>]}; case " $STEPS " in *" $only "*) ;; *) echo "tier2: unknown step $only (steps: $STEPS)" >&2; exit 2;; esac;;
  "") ;;
  *) echo "usage: tier2.sh [--only <step>]  (steps: $STEPS)" >&2; exit 2;;
esac
LEAN_PREFIX=$(lean --print-prefix)
cur=setup; exp=; cfg=
trap 'rc=$?; [ -z "$exp$cfg" ] || rm -f "$exp" "$cfg"; [ "$rc" = 0 ] || echo "tier2: FAILED step=$cur" >&2' EXIT
# Disk budget: print used/free at every step boundary, report per-step used GB in the job summary, and fail naming the culprit BEFORE "No space left on device"
# (the e2e leg once filled the runner: each leg copied the ~0.7 GB .lake and ran a nested Tier 1). DISK_MIN_FREE_MB (default 1500) is the floor at a boundary.
DISK_MIN_FREE_MB=${DISK_MIN_FREE_MB:-1500}; disk_prev=; disk_rows=
disk_used_mb() { df -Pm "$PWD" | awk 'NR==2{print $3}'; }
disk_free_mb() { df -Pm "$PWD" | awk 'NR==2{print $4}'; }
disk_culprit() { du -xsm "$PWD/.lake" "${TMPDIR:-/tmp}"/lung-* "${TMPDIR:-/tmp}"/tmp.* 2>/dev/null | LC_ALL=C sort -rn | awk 'NR<=3{printf "%s MB %s; ", $1, $2}'; }
disk_mark() {   # $1 = the step that just ended
  local used free; used=$(disk_used_mb); free=$(disk_free_mb)
  echo "tier2: disk after step $1: used ${used} MB, free ${free} MB (df -h: $(df -Ph "$PWD" | awk 'NR==2{print $3" used, "$4" free"}'))"
  disk_rows="$disk_rows| $1 | $(awk "BEGIN{printf \"%.2f\", $used/1024}") | $(awk "BEGIN{printf \"%.2f\", $free/1024}") |
"
  if [ "$free" -lt "$DISK_MIN_FREE_MB" ]; then
    echo "tier2: disk budget: only ${free} MB free after step $1 (floor ${DISK_MIN_FREE_MB}); biggest: $(disk_culprit)" >&2; exit 1
  fi
}
disk_summary() { [ -z "${GITHUB_STEP_SUMMARY:-}" ] || [ -z "$disk_rows" ] || printf '### Tier 2 disk use (CI runner)\n| after step | used GB | free GB |\n|---|---:|---:|\n%s' "$disk_rows" >> "$GITHUB_STEP_SUMMARY"; }
want() {
  [ -z "$disk_prev" ] || disk_mark "$disk_prev"
  cur=$1; disk_prev=
  if [ -z "$only" ] || [ "$only" = "$1" ]; then disk_prev=$1; return 0; fi
  return 1
}
echo "tier2: disk at start: $(df -Ph "$PWD" | awk 'NR==2{print $3" used, "$4" free"}')"

if want tier1; then LUNG_GATE_CACHE=off scripts/tier1.sh; fi   # the full set, never a cached gate (scripts/gate-cache.sh; scripts/test_gate_cache.sh pins this)
if want footprint-slow; then
  echo "tier2: footprint gate, process half (idle PSS-anon, extra PSS of a tool-using agent; scripts/fgate-slow.sh)"
  scripts/fgate-slow.sh --selftest
fi
if want leanchecker-spec; then
  echo "tier2: leanchecker --fresh LungSpec"
  lake env "$LEAN_PREFIX/bin/leanchecker" --fresh LungSpec
fi
if want leanchecker-impl; then
  echo "tier2: leanchecker --fresh Lung (implementation refinement proofs)"
  lake env "$LEAN_PREFIX/bin/leanchecker" --fresh Lung
fi
if want axioms; then
  echo "tier2: axiom gate"
  lake env lean --run scripts/AxiomGate.lean
fi
if want nanoda; then
  echo "tier2: external checker (nanoda) over the exported proof"
  exp=$(mktemp); cfg=$(mktemp)
  lake env "$LEAN_PREFIX/bin/leanexport" LungSpec Lung > "$exp"
  cat > "$cfg" <<JSON
{"export_file_path":"$exp","permitted_axioms":["propext","Classical.choice","Quot.sound","Lean.trustCompiler"],"unpermitted_axiom_hard_error":false,"nat_extension":true,"string_extension":true,"print_success_message":true}
JSON
  out=$("$LEAN_PREFIX/bin/nanoda_bin" "$cfg" 2>&1) || { echo "$out"; exit 1; }
  grep -q "with no typechecker errors" <<<"$out" || { echo "$out"; exit 1; }
  echo "$out" | sed -n 1p
fi
if want e2e; then
  echo "tier2: acceptance run, mock leg (scripts/test_e2e_bootstrap.sh: chief -> steward -> crew -> validate_gate -> PR, and the three FAIL twins)"
  scripts/test_e2e_bootstrap.sh
fi
# 7. The work-pool queue's port laws against a REAL Postgres+pgmq (pool/conformance.sh): it needs docker and a 700 MB image, so it runs only where the host says so (chef: LUNG_POOL_CONFORMANCE=on),
#    or by name (`scripts/tier2.sh --only pool-conformance`). Where it is off, this line says so: it is not a pass.
if want pool-conformance; then
  if [ "$only" = pool-conformance ] || [ "${LUNG_POOL_CONFORMANCE:-}" = on ]; then
    echo "tier2: pool conformance (pool/conformance.sh: the port laws against a real Postgres + pgmq in its own throwaway database, and against the interim git queue)"
    pool/conformance.sh pgmq
    pool/conformance.sh git
  else
    echo "tier2: pool-conformance NOT RUN on this host (set LUNG_POOL_CONFORMANCE=on where docker and the pgmq image are available: chef)"
  fi
fi
[ -z "$disk_prev" ] || disk_mark "$disk_prev"
disk_summary
cur=done
echo "tier2: ok"
