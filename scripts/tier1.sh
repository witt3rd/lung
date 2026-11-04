#!/usr/bin/env bash
# Tier 1 (pre-landing gate): incremental build, zero warnings, no forbidden tokens, spec lock respected,
# and every quick ratchet (symbol gate, generated-C gate, closure gate incl. handler mass, ledger gate). Run from the repo root.
set -euo pipefail
cd "$(dirname "$0")/.."

# 1. Forbidden constructs anywhere in Lean sources (AGENTS.md "spec lock").
#    Comments are allowed to mention them only on lines marked `-- tier1-allow`.
bad=$(grep -rnE '\b(sorry|admit|axiom|unsafe|implemented_by|csimp)\b' \
        --include='*.lean' spec impl | grep -v 'tier1-allow' || true)
if [ -n "$bad" ]; then
  echo "tier1: forbidden construct(s):" >&2; echo "$bad" >&2; exit 1
fi

# 2. Build; warningAsError is set in lakefile.toml, so any warning fails.
lake build Lung LungSpec lung-agent lung-sim lung-check skeleton

# 2b. The obligation ledger (decision 0007): named theorems exist; proved may only rise, open may only fall. Renders docs/proof-ledger.md.
lake env lean --run scripts/LedgerGate.lean
# the gate can fail: against a baseline claiming more proved than exist it must exit non-zero (check-failure-modes, test 2)
printf 'proved 9999\nopen 0\n' > /tmp/lung-ledger-impossible.txt
if lake env lean --run scripts/LedgerGate.lean --baseline /tmp/lung-ledger-impossible.txt >/dev/null 2>&1; then echo "tier1: the ledger gate cannot fail" >&2; exit 1; fi

# 2c. The quick ratchets (moved here from Tier 2: a PR that raises one must fail BEFORE it merges, not turn main red afterwards). Each has a negative self-test.
#     Every one of these runs in seconds on the .olean/IR the build above just produced; the slow assurance checks (leanchecker, axiom gate, nanoda) stay in Tier 2.
echo "tier1: C substrate symbol gate"
# denied_in DENYLIST: the symbols the substrate objects import that the list denies (empty = clean)
denied_in() { for o in .lake/build/substrate/*.o; do nm -u "$o" | awk '{print $2}' | grep -xFf <(grep -v '^#' "$1") || true; done; }
denied=$(denied_in scripts/symbols.deny)
[ -z "$denied" ] || { echo "tier1: denied symbol(s) imported by the substrate:" >&2; echo "$denied" >&2; exit 1; }
# the gate can fail: a deny list naming a symbol the objects really import must reject them
imported=$(nm -u .lake/build/substrate/http.o | awk '{print $2}' | head -1)
printf '%s\n' "$imported" > /tmp/lung-symbols-impossible.deny
[ -n "$imported" ] && [ -n "$(denied_in /tmp/lung-symbols-impossible.deny)" ] || { echo "tier1: the symbol gate cannot fail" >&2; exit 1; }
echo "tier1: generated-C gate (the machine; allocation sites, indirect calls, refcount ops may only fall; no panic path)"
python3 scripts/cgate.py   # its own negative self-tests (zero baseline, a panic site, reachability) run inside
# the allocation debt is visible and cannot be raised quietly (negative self-tests on synthetic baselines, like the handler-mass ones below):
#  a baseline with no alloc_target fails; a target above the baseline fails; above-target prints "alloc sites are N above target" on every run;
#  a re-base (--rebase, --write) with no target is refused and writes nothing; --write refuses a rise; a baseline raise with a target is accepted.
cgb=$(mktemp); trap 'rm -f "$cgb" "$cgb.orig"' EXIT
ceil=$(awk '/^LungSpec/ {split($3,a,"="); s+=a[2]} END{print s}' scripts/cgate-baseline.txt)
cg_tgt() { { grep -v '^alloc_target' scripts/cgate-baseline.txt | sed '1q'; [ -z "${1:-}" ] || echo "alloc_target $1"; grep -v '^#\|^alloc_target' scripts/cgate-baseline.txt; } > "$cgb"; }
cg_tgt
if python3 scripts/cgate.py --baseline "$cgb" >/dev/null 2>&1; then echo "tier1: the generated-C gate accepts a baseline with no alloc_target" >&2; exit 1; fi
cg_tgt $((ceil + 1))
if python3 scripts/cgate.py --baseline "$cgb" >/dev/null 2>&1; then echo "tier1: the generated-C gate accepts an alloc_target above its baseline" >&2; exit 1; fi
cg_tgt $((ceil - 1))
python3 scripts/cgate.py --baseline "$cgb" | grep -q "alloc sites are [0-9]* above target" || { echo "tier1: the generated-C gate does not print alloc sites above target" >&2; exit 1; }
cg_tgt $ceil
if python3 scripts/cgate.py --baseline "$cgb" | grep -q "above target"; then echo "tier1: the generated-C gate prints a debt with no debt" >&2; exit 1; fi
cg_tgt; cp "$cgb" "$cgb.orig"
for flag in --rebase --write; do
  if python3 scripts/cgate.py --baseline "$cgb" $flag >/dev/null 2>&1 || ! cmp -s "$cgb" "$cgb.orig"; then echo "tier1: the generated-C gate re-bases ($flag) without a target" >&2; exit 1; fi
done
#  a baseline one allocation too low is a raise: --write refuses it (nothing written), --rebase with a target accepts it
cg_tgt $((ceil - 1)); sed -i '0,/^LungSpec\/Agent /s/alloc=[0-9]*/alloc=0/' "$cgb"; cp "$cgb" "$cgb.orig"
if python3 scripts/cgate.py --baseline "$cgb" --write >/dev/null 2>&1 || ! cmp -s "$cgb" "$cgb.orig"; then echo "tier1: the generated-C gate --write accepts a raise" >&2; exit 1; fi
python3 scripts/cgate.py --baseline "$cgb" --rebase >/dev/null && python3 scripts/cgate.py --baseline "$cgb" >/dev/null || { echo "tier1: the generated-C gate cannot --rebase a raise that has a target" >&2; exit 1; }
echo "tier1: in-place update gate (reset/reuse vs fresh allocation per state update; scripts/fbip.py)"
python3 scripts/fbip.py
echo "tier1: closure gate (what main executes; the unverified set and the handler mass may only shrink)"
cg_out=$(mktemp); cb=$(mktemp); trap 'rm -f "$cg_out" "$cb" "$cb.orig" "$cgb" "$cgb.orig"' EXIT
lake env lean --run scripts/ClosureGate.lean | tee "$cg_out"
# Every self-test below builds its synthetic baselines from the MEASURED handler mass (printed by the run above), never from the committed
# baseline: a stale committed baseline (a PR lowered the mass without a --write) must not turn a self-test into a false "cannot fail".
hm=$(sed -n 's/^closure gate: handler mass measured //p' "$cg_out")
[ -n "$hm" ] || { echo "tier1: the closure gate did not print the measured handler mass" >&2; exit 1; }
# synthetic baseline: the committed one with handler_mass set to $1 and handler_mass_target set to $2 (omitted: no target line)
synth() { { grep -v '^handler_mass' scripts/closure-baseline.txt; echo "handler_mass $1"; [ -z "${2:-}" ] || echo "handler_mass_target $2"; } > "$cb"; }
# the gate can fail: against an empty baseline every module is new unverified code (docs/studies/check-failure-modes.md, test 2)
if lake env lean --run scripts/ClosureGate.lean --baseline /nonexistent >/dev/null 2>&1; then echo "tier1: the closure gate cannot fail" >&2; exit 1; fi
# ... and the handler-mass ratchet in particular: a baseline one node below the MEASURED mass must reject it (this is the check PR 10 slipped past Tier 1)
synth $((hm - 1)) $((hm - 1))
if lake env lean --run scripts/ClosureGate.lean --baseline "$cb" >/dev/null 2>&1; then echo "tier1: the handler-mass ratchet cannot fail" >&2; exit 1; fi
# a stale baseline (above the measured mass) is a notice, not a failure, and the notice is printed; a baseline at the mass prints none
synth $((hm + 7)) $hm
lake env lean --run scripts/ClosureGate.lean --baseline "$cb" | grep -q "baseline is 7 above the measured mass: run --write" || { echo "tier1: the closure gate does not notice a stale baseline" >&2; exit 1; }
lake env lean --run scripts/ClosureGate.lean --baseline "$cb" >/dev/null 2>&1 || { echo "tier1: the closure gate fails on a stale baseline (it must only notice)" >&2; exit 1; }
synth $hm $hm
if lake env lean --run scripts/ClosureGate.lean --baseline "$cb" | grep -q "above the measured mass"; then echo "tier1: the closure gate notices a stale baseline that is not stale" >&2; exit 1; fi
# the handler-mass debt is visible and cannot be raised quietly (negative self-tests on synthetic baselines):
#  a baseline without a target fails; a target below the mass prints "handler mass is N above target"; a target at the mass prints nothing.
synth $hm
if lake env lean --run scripts/ClosureGate.lean --baseline "$cb" >/dev/null 2>&1; then echo "tier1: the closure gate accepts a handler_mass with no target" >&2; exit 1; fi
synth $hm $((hm - 1))
lake env lean --run scripts/ClosureGate.lean --baseline "$cb" | grep -q "handler mass is [0-9]* above target" || { echo "tier1: the closure gate does not print handler mass above target" >&2; exit 1; }
synth $hm $hm
if lake env lean --run scripts/ClosureGate.lean --baseline "$cb" | grep -q "above target"; then echo "tier1: the closure gate prints a debt with no debt" >&2; exit 1; fi
#  a re-base (--write) with no target recorded is refused and writes nothing
grep -v '^handler_mass_target' scripts/closure-baseline.txt > "$cb"; cp "$cb" "$cb.orig"
if lake env lean --run scripts/ClosureGate.lean --baseline "$cb" --write >/dev/null 2>&1 || ! cmp -s "$cb" "$cb.orig"; then echo "tier1: the closure gate re-bases without a target" >&2; exit 1; fi

# 2d. "proved" means proved about code the binary runs: the reached-by-lung-agent column, the demotion, the wording, the bridges (offline)
scripts/test_ledger_reach.sh

# 3. Offline self-tests: the provider-error classification table against recorded substrate errors.
.lake/build/bin/lung-check     # the ports' conformance suites (journal, inbox, verifier) incl. two broken backends each must reject; provider-error classification; the python executor; stream folding

# 3b. The C journal substrate against its contract (docs/trust-boundary.md): fault injection on the real journal.c, plus a negative self-test (nine mutants must be caught).
scripts/test_substrate.sh

# 4. Scale smoke: 20,000 real agents against a mock LLM must all finish.
.lake/build/bin/lung-sim --swarm 20000 3

# 5. Behavioural smoke of the fleet pieces: the watchdog ends hung agents, ingress routing is total.
.lake/build/bin/lung-sim --watchdog 1000
.lake/build/bin/lung-sim --ingress 100000
.lake/build/bin/lung-sim --speculate 900

# 6. "A crew member cannot start crew": a process at fleet depth >= 2 refuses steward mode (chief 0, steward 1, crew 2) (no recursion, whatever its
#    environment says). A recursive steward once created hundreds of worktrees before this guard existed.
depth_out=$(LUNG_ROLE=steward LUNG_DEPTH=2 LUNG_JOURNAL=/tmp/tier1-depth.journal .lake/build/bin/lung-agent "hi" 2>&1 || true)
if printf '%s' "$depth_out" | grep -q "cannot be a steward"; then
  echo "depth guard: a crew member cannot be a steward: ok"
else
  echo "tier1: the fleet depth guard is missing" >&2; exit 1
fi

# 7. The call breaker: a hard machine-wide ceiling on model calls (a recursive steward once made 585+ paid calls).
scripts/test_breaker.sh
# 7b. The limits: window from the environment, then the provider, then a fallback; caps derived; no max_tokens invented.
scripts/test_limits.sh

# 8. Provider overflow is recovered from (mock model, offline).
scripts/test_overflow.sh

# 9. Streaming (mock model, offline): a long streamed reply arrives whole; a cut-off reply is reported.
scripts/test_stream.sh

# 10. The chief (mock model, file and gh-shim ledgers, stub members): verified path, keyed hold, refusal of a vague ask.
scripts/test_core.sh
scripts/test_core_recover.sh
scripts/test_core_steer.sh
scripts/test_core_gate.sh
scripts/test_core_chief.sh
scripts/test_host.sh
scripts/test_heartbeat.sh   # liveness by heartbeat (decision 0010): a killed, wedged, crashed or beat-less member is dead and never idle; ls exits non-zero; the assertion rejects blind observers
scripts/test_core_steward.sh
scripts/test_githook.sh
scripts/test_cli.sh

# 11. Instructions: stacked AGENTS.md along the path tree, skills discovered along it (mock model, offline).
scripts/test_instructions.sh

# 12. Models resolved per role in one place; drift reported (mock model, offline).
scripts/test_models.sh
# 12b. One mock server plays four roles (by_model script): chief, steward, crew and judge get different scripted replies on one port (offline).
scripts/test_mock_models.sh

# 13. Steering: a durable inbox read at the next boundary; steer_task (mock model, stub crew, offline).
scripts/test_steer.sh

# 14. The journal head is signed; cut-back, rewritten and wrong-key journals are refused (mock model, offline).
scripts/test_journal_sig.sh

# 15. The protected set (scripts/protected-paths.txt, read by scripts/protected-set.sh): every class fails a fixture diff, a docs-only diff passes (offline, scratch repo).
scripts/test_protected_set.sh
# 16. scripts/tier2-revert.sh: opens a revert PR only when tier2 fails; dry run, re-run, conflict and off-main sha handled (local bare remote, gh shim).
scripts/test_tier2_revert.sh
# 16b. scripts/land: two PRs that rewrite the same baseline land one after the other with no manual step; a worsening baseline, a code conflict and a failing Tier 1 stop; a second lander waits (local bare remote, gh shim).
scripts/test_land.sh
# 17. scripts/deliver-pr: pushes the branch and opens one PR only with LUNG_PR_WRITE=1; off prints the command (local bare remote, gh shim).
scripts/test_deliver_pr.sh
# 18. scripts/validate_gate: a PASS needs protected-set clean, Tier 1 green on a clean checkout of the sha and the judge's PASS; each fails closed (scratch repo, stub tier1 and judge, offline).
scripts/test_validate_gate.sh

# 17. scripts/task's crew seams: launcher prefix, configured binary, task ids <request>-t<n>; a mock crew commits on a branch in a scratch clone (offline).
scripts/test_task.sh

echo "tier1: ok"
