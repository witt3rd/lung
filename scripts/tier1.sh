#!/usr/bin/env bash
# Tier 1 (pre-landing gate, target < 60 s): incremental build, zero warnings,
# no forbidden tokens, spec lock respected. Run from the repo root.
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
scripts/test_core_steward.sh
scripts/test_githook.sh
scripts/test_cli.sh

# 11. Instructions: stacked AGENTS.md along the path tree, skills discovered along it (mock model, offline).
scripts/test_instructions.sh

# 12. Models resolved per role in one place; drift reported (mock model, offline).
scripts/test_models.sh

# 13. Steering: a durable inbox read at the next boundary; steer_task (mock model, stub crew, offline).
scripts/test_steer.sh

# 14. The journal head is signed; cut-back, rewritten and wrong-key journals are refused (mock model, offline).
scripts/test_journal_sig.sh

echo "tier1: ok"
