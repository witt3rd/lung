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
lake build Lung LungSpec lung-agent skeleton

# 3. Offline self-tests: the provider-error classification table against recorded substrate errors.
.lake/build/bin/lung-agent --selftest

# 4. Scale smoke: 20,000 real agents against a mock LLM must all finish.
.lake/build/bin/lung-agent --swarm 20000 3

# 5. Behavioural smoke of the fleet pieces: the watchdog ends hung agents, ingress routing is total.
.lake/build/bin/lung-agent --watchdog 1000
.lake/build/bin/lung-agent --ingress 100000
.lake/build/bin/lung-agent --speculate 900

echo "tier1: ok"
