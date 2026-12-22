#!/usr/bin/env bash
# Offline test (mock model) of provider overflow recovery in `lung-agent` (decision 0004): the provider refuses a prompt that is too big;
# the agent believes it, lowers its own limit to three quarters of the context it sent, elides, and the run finishes. The context
# grows through real tool results (the python tool), so the overflow comes from a real long run.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
# The context grows through the python tool, which runs in a bubblewrap jail. Without a usable jail the tool answers with an error of a few
# characters, the context never grows, and the overflow never comes: say that, instead of failing for a reason that looks like a recovery bug.
bwrap --ro-bind / / true 2>/dev/null && ran_case || { echo "tier1: overflow recovery needs a usable bubblewrap (the python tool's jail; on Ubuntu 24.04 set kernel.apparmor_restrict_unprivileged_userns=0)" >&2; exit 1; }
# hermetic: --no-orient --no-skills so the AGENTS.md and skills on the path above TMPDIR are not an input of the prompt this test counts (the same pin as scripts/fgate.sh)
log=$(mktemp); out=$(mktemp); T=$(mktemp -d)
call='{"tool_calls":[{"name":"python","arguments":{"code":"print(\"x\" * 1500)"}}]}'
# Distinct adjacent observations must still grow the wire context.
other='{"tool_calls":[{"name":"python","arguments":{"code":"print(\"y\" * 1500)"}}]}'
FIN='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["All done."]}}]}'
MOCK_LOG=$log mock_serve "{\"overflow_over_chars\": 11000, \"replies\": [$call,$other,$call,$other,$call,$other,$call,$other,$call,$other,$FIN]}"
trap 'kill $srv 2>/dev/null; rm -rf "$log" "$out" "$T"' EXIT
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" \
  LUNG_JOURNAL="$T/j" timeout 90 .lake/build/bin/lung-agent --no-orient --no-skills "Print some pages." > "$out" 2>&1 || true
if grep -q "overflow" "$log" && grep -q "epoch 1" "$out" && grep -q "report from agent: \[done with assumptions: All done.\]" "$out"; then
  echo "overflow recovery: refused once, recovered, finished: ok"; ran_case
else
  echo "tier1: overflow recovery failed" >&2; cat "$out" >&2; cat "$log" >&2; exit 1
fi
ran_done test_overflow
