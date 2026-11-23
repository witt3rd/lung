#!/usr/bin/env bash
# Offline test (mock model, stub crew): a steer is a durable inbox item read at the member's next boundary.
#  A. the driver drains its inbox and hands the item to the agent, which carries on instead of stopping;
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
serve() { MOCK_LOG=/dev/null mock_serve "$1"; }
# A
mkdir -p "$T/inbox"; echo "use the blue one" > "$T/inbox/1-1.msg"
serve '{"delay_ms": 200, "replies": ["first answer", {"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["second answer after the steer"]}}]}]}'
LUNG_INBOX="$T/inbox" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/ja" \
  LUNG_CALLS_PER_HOUR=1000 timeout 60 .lake/build/bin/lung-agent "Work." > "$T/outA" 2>&1 || true
kill $srv 2>/dev/null || true
grep -q "report from agent: \[done with assumptions: second answer after the steer\]" "$T/outA" && grep -q "use the blue one" "$T/ja" && [ -f "$T/inbox/done/1-1.msg" ] \
  && ran_case || { echo "tier1: the inbox item did not reach the agent" >&2; cat "$T/outA" >&2; exit 1; }
ran_done test_steer
echo "steer: an inbox item reaches the agent at its next boundary: ok"
