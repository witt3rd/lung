#!/usr/bin/env bash
# Offline test (mock model, stub crew): a steer is a durable inbox item read at the member's next boundary.
#  A. the driver drains its inbox and hands the item to the agent, which carries on instead of stopping;
#  B. a steward's steer_task reaches a running crew member (and is refused once it is not running).
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
serve() { MOCK_LOG=/dev/null mock_serve "$1"; }
# A
mkdir -p "$T/inbox"; echo "use the blue one" > "$T/inbox/1-1.msg"
serve '{"delay_ms": 200, "replies": ["first answer", "second answer after the steer"]}'
LUNG_INBOX="$T/inbox" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/ja" \
  LUNG_CALLS_PER_HOUR=1000 timeout 60 .lake/build/bin/lung-agent "Work." > "$T/outA" 2>&1 || true
kill $srv 2>/dev/null || true
grep -q "report from agent: second answer after the steer" "$T/outA" && grep -q "use the blue one" "$T/ja" && [ -f "$T/inbox/done/1-1.msg" ] \
  && ran_case || { echo "tier1: the inbox item did not reach the agent" >&2; cat "$T/outA" >&2; exit 1; }
# B
cat > "$T/crew" <<'CREW'   # hermetic-ok: text the stub crew prints, never opened. The item is an ENVELOPE (decision 0016): the stub reads the payload, the text after the header's blank line.
#!/usr/bin/env bash
for i in $(seq 1 150); do f=$(ls "$LUNG_INBOX"/*.msg 2>/dev/null | sed -n 1p); [ -n "$f" ] && break; sleep 0.2; done
echo "task: worktree /tmp/none"   # hermetic-ok: printed text
echo "got: $(sed '1,/^$/d' "$f")"
echo "task: committed on agent/t1"
CREW
chmod +x "$T/crew"
serve '{"delay_ms": 800, "replies": [{"tool_calls":[{"name":"delegate","arguments":{"goal":"g","done_when":"d","delivery":"branch","autonomy":"edit","files":"docs/x.md"}}]},{"tool_calls":[{"name":"steer_task","arguments":{"task":1,"message":"switch to blue"}}]},{"tool_calls":[{"name":"list_tasks"}]},{"tool_calls":[{"name":"read_task","arguments":{"task":1}}]},{"tool_calls":[{"name":"steer_task","arguments":{"task":1,"message":"too late"}}]},{"tool_calls":[{"name":"stop_task","arguments":{"task":1}}]},"done"]}'
LUNG_ROLE=steward LUNG_MAX_TASKS=2 LUNG_REPO="$PWD" LUNG_TASK_VALIDATE_CMD="$PWD/scripts/validate" LUNG_LAND_CMD="$PWD/scripts/land-direct" LUNG_DELIVER_CMD="$PWD/scripts/deliver-pr" LUNG_CREW_CMD="$T/crew" LUNG_FLEET_DIR="$T/fleet" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock \
  LUNG_API_KEY=x LUNG_JOURNAL="$T/jb" LUNG_CALLS_PER_HOUR=1000 timeout 90 .lake/build/bin/lung-agent "Run the task." > "$T/outB" 2>&1 || true
kill $srv 2>/dev/null || true
grep -q "steer queued for task 1" "$T/outB" && grep -q "got: switch to blue" "$T/fleet/queue.journal" && grep -q "only a running crew member can be steered" "$T/outB" \
  && ran_case || { echo "tier1: steer_task failed" >&2; cat "$T/outB" >&2; tail -3 "$T/fleet/queue.journal" >&2; exit 1; }
ran_done test_steer
echo "steer: an inbox item reaches the agent at its next boundary; steer_task reaches a running crew member and is refused after: ok"
