#!/usr/bin/env bash
# The command line of `lung-agent` (what no other test reaches): `auth status` says plainly when there is no login, `--recover` refuses a journal that does not exist, and an unknown run with no
# model answers with a typed failure, not a crash; `--output-format ndjson` streams valid JSON-per-line events (and no plain-text report on stdout) across runs, `--continue`, and `--recover`, and invalid `--output-format` values are refused fail-closed.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
H=$(mktemp -d); srv=""; trap 'kill ${srv:-} 2>/dev/null || true; rm -rf "$H"' EXIT
export LUNG_HOME="$H"
must_fail "auth status without a login" .lake/build/bin/lung-agent auth status   # fails AND says why; a refused or missing binary is not that failure (.land/tool/lib/ran.sh)
out=$(.lake/build/bin/lung-agent auth status 2>&1 || true)
grep -q "no copilot login" <<<"$out" && ran_case || { echo "tier1: cli: auth status must say there is no login: $out" >&2; exit 1; }
out=$(.lake/build/bin/lung-agent auth bogus 2>&1 || true)
grep -q "usage: lung-agent auth" <<<"$out" && ran_case || { echo "tier1: cli: an unknown auth verb must print usage" >&2; exit 1; }
must_fail "recovering a journal that does not exist" .lake/build/bin/lung-agent --recover "$H/nope.journal"
out=$(.lake/build/bin/lung-agent --version 2>&1)
[ "$out" = "lung-agent inbox-envelope/1" ] && ran_case || { echo "tier1: cli: --version must print the capability line and start nothing: $out" >&2; exit 1; }   # a unit's pre-step checks it before filing a stop (docs/queue.md)

# Invalid / missing `--output-format` values are refused fail-closed with exit 2 and usage line
must_fail "unknown --output-format" .lake/build/bin/lung-agent --output-format bogus --version
grep -q "usage: lung-agent --output-format text|ndjson (got: bogus)" <<<"$MUST_FAIL_ERR" && ran_case || { echo "tier1: cli: invalid --output-format must print usage with value: $MUST_FAIL_ERR" >&2; exit 1; }
must_fail "missing --output-format value" .lake/build/bin/lung-agent --output-format
grep -q "usage: lung-agent --output-format text|ndjson (missing value)" <<<"$MUST_FAIL_ERR" && ran_case || { echo "tier1: cli: missing --output-format value must print usage: $MUST_FAIL_ERR" >&2; exit 1; }

# Offline process-boundary tests for `--output-format ndjson` (run, `--continue`, `--recover`)
MOCK_LOG="$H/mock.log" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]},{"text":"continued ok","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
env_() { env LUNG_HOME="$H/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$H" LUNG_PY_STATE="$H/state" "$@"; }

check_ndjson_file() {
  local f=$1 expected_last=$2
  python3 - "$f" "$expected_last" <<'PY'
import json, sys
path, exp_last = sys.argv[1], sys.argv[2]
with open(path, "r", encoding="utf-8") as fh:
    lines = [ln.rstrip("\n") for ln in fh]
assert lines, f"expected non-empty NDJSON stdout in {path}"
objs = [json.loads(ln) for ln in lines]
types = [o["type"] for o in objs]
assert all(isinstance(t, str) and t for t in types), f"missing type in {objs}"
assert types[-1] == exp_last, f"expected final event {exp_last}, got {types}"
PY
}

# 1. Normal session run with tool call + finish under `--output-format ndjson`
env_ LUNG_JOURNAL="$H/j1" timeout 60 .lake/build/bin/lung-agent --session --output-format ndjson "Compute." > "$H/out1.stdout" 2> "$H/out1.stderr" && ran_case || { echo "tier1: cli: --output-format ndjson run failed" >&2; cat "$H/out1.stderr" >&2; exit 1; }
check_ndjson_file "$H/out1.stdout" "turn_end" && ran_case || { echo "tier1: cli: invalid ndjson stdout on run" >&2; cat "$H/out1.stdout" >&2; exit 1; }
grep -q "report from agent" "$H/out1.stdout" && { echo "tier1: cli: ndjson stdout must not include plain-text report" >&2; exit 1; } || ran_case

# 2. `--continue` under `--output-format ndjson` emits only the new turn (turn 2), no replay of turn 1
env_ timeout 60 .lake/build/bin/lung-agent --session --output-format ndjson --continue "$H/j1" --message "More." > "$H/out2.stdout" 2> "$H/out2.stderr" && ran_case || { echo "tier1: cli: --output-format ndjson --continue failed" >&2; cat "$H/out2.stderr" >&2; exit 1; }
check_ndjson_file "$H/out2.stdout" "turn_end" && ran_case || { echo "tier1: cli: invalid ndjson stdout on --continue" >&2; cat "$H/out2.stdout" >&2; exit 1; }
python3 - "$H/out2.stdout" <<'PY' && ran_case || { echo "tier1: cli: --continue ndjson must start at turn 2 without replaying turn 1" >&2; cat "$H/out2.stdout" >&2; exit 1; }
import json, sys
objs = [json.loads(ln) for ln in open(sys.argv[1], encoding="utf-8")]
assert objs[0] == {"type": "turn_start", "turn": 2}, objs[0]
assert all(o.get("turn") == 2 for o in objs), objs
PY

# 3. `--recover` under `--output-format ndjson` after crash settles in-flight call as aborted without re-emitting prior events
env_ LUNG_JOURNAL="$H/j2" timeout 60 .lake/build/bin/lung-agent --output-format ndjson --test-crash-after 2 "Crash." > "$H/out3a.stdout" 2> "$H/out3a.stderr" && { echo "tier1: cli: expected simulated crash" >&2; exit 1; } || ran_case
env_ timeout 60 .lake/build/bin/lung-agent --output-format ndjson --recover "$H/j2" > "$H/out3b.stdout" 2> "$H/out3b.stderr" && ran_case || { echo "tier1: cli: --output-format ndjson --recover failed" >&2; cat "$H/out3b.stderr" >&2; exit 1; }
check_ndjson_file "$H/out3b.stdout" "turn_end" && ran_case || { echo "tier1: cli: invalid ndjson stdout on --recover" >&2; cat "$H/out3b.stdout" >&2; exit 1; }
python3 - "$H/out3b.stdout" <<'PY' && ran_case || { echo "tier1: cli: --recover ndjson must emit aborted turn_end and no turn_start" >&2; cat "$H/out3b.stdout" >&2; exit 1; }
import json, sys
objs = [json.loads(ln) for ln in open(sys.argv[1], encoding="utf-8")]
types = [o["type"] for o in objs]
assert "turn_start" not in types, objs
assert objs[-1] == {"type": "turn_end", "turn": 1, "outcome": "aborted", "reason": None}, objs[-1]
PY

ran_done test_cli
echo "cli: auth status, usage refusals, and --output-format ndjson streaming: ok"
