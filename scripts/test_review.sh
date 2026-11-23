#!/usr/bin/env bash
# Offline test (mock model, the real jail) of the reviewer's typed result channel (LungSpec.ReviewTool, docs/decisions/0031-the-reviewer.md), behind LUNG_REVIEWER=1:
# a reviewer is an ordinary solo agent whose run ends by calling `report_findings`, whose arguments are exactly a `ReviewWire` review; `lung-agent review JOURNAL` reads
# that call back out of the journal and prints ONE JSON line, {"verdict":...,"findings":[...]}, computed by the spec's reader (`verdictOfJournal`): a `fix` is
# `blocked`, notes only is `notes`, an empty list is `clean`, and a run that never made a valid report is `unreviewed` — never an approval. A malformed report is
# refused (its reason named) and the run goes on, so the reviewer's corrected report is the one that counts.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
export LUNG_ORIENT=0 LUNG_SKILLS=0   # hermetic: the AGENTS.md and skills on the path above TMPDIR are not an input of the prompt this test counts (the same pin as scripts/fgate.sh)
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: review: $1" >&2; cut -c1-300 "$T/out" >&2; exit 1; }
report() { printf '{"name":"report_findings","arguments":%s}' "$1"; }
reply() { local s=""; for c in "$@"; do s="${s:+$s,}$c"; done; printf '{"tool_calls":[%s]}' "$s"; }
replies() { local s=""; for r in "$@"; do s="${s:+$s,}$r"; done; printf '{"replies":[%s]}' "$s"; }
text() { printf '"%s"' "$1"; }
run() {  # run NAME REPLIES-JSON [ENV...]: a jailed reviewer on the mock; the exit code is in $T/rc
  local name=$1 R=$2; shift 2
  stopmock; rm -rf "$T/work-$name"; mkdir -p "$T/work-$name/docs"
  rm -rf "$T/bodies-$name"; mkdir -p "$T/bodies-$name"
  MOCK_BODIES="$T/bodies-$name" MOCK_LOG="$T/mock-$name.log" mock_serve "$R"
  rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    LUNG_JOURNAL="$T/j-$name" LUNG_WORKDIR="$T/work-$name" LUNG_PY_STATE="$T/state-$name" LUNG_JAIL_PROTECT=scripts "$@" \
    timeout 90 .lake/build/bin/lung-agent "Review the change." > "$T/out" 2>&1 || rc=$?
}
calls() { grep -c 'LLM call' "$T/out" || true; }
line() { LUNG_HOME="$T/home" LUNG_JOURNAL="$T/j-$1" .lake/build/bin/lung-agent review "$T/j-$1" 2>/dev/null; }
verdict() { python3 -c 'import json,sys; print(json.loads(sys.argv[1]).get("verdict"))' "$1"; }
findings() { python3 -c 'import json,sys; print(json.dumps(json.loads(sys.argv[1]).get("findings")))' "$1"; }
FIX='{"findings":[{"declaration":"delivery_reopens","severity":"fix","why":"the docstring says the code does not"}]}'
NOTE='{"findings":[{"declaration":"verdict_mono_of_add","severity":"note","why":"the name could say where the order comes from"}]}'
BAD='{"findings":[{"declaration":"d","severity":"high","why":"w"}]}'
FIXED='{"findings":[{"declaration":"d","severity":"fix","why":"now corrected"}]}'
EMPTY='{"findings":[]}'
# A: ONE fix -> blocked, and the finding is in the line, whole
run A "$(replies "$(reply "$(report "$FIX")")" "$(text never)")" LUNG_REVIEWER=1
L=$(line A)
[ "$(calls)" = 1 ] && [ "$(verdict "$L")" = blocked ] \
  && [ "$(findings "$L")" = '[{"declaration": "delivery_reopens", "severity": "fix", "why": "the docstring says the code does not"}]' ] && ran_case \
  || fail "A: a reported fix is not blocked with its finding: $L"
# B: notes only -> notes
run B "$(replies "$(reply "$(report "$NOTE")")" "$(text never)")" LUNG_REVIEWER=1
L=$(line B)
[ "$(calls)" = 1 ] && [ "$(verdict "$L")" = notes ] && ran_case || fail "B: notes only is not notes: $L"
# C: an empty list -> clean
run C "$(replies "$(reply "$(report "$EMPTY")")" "$(text never)")" LUNG_REVIEWER=1
L=$(line C)
[ "$(calls)" = 1 ] && [ "$(verdict "$L")" = clean ] && [ "$(findings "$L")" = '[]' ] && ran_case || fail "C: an empty report is not clean: $L"
# D: a MALFORMED report (a severity that is neither fix nor note) is refused, the reason named; the run goes on and the reviewer's valid report is the one that counts
run D "$(replies "$(reply "$(report "$BAD")")" "$(reply "$(report "$FIXED")")" "$(text never)")" LUNG_REVIEWER=1
L=$(line D)
[ "$(calls)" = 2 ] && grep -q "report_findings refused: severity must be fix or note" "$T/j-D" && [ "$(verdict "$L")" = blocked ] \
  && [ "$(findings "$L")" = '[{"declaration": "d", "severity": "fix", "why": "now corrected"}]' ] && ran_case \
  || fail "D: the malformed report was accepted, or its refusal did not leave the run going: $L"
# E: a run that never reports -> unreviewed (whatever its prose says: the reader reads no prose)
run E "$(replies "$(text 'I reviewed it and everything is fine')" "$(text never)")" LUNG_REVIEWER=1
L=$(line E)
[ "$(verdict "$L")" = unreviewed ] && [ "$(findings "$L")" = '[]' ] && ran_case || fail "E: a run with no report is not unreviewed: $L"
# F: OFF (no LUNG_REVIEWER): the tool is not in the profile, the reviewer's text is not in the request, and the run ends as it always did
run F "$(replies "$(reply "$(report "$EMPTY")")" "$(text 'the final words')" "$(text never)")"
[ "$(calls)" = 2 ] && grep -q "report from agent: the final words" "$T/out" && ran_case \
  || fail "F: with the switch off the run changed"
# F2: OFF and a model that calls `report_findings` anyway: the run's profile had no such tool, so the machine recorded that call with tool number 0 and the
# journal records NO report — the words are in the journal and they approve nothing (the reader reads the machine's record, not the text)
[ "$(verdict "$(line F)")" = unreviewed ] && [ "$(findings "$(line F)")" = '[]' ] && grep -q 'report_findings' "$T/j-F" && ran_case \
  || fail "F2: a call to a tool the run did not have was read as a report: $(line F)"
# H: LUNG_REVIEWER and LUNG_OUTCOMES both set: a run ends with ONE tool, the report (`LungSpec.ReviewTool.outcomesOn`), so the profile has no `finish` and the
# report is what ends the run
run H "$(replies "$(reply "$(report "$EMPTY")")" "$(text never)")" LUNG_REVIEWER=1 LUNG_OUTCOMES=1
[ "$(calls)" = 1 ] && [ "$(verdict "$(line H)")" = clean ] && ran_case || fail "H: with both switches on the report did not end the run: $(line H)"
# G: the switch really adds the tool and the text (read from what the provider was shown), and only those
# what the provider was SHOWN: the tool list and the system text, read from the request bodies (a tool the model called appears in the history of a later
# request whatever the switch says, so the check is on `tools` and on the system message, not on the whole body)
python3 - "$T/bodies-A/1.json" "$T/bodies-F/1.json" <<'PY' && ran_case || fail "G: the reviewer's tool list or system text is not what the switch says"
import json, sys
on, off = (json.load(open(p)) for p in sys.argv[1:3])
names_on = [t["function"]["name"] for t in on["tools"]]
names_off = [t["function"]["name"] for t in off["tools"]]
sys_on = [m["content"] for m in on["messages"] if m["role"] == "system"][0]
sys_off = [m["content"] for m in off["messages"] if m["role"] == "system"][0]
assert names_on == names_off + ["report_findings"], names_on
assert "finish" not in names_on, names_on
assert "report_findings" not in sys_off and "REVIEWER." not in sys_off
assert sys_on.startswith(sys_off), "the system text is not the run's own, with the reviewer's note after it"
assert "REVIEWER. You end the run by calling the `report_findings` tool" in sys_on
PY
ran_done test_review
echo "reviewer's typed result (LUNG_REVIEWER=1): report_findings ends the run and lung-agent review JOURNAL prints one JSON line; a fix is blocked, notes-only is notes, an empty list is clean, a malformed report is refused and retried, a run that never reports is unreviewed, a call to a tool the run did not have approves nothing, and off, nothing changes: ok"
