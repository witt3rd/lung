#!/usr/bin/env bash
# Offline test (mock model, the real jail) of the first-write stop (LungSpec.Feasibility.writeBlock, LungSpec.Refusal.writeStop): a task that named no files (discover mode) is checked at its FIRST
# WRITE: the jail refuses a write under a read-only path with "Read-only file system", the harness reads the path from a STRUCTURED failure (the strike's uncaught exception, or a command that exited
# non-zero) and ends the run with a typed, plain-words blocked(readOnlyPath ...): no further model call is made. TEXT THAT MERELY QUOTES THE WORDS (a doc or a log that was read and printed, a command
# that exited 0, another exception) never stops a run. A write elsewhere goes on as before; a mixed batch keeps the good edit it made first. `lung-agent --recover` refuses to resume a stopped run.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: write stop: $1" >&2; cat "$T/out" >&2; exit 1; }
jstr() { python3 -c 'import json,sys; print(json.dumps(sys.argv[1]))' "$1"; }
call() { printf '{"tool_calls":[{"name":"python","arguments":{"code":%s}}]}' "$(jstr "$1")"; }
fin() { printf '{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":[%s]}}]}' "$(jstr "$1")"; }
run() {  # run NAME REPLIES-JSON: a jailed coder (scripts and spec read-only) on the mock
  local name=$1 R=$2
  stopmock; rm -rf "$T/work-$name"; mkdir -p "$T/work-$name/scripts" "$T/work-$name/docs" "$T/work-$name/spec"; echo old > "$T/work-$name/scripts/f"
  MOCK_LOG="$T/mock-$name.log" mock_serve "$R"
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    LUNG_JOURNAL="$T/j-$name" LUNG_WORKDIR="$T/work-$name" LUNG_PY_STATE="$T/state-$name" LUNG_JAIL_PROTECT=scripts:spec \
    timeout 90 .lake/build/bin/lung-agent "Fix it." > "$T/out" 2>&1 || true
}
# A: python writes a good file, then a read-only one: the run ends at the second, with no further model call
run A "{\"replies\":[$(call 'open("docs/ok.md","w").write("good")
open("scripts/x.sh","w").write("bad")'),\"this reply must never be asked for\"]}"
[ "$(grep -c 'LLM call' "$T/out")" = 1 ] && ran_case || fail "A: expected exactly one model call (the run must end at the first refused write)"
grep -q "report from agent: \[blocked(readOnlyPath): this run wrote to a path that is read-only in the crew's jail, so it was stopped at its first write there and no further model call was made. What to do: give the change to a lane that can write there.*Paths: scripts/x.sh\]" "$T/out" && [ "$(grep -c '"kind":"outcome"' "$T/j-A")" = 1 ] && ran_case || fail "A: the report is not the typed blocked(readOnlyPath ...), recorded once in the journal"
[ -f "$T/work-A/docs/ok.md" ] && [ ! -e "$T/work-A/scripts/x.sh" ] && ran_case || fail "A: the good edit must stand and the read-only write must not exist"
# B: the shell helper: the refusal is the shell's wording
run B "{\"replies\":[$(call 'print(sh("echo hi > scripts/y.sh"))'),\"never\"]}"
[ "$(grep -c 'LLM call' "$T/out")" = 1 ] && grep -q "report from agent: \[blocked(readOnlyPath).*Paths: scripts/y.sh" "$T/out" && ran_case || fail "B: a shell write to a read-only path did not stop the run"
# C: an absolute path under spec/, in a nested directory
run C "{\"replies\":[$(call 'import os
open(os.path.join(os.getcwd(), "spec", "a.lean"), "w").write("x")'),\"never\"]}"
grep -q "report from agent: \[blocked(readOnlyPath).*Paths: spec/a.lean" "$T/out" && ran_case || fail "C: an absolute path under spec/ did not stop the run"
# D: control: writes only outside the read-only set, and a failing write that is NOT a read-only refusal: the run goes on to its second reply
run D "{\"replies\":[$(call 'open("docs/a.md","w").write("x")
try:
    open("nodir/x","w")
except OSError as e:
    print("caught:", type(e).__name__)'),$(fin "all good")]}"
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] && grep -q "report from agent: \[done with assumptions: all good\]" "$T/out" && ran_case || fail "D: a run that wrote nothing read-only must go on to its next reply and finish"
# E: NEGATIVE: a read that prints the words (a log that quotes the refusal; read(), cat, grep) does not stop the run
run E "{\"replies\":[$(call 'q = "OSError: [Errno 30] Read-only file system: \x27scripts/x.sh\x27"
open("docs/log.txt","w").write("boom\n" + q + "\n")
print(read("docs/log.txt"))
print(sh("cat docs/log.txt"))
print(sh("grep -r Errno docs"))
print(q)'),$(fin "only text")]}"
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] && grep -q "report from agent: \[done with assumptions: only text\]" "$T/out" && ran_case || fail "E: text that merely quotes the refusal stopped the run"
grep -q "blocked(" "$T/out" && fail "E: a blocked report was made for quoted text"; ran_case
# F: NEGATIVE: the words inside another exception, or a failed command that does not name a read-only path: no stop
run F "{\"replies\":[$(call 'print(sh("cat scripts/none.sh"))
raise ValueError("OSError: [Errno 30] Read-only file system: \x27scripts/x.sh\x27")'),$(fin "not a write")]}"
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] && grep -q "report from agent: \[done with assumptions: not a write\]" "$T/out" && ran_case || fail "F: another exception, or a failed read, stopped the run"
# H: the REAL tools' own refusals (the oracle is the jail and the tools, not our wording): cp, sed -i and touch in a read-only directory each end the run with the typed block
run H1 "{\"replies\":[$(call 'print(sh("cp docs/../spec/../scripts/f scripts/copy-of-f"))'),\"never\"]}"
grep -q "report from agent: \[blocked(readOnlyPath).*Paths: scripts/copy-of-f" "$T/out" && ran_case || fail "H1: a real cp into a read-only directory did not stop the run"
run H2 "{\"replies\":[$(call 'print(sh("sed -i s/old/new/ scripts/f"))'),\"never\"]}"
grep -q "report from agent: \[blocked(readOnlyPath).*Paths: scripts/" "$T/out" && [ "$(grep -c 'LLM call' "$T/out")" = 1 ] && ran_case || fail "H2: a real sed -i on a read-only file did not stop the run"
run H3 "{\"replies\":[$(call 'print(sh("touch scripts/newfile"))'),\"never\"]}"
grep -q "report from agent: \[blocked(readOnlyPath).*Paths: scripts/newfile" "$T/out" && ran_case || fail "H3: a real touch in a read-only directory did not stop the run"
# I: NEGATIVE with a real command: one that exits 0 and merely prints the words is not a refused write
run I "{\"replies\":[$(call 'print(sh("echo \"bash: scripts/a: Read-only file system\""))'),$(fin "only an echo")]}"
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] && grep -q "report from agent: \[done with assumptions: only an echo\]" "$T/out" && ran_case || fail "I: a command that exited 0 and printed the words stopped the run"
# G: --recover reads the outcome record the stop wrote (no marker file): it says the run ended, exits 1 (blocked), and reaches no model; a run that was not stopped holds no outcome record
! grep -q "readOnlyPath" "$T/j-D" && ran_case || fail "G: a run that was not stopped recorded readOnlyPath"
stopmock; MOCK_ARRIVE="$T/arrive-G" mock_serve '{"replies":["a resumed run would have asked me"]}'
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WORKDIR="$T/work-A" LUNG_PY_STATE="$T/state-A" timeout 60 .lake/build/bin/lung-agent --recover "$T/j-A" > "$T/rec" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q "already ended: \[blocked(readOnlyPath)" "$T/rec" && grep -q "It is not resumed; no model call was made." "$T/rec" && ran_case || { cat "$T/rec" >&2; fail "G: --recover did not read the stop's outcome and refuse to resume (exit $rc)"; }
[ ! -e "$T/arrive-G" ] && ran_case || fail "G: --recover reached the model"
[ ! -e "$T/j-A.blocked" ] && ran_case || fail "G: the interim marker file is back"
ran_done test_write_stop
echo "write stop: the first write to a path the jail mounts read-only ends a run with a typed blocked(readOnlyPath ...) and no further model call; every other run goes on: ok"
