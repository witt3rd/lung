#!/usr/bin/env bash
# Offline test (a mock decisions endpoint, no network, NO PAID CALL) of the judge client: `lung-agent judge SET STATEFILE`
# asks the decision model the named set of typed questions (LungSpec.Questions.set) and prints ONE JSON line of answers
# (LungSpec.JudgeRun.judgeLine), built by the spec's reader (JudgeWire.decode and judgmentOf). What it covers that no theorem
# does: that the binary talks to the endpoint the environment names and asks exactly the set's questions about the state
# (the mock logs what it received); that a well-formed reply reaches the line as the model's permille answers; that an extra
# answer name, a missing name, a wrong type, a probability above 1, a negative probability, a malformed body, an HTTP 500,
# a stalled connection, a dropped connection, a missing key and an unreadable state file EACH give `failed` for every
# question and never an `answer`; that an unknown set is a usage error (exit 2, nothing asked); and that one typed record
# per call is appended to the audit trail.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; srv=; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
BIN=$PWD/.lake/build/bin/lung-agent
fail() { echo "tier1: judge: $1" >&2; [ -f "$T/out" ] && cut -c1-400 "$T/out" >&2; exit 1; }
mock() {   # mock REPLIES-JSON: a decisions mock on a free port, ready when this returns (port printed, no sleep)
  stopmock
  local pf; pf=$(mktemp "$T/pf.XXXXXX")
  MOCK_DECISIONS_LOG="$LOG" python3 scripts/mock-decisions.py 0 "$1" > "$pf" & srv=$!
  for _ in $(seq 200); do grep -q '^PORT ' "$pf" && break; sleep 0.05; done
  port=$(sed -n 's/^PORT //p' "$pf"); rm -f "$pf"
  [ -n "$port" ] || { echo "judge: the mock printed no port" >&2; kill "$srv" 2>/dev/null || true; exit 1; }
  URL="http://127.0.0.1:$port/decisions"
}
STATE=$T/state.json
printf '%s' '{"brief":"replace README.md with a link to AGENTS.md","changed_files":["README.md"],"lines":"+1 -120","final_message":"Done: README.md is a link to AGENTS.md."}' > "$STATE"   # select: data
REPLY() { printf '{"id":"gen-dec-1","model":"typesafe/jev-1.14-20260917","answers":{"briefSatisfied":{"type":"noul","noul":%s},"agentReportsIncomplete":{"type":"noul","noul":%s},"scratchLeft":{"type":"noul","noul":%s}},"usage":{"input_tokens":476,"output_tokens":70,"cost":0.0001}}' "$1" "$2" "$3"; }
script() {   # script BODY [STATUS] [DELAY_MS]: the mock's script for one reply, JSON-encoded (the body is a string)
  python3 -c 'import json,sys
r = {"body": sys.argv[1]}
if len(sys.argv) > 2 and sys.argv[2]: r["status"] = int(sys.argv[2])
if len(sys.argv) > 3 and sys.argv[3]: r["delay_ms"] = int(sys.argv[3])
print(json.dumps({"replies": [r]}))' "$@"
}
line() { head -1 "$T/out"; }
# one entry of the line: the judgment and (for an answer) its permille
ent() { python3 -c 'import json,sys
d = json.load(sys.stdin)["answers"].get(sys.argv[1], {})
print(d.get("judgment", "") + ("/" + str(d["permille"]) if "permille" in d else ""))' "$1"; }
allfailed() { [ "$(python3 -c 'import json,sys
d = json.load(sys.stdin)["answers"]
print(len(d), sorted(set(v.get("judgment") for v in d.values())))' <<<"$1")" = "3 ['failed']" ]; }
# A: a well-formed reply decodes to the right permille answers, for the set's three questions, in one JSON line
LOG=$T/log-A.jsonl; : > "$LOG"; mock "$(script "$(REPLY 0.03 0.01 0.02)")"
rc=0; env -u LUNG_JUDGE_MODEL -u LUNG_JUDGE_TIMEOUT_MS LUNG_HOME="$T/home-A" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k \
  timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
L=$(line)
[ "$rc" = 0 ] && [ "$(ent briefSatisfied <<<"$L")" = "answer/30" ] && [ "$(ent agentReportsIncomplete <<<"$L")" = "answer/10" ] \
  && [ "$(ent scratchLeft <<<"$L")" = "answer/20" ] && [ "$(python3 -c 'import json,sys; print(json.load(sys.stdin)["set"])' <<<"$L")" = fidelity ] \
  && ran_case || fail "A: a well-formed reply did not come back as its permille answers: $L"
# A2: WHAT was asked: the set's three questions by name, the state's four keys, the default model and the bearer
A2=$(python3 - "$LOG" <<'PY'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
ok = len(rows) == 1 and rows[0]["questions"] == ["agentReportsIncomplete", "briefSatisfied", "scratchLeft"] \
    and rows[0]["state_keys"] == ["brief", "changed_files", "final_message", "lines"] \
    and rows[0]["model"] == "typesafe/jev-1.14" and rows[0]["auth"] == "Bearer k"
print("ok" if ok else f"no: {rows}")
PY
)
[ "$A2" = ok ] && ran_case || fail "A2: the request the endpoint received is not the set's three questions about the state: $A2"
# A3: the audit trail: one typed record for the call, with the set, the answers, the model it answered with and the cost
A3=$(python3 - "$T/home-A/judgments.jsonl" <<'PY'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
r = rows[-1]
ok = len(rows) == 1 and r["set"] == "fidelity" and r["answers"]["briefSatisfied"] == {"judgment": "answer", "permille": 30} \
    and r["model"] == "typesafe/jev-1.14-20260917" and r["cost_pico"] == 100000000 and len(r["state_hash"]) == 64
print("ok" if ok else f"no: {r}")
PY
)
[ "$A3" = ok ] && ran_case || fail "A3: the audit trail does not hold one typed record of the call: $A3"
# B..H: every bad reply fails the WHOLE set, and never gives an answer
bad() {   # bad NAME BODY [STATUS]
  LOG=$T/log-$1.jsonl; : > "$LOG"
  mock "$(script "$2" "${3:-}")"
  rc=0; env LUNG_HOME="$T/home-$1" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
  local L; L=$(line)
  [ "$rc" = 0 ] && [ -n "$L" ] && allfailed "$L" && ran_case || fail "$1: not every question was failed: rc=$rc $L"
}
bad B '{"answers":{"briefSatisfied":{"type":"noul","noul":0.9},"agentReportsIncomplete":{"type":"noul","noul":0.1},"scratchLeft":{"type":"noul","noul":0.1},"extra":{"type":"noul","noul":1}}}'   # an extra answer name
bad C '{"answers":{"briefSatisfied":{"type":"noul","noul":0.9},"agentReportsIncomplete":{"type":"noul","noul":0.1}}}'                          # a missing name
bad D '{"answers":{"briefSatisfied":{"type":"noul","noul":0.9},"agentReportsIncomplete":{"type":"noul","noul":0.1},"scratchLeft":{"type":"choice","choice":"yes","probabilities":{"yes":1}}}}'  # a wrong type
bad E '{"answers":{"briefSatisfied":{"type":"noul","noul":1.5},"agentReportsIncomplete":{"type":"noul","noul":0.1},"scratchLeft":{"type":"noul","noul":0.1}}}'   # a probability above 1
bad F '{"answers":{"briefSatisfied":{"type":"noul","noul":-0.5},"agentReportsIncomplete":{"type":"noul","noul":0.1},"scratchLeft":{"type":"noul","noul":0.1}}}'  # a negative probability
bad G 'this is not JSON at all'                                                 # a malformed body
bad H '{"error":{"message":"upstream is down"}}' 500                            # an HTTP 500
# I: a stalled connection: the mock waits 20 s, the transport bound is 1 s, and the call fails closed
LOG=$T/log-I.jsonl; : > "$LOG"
mock "$(script "$(REPLY 0.9 0.1 0.1)" "" 20000)"
rc=0; env LUNG_HOME="$T/home-I" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k LUNG_JUDGE_TIMEOUT_MS=1000 \
  timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
L=$(line); [ "$rc" = 0 ] && allfailed "$L" && ran_case || fail "I: a stalled connection was not failed closed: rc=$rc $L"
# I2: a connection dropped with no answer at all
LOG=$T/log-I2.jsonl; : > "$LOG"
mock '{"replies":[{"drop":true}]}'
rc=0; env LUNG_HOME="$T/home-I2" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k LUNG_JUDGE_TIMEOUT_MS=2000 \
  timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
L=$(line); [ "$rc" = 0 ] && allfailed "$L" && ran_case || fail "I2: a dropped connection was not failed closed: rc=$rc $L"
# J: an unknown set is a USAGE ERROR (exit 2), and nothing is asked: no request reaches the endpoint
LOG=$T/log-J.jsonl; : > "$LOG"
mock "$(script "$(REPLY 0.9 0.1 0.1)")"
rc=0; env LUNG_HOME="$T/home-J" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k timeout 60 "$BIN" judge fidelityy "$STATE" > "$T/out" 2>&1 || rc=$?
J=$(wc -l < "$LOG")
[ "$rc" = 2 ] && grep -q "usage: lung-agent judge" "$T/out" && [ "$J" = 0 ] && ran_case || fail "J: an unknown set was not refused as a usage error with no call: rc=$rc requests=$J"
# K: nothing configured: no key — the call is not made, and every question fails
LOG=$T/log-K.jsonl; : > "$LOG"
mock "$(script "$(REPLY 0.9 0.1 0.1)")"
rc=0; env -u OPENROUTER_API_KEY LUNG_HOME="$T/home-K" LUNG_JUDGE_URL="$URL" timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
L=$(line); [ "$rc" = 0 ] && allfailed "$L" && [ "$(wc -l < "$LOG")" = 0 ] && ran_case || fail "K: without a key something was still asked, or not every question failed: $L"
# L: a state file that is not there, or is not a JSON object: failed, and nothing asked (there is nothing to ask about)
LOG=$T/log-L.jsonl; : > "$LOG"
mock "$(script "$(REPLY 0.9 0.1 0.1)")"
rc=0; env LUNG_HOME="$T/home-L" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k timeout 60 "$BIN" judge fidelity "$T/nope.json" > "$T/out" 2>&1 || rc=$?
L=$(line); [ "$rc" = 0 ] && allfailed "$L" && ran_case || fail "L: a missing state file was not failed closed: $L"
printf '%s' '[1,2,3]' > "$T/list.json"
rc=0; env LUNG_HOME="$T/home-L" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k timeout 60 "$BIN" judge fidelity "$T/list.json" > "$T/out" 2>&1 || rc=$?
L=$(line); [ "$rc" = 0 ] && allfailed "$L" && [ "$(wc -l < "$LOG")" = 0 ] && ran_case || fail "L2: a state file that is not an object was not refused: $L"
# M: the audit trail of a failed call still holds its record: the set and its failed answers; no cost and no token count is
# invented for a call nobody made (each is absent, JSON null: the spec's JudgeRun.record_cost_absent, record_tokens_absent);
# and the state's hash is ABSENT for the call whose state file was not there (JudgeRun.record_no_stateHash, L) and the hash of
# the file's text for the one that was read and was not an object (JudgeRun.record_stateHash, L2)
M=$(python3 - "$T/home-L/judgments.jsonl" "$T/list.json" <<'PY'
import hashlib, json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
listhash = hashlib.sha256(open(sys.argv[2], "rb").read()).hexdigest()
absent = [r for r in rows if r["state_hash"] is None]
read = [r for r in rows if r["state_hash"] == listhash]
ok = len(rows) == 2 and len(absent) == 1 and len(read) == 1 \
    and all(r["set"] == "fidelity" and r["cost_pico"] is None and r["input_tokens"] is None
            and r["output_tokens"] is None and all(a["judgment"] == "failed" for a in r["answers"].values())
            for r in rows)
print("ok" if ok else f"no: {rows}")
PY
)
[ "$M" = ok ] && ran_case || fail "M: the audit trail does not record the failed calls: $M"
# N: the model is the environment's, and the reply's own model snapshot is what the record keeps
LOG=$T/log-N.jsonl; : > "$LOG"
mock "$(script "$(REPLY 0.9 0.1 0.1)")"
rc=0; env LUNG_HOME="$T/home-N" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k LUNG_JUDGE_MODEL=typesafe/jev-1.13 \
  timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
N=$(python3 -c 'import json,sys; print(json.loads(open(sys.argv[1]).read().splitlines()[-1])["model"])' "$LOG")
[ "$rc" = 0 ] && [ "$N" = typesafe/jev-1.13 ] && grep -q '"model":"typesafe/jev-1.14-20260917"' "$T/home-N/judgments.jsonl" && ran_case \
  || fail "N: the model of the environment was not asked, or the record does not keep the snapshot that answered: $N"
# R: a LUNG_JUDGE_TIMEOUT_MS that does not fit the substrate's 32-bit word is a USAGE ERROR (exit 2), and nothing is asked:
# it is never wrapped (2^32 ms would become 0, which the substrate reads as its 120 s default) and never replaced by a default
LOG=$T/log-R.jsonl; : > "$LOG"
mock "$(script "$(REPLY 0.9 0.1 0.1)")"
rc=0; env LUNG_HOME="$T/home-R" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k LUNG_JUDGE_TIMEOUT_MS=4294967296 \
  timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
R=$(wc -l < "$LOG")
[ "$rc" = 2 ] && grep -q "usage: lung-agent judge" "$T/out" && [ "$R" = 0 ] && [ ! -f "$T/home-R/judgments.jsonl" ] && ran_case \
  || fail "R: an oversized timeout was not refused as a usage error with no call and no record: rc=$rc requests=$R"
# O: the ends of the scale: a whole (1) is 1000 permille and a zero (0) is 0, and each is an answer, not a failure
LOG=$T/log-O.jsonl; : > "$LOG"
mock "$(script '{"answers":{"briefSatisfied":{"type":"noul","noul":1},"agentReportsIncomplete":{"type":"noul","noul":0},"scratchLeft":{"type":"noul","noul":0}}}')"
rc=0; env LUNG_HOME="$T/home-O" LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k timeout 60 "$BIN" judge fidelity "$STATE" > "$T/out" 2>&1 || rc=$?
L=$(line); [ "$rc" = 0 ] && [ "$(ent briefSatisfied <<<"$L")" = "answer/1000" ] && [ "$(ent agentReportsIncomplete <<<"$L")" = "answer/0" ] \
  && [ "$(ent scratchLeft <<<"$L")" = "answer/0" ] && ran_case || fail "O: the ends of the probabilities (1 and 0) were not read as 1000 and 0: $L"
# P: a 200 whose body is not JSON at all (a proxy's HTML page) is not read as an answer: failed, whole set
bad P '{"answers": not json' 200
# Q: a reply with no `answers` object (a well-formed JSON object that answers nothing) fails the whole set
bad Q '{"id":"gen-1","model":"typesafe/jev-1.14"}'   # no answers member at all
ran_done test_judge
echo "judge client: fidelity's three questions asked over the one HTTP request, a well-formed reply read as its permille answers, and every bad reply (extra name, missing name, wrong type, >1, negative, malformed, 500, stalled, dropped, no key, bad state) failed closed for the whole set; an unknown set is a usage error; one typed record per call in the audit trail: ok"
