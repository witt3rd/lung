#!/usr/bin/env bash
# Offline test (mock model and mock decisions endpoint, no network, NO PAID CALL) of the run's money behind LUNG_SPEND=1
# (docs/decisions/0032-money.md): the accounting is exact dollars (the cost the provider reports), the ALLOWANCE asks the
# decision model at a checkpoint and EXTENDS the run on anything but a confidently low answer, the FUSE stops it whatever the
# judge says, an unpriceable call stops it loudly (`unpriced`), and OFF nothing changes at all. What it covers that no theorem
# does: that the binary reads the settings it names (`lung-agent limits`), that it refuses an unreadable one before a run
# starts (exit 2), that the checkpoint is really asked (the mock logs the two questions and the state's four keys), and that
# each typed stop is the run's recorded outcome (`lung-agent outcome JOURNAL`).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=; dsrv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; srv=; }   # the chat mock only: the decisions mock is `stopmock_dec`'s
T=$(mktemp -d); trap 'stopmock; stopmock_dec; rm -rf "$T"' EXIT
fail() { echo "tier1: spend: $1" >&2; cut -c1-400 "$T/out" 2>/dev/null >&2 || true; exit 1; }
jstr() { python3 -c 'import json,sys; print(json.dumps(sys.argv[1]))' "$1"; }
py() { printf '{"name":"python","arguments":{"code":%s}}' "$(jstr "$1")"; }
fin() { printf '{"name":"finish","arguments":%s}' "$1"; }
reply() { local s=""; for c in "$@"; do s="${s:+$s,}$c"; done; printf '{"tool_calls":[%s]}' "$s"; }
# the decisions mock: SCRIPT is a list of scripted entries (scripts/mock-decisions.py); it answers the two checkpoint questions
decisions() {   # decisions ANSWERS-JSON: one entry per call, {"progress":P,"success":S}
  stopmock_dec
  local pf; pf=$(mktemp "$T/pf.XXXXXX")
  MOCK_DECISIONS_LOG="$DLOG" python3 scripts/mock-decisions.py 0 "{\"answers\": $1, \"replies\": [{}]}" > "$pf" & dsrv=$!
  for _ in $(seq 200); do grep -q '^PORT ' "$pf" && break; sleep 0.05; done
  DURL="http://127.0.0.1:$(sed -n 's/^PORT //p' "$pf")/decisions"; rm -f "$pf"
  [ -n "${DURL##*:}" ] || { echo "spend: the decisions mock printed no port" >&2; exit 1; }
}
stopmock_dec() { [ -z "$dsrv" ] || { kill "$dsrv" 2>/dev/null || true; dsrv=; }; }
run() {  # run NAME REPLIES-JSON [ENV...]: a jailed coder on the mock; the exit code is in $rc, the journal in $T/j-NAME
  local name=$1 R=$2; shift 2
  stopmock; rm -rf "$T/work-$name"; mkdir -p "$T/work-$name/scripts" "$T/work-$name/docs"
  MOCK_LOG="$T/mock-$name.log" mock_serve "$R"
  local E=(LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000
    LUNG_JOURNAL="$T/j-$name" LUNG_WORKDIR="$T/work-$name" LUNG_PY_STATE="$T/state-$name" LUNG_JAIL_PROTECT=scripts LUNG_OUTCOMES=1)
  rc=0; env "${E[@]}" "$@" timeout 120 .lake/build/bin/lung-agent "Fix it." > "$T/out" 2>&1 || rc=$?
}
calls() { grep -c 'LLM call' "$T/out" || true; }
# a provider that REPORTS a cost (`usage.cost`, decision 0032): the mock's `cost` key, added to a script's top level
costed() { python3 -c 'import json,sys
d = json.loads(sys.argv[1]); d["cost"] = float(sys.argv[2]); print(json.dumps(d))' "$1" "${2:-0.0001}"; }
outcome() { LUNG_HOME="$T/home" LUNG_JOURNAL="$1" .lake/build/bin/lung-agent outcome "$1" 2>/dev/null; }
asked() { [ -f "$DLOG" ] && wc -l < "$DLOG" | tr -d ' ' || echo 0; }
# --- A: THE SETTINGS AND THE LIMITS LINE. Off, nothing about the run changes: no money line but `off`; on, the allowance and
# the fuse are printed as exact dollars, and the cost units are NOT enforced (decision 0032: one limit, not two)
off=$(env -u LUNG_SPEND LUNG_HOME="$T/home" .lake/build/bin/lung-agent limits 2>&1)
grep -q 'money             : off (LUNG_SPEND unset: the cost units above are the limit)' <<<"$off" && grep -q 'budget            : 5000000 cost units' <<<"$off" \
  && ran_case || fail "A: off, the limits line is not the one it always was: $off"
on=$(env LUNG_SPEND=1 LUNG_ALLOWANCE_USD=2 LUNG_FUSE_USD=5 LUNG_PRICE_IN=0.15 LUNG_PRICE_CACHED=0.015 LUNG_PRICE_OUT=0.6 LUNG_HOME="$T/home" .lake/build/bin/lung-agent limits 2>&1)
grep -q 'money             : ON (LUNG_SPEND=1): allowance 2 USD' <<<"$on" && grep -q 'fuse 5 USD' <<<"$on" && grep -q 'LUNG_PRICE_IN 0.15, LUNG_PRICE_CACHED 0.015, LUNG_PRICE_OUT 0.6 per million tokens' <<<"$on" && grep -q 'the cost units are not enforced' <<<"$on" \
  && ran_case || fail "A2: on, the limits line does not carry the allowance, the fuse and the prices: $on"
# --- A3: AN UNREADABLE SETTING IS A USAGE ERROR, exit 2, nothing asked and no model called
for bad in "LUNG_ALLOWANCE_USD=0" "LUNG_ALLOWANCE_USD=abc" "LUNG_FUSE_USD=1" "LUNG_FUSE_USD=" ; do
  rc=0; env LUNG_SPEND=1 LUNG_ALLOWANCE_USD=2 LUNG_FUSE_USD=5 $bad LUNG_HOME="$T/home" .lake/build/bin/lung-agent limits > "$T/out" 2>&1 || rc=$?
  [ "$rc" = 2 ] && grep -q '^usage: LUNG_' "$T/out" && ran_case || fail "A3: $bad was not refused as a usage error (exit $rc): $(cat "$T/out")"
done
# --- B: A RUN UNDER ITS ALLOWANCE NEVER ASKS. The provider reports 0.0001 USD a call; the allowance is 1 USD, so two calls
# are far below the checkpoint and the decision model is never called; the run ends `done`, the model's own finish
DLOG=$T/dec-B.jsonl; : > "$DLOG"; decisions '[{"progress":0.1,"success":0.1}]'
run B "$(costed "{\"replies\":[$(reply "$(py 'open("docs/b.md","w").write("1")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}")" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=1 LUNG_FUSE_USD=5
[ "$(calls)" = 2 ] && [ "$(asked)" = 0 ] && [ "$(python3 -c 'import json,sys; print(json.load(sys.stdin)["outcome"])' <<<"$(outcome "$T/j-B")")" = done ] \
  && ran_case || fail "B: a run far under its allowance asked the judge, or did not end done ($(outcome "$T/j-B"), asked $(asked))"
# --- C: REACHING THE ALLOWANCE ASKS, AND A HIGH ANSWER EXTENDS: a 0.0001 USD allowance is crossed by the first call's reported
# cost, so the first reply's checkpoint asks; the judge says progress is high, and the run goes on to its next checkpoint and
# then to its finish. The judge was asked, with the two questions and the four state keys.
DLOG=$T/dec-C.jsonl; : > "$DLOG"; decisions '[{"progress":0.95,"success":0.95}]'
run C "$(costed "{\"replies\":[$(reply "$(py 'open("docs/c.md","w").write("1")')"),$(reply "$(py 'open("docs/c2.md","w").write("2")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}")" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=0.0001 LUNG_FUSE_USD=1 LUNG_JUDGE_URL="$DURL" OPENROUTER_API_KEY=k
[ "$(asked)" -ge 1 ] && [ "$(python3 -c 'import json,sys; print(json.load(sys.stdin)["outcome"])' <<<"$(outcome "$T/j-C")")" = done ] && [ -f "$T/work-C/docs/c2.md" ] \
  && ran_case || fail "C: a high judgement did not extend the run past its checkpoint ($(outcome "$T/j-C"), asked $(asked), calls $(calls))"
python3 - "$DLOG" <<'PY' && ran_case || fail "C2: the checkpoint did not ask the two questions about the four state keys"
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
assert rows, "the decision model was never asked"
r = rows[0]
assert r["questions"] == ["progress", "success"], r["questions"]
assert r["state_keys"] == ["allowance", "recent", "spent", "task"], r["state_keys"]
PY
# --- D: A CONFIDENTLY LOW ANSWER STOPS THE RUN `noProgress`: the judge says the run is not making progress (0.05, below the
# 0.3 threshold), and the run ends blocked(noProgress) instead of going on
DLOG=$T/dec-D.jsonl; : > "$DLOG"; decisions '[{"progress":0.05,"success":0.05}]'
run D "$(costed "{\"replies\":[$(reply "$(py 'open("docs/d.md","w").write("1")')"),$(reply "$(py 'open("docs/d2.md","w").write("2")')"),\"never\"]}")" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=0.0001 LUNG_FUSE_USD=1 LUNG_JUDGE_URL="$DURL" OPENROUTER_API_KEY=k
O=$(outcome "$T/j-D")
[ "$(python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("outcome"), d.get("kind"))' <<<"$O")" = "blocked noProgress" ] && [ ! -f "$T/work-D/docs/d2.md" ] \
  && ran_case || fail "D: a confidently low judgement did not stop the run as blocked(noProgress): $O"
# --- E: A FAILED JUDGE EXTENDS. The decisions endpoint answers HTTP 500 every time: the judgement is `failed`, and a failed
# judgement never stops productive work, so the run goes on to its finish (the fuse is the backstop)
DLOG=$T/dec-E.jsonl; : > "$DLOG"
stopmock_dec; pf=$(mktemp "$T/pf.XXXXXX"); MOCK_DECISIONS_LOG="$DLOG" python3 scripts/mock-decisions.py 0 '{"replies":[{"status":500,"body":"{}"}]}' > "$pf" & dsrv=$!
for _ in $(seq 200); do grep -q '^PORT ' "$pf" && break; sleep 0.05; done; DURL="http://127.0.0.1:$(sed -n 's/^PORT //p' "$pf")/decisions"; rm -f "$pf"
run E "$(costed "{\"replies\":[$(reply "$(py 'open("docs/e.md","w").write("1")')"),$(reply "$(py 'open("docs/e2.md","w").write("2")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}")" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=0.0001 LUNG_FUSE_USD=1 LUNG_JUDGE_URL="$DURL" OPENROUTER_API_KEY=k
[ "$(asked)" -ge 1 ] && [ "$(python3 -c 'import json,sys; print(json.load(sys.stdin)["outcome"])' <<<"$(outcome "$T/j-E")")" = done ] && [ -f "$T/work-E/docs/e2.md" ] \
  && ran_case || fail "E: a failed judgement did not extend the run ($(outcome "$T/j-E"), asked $(asked))"
# --- F: THE FUSE STOPS THE RUN WHATEVER THE JUDGE SAYS. The allowance and the fuse are the same 0.0001 USD, so the first
# call's cost reaches the fuse; the judge answers HIGH (0.99), and the run still ends blocked(fuse)
DLOG=$T/dec-F.jsonl; : > "$DLOG"; decisions '[{"progress":0.99,"success":0.99}]'
run F "$(costed "{\"replies\":[$(reply "$(py 'open("docs/f.md","w").write("1")')"),$(reply "$(py 'open("docs/f2.md","w").write("2")')"),\"never\"]}")" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=0.0001 LUNG_FUSE_USD=0.0001 LUNG_JUDGE_URL="$DURL" OPENROUTER_API_KEY=k
O=$(outcome "$T/j-F")
[ "$(python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("outcome"), d.get("kind"))' <<<"$O")" = "blocked fuse" ] && [ ! -f "$T/work-F/docs/f2.md" ] \
  && ran_case || fail "F: the fuse did not stop the run ($O)"
# --- G: A REPLY WITH NO COST AND NO PRICES STOPS THE RUN `unpriced`, loudly: the mock reports no usage.cost and the run sets
# no LUNG_PRICE_*, so the first call's cost cannot be known. (The first call's reply DOES carry a usage report, so it is
# priced at zero by the route's prices — which there are none of — and the stop is the same: no prices at all.)
DLOG=$T/dec-G.jsonl; : > "$DLOG"; decisions '[{"progress":0.99,"success":0.99}]'
run G "{\"replies\":[$(reply "$(py 'open("docs/g.md","w").write("1")')"),$(reply "$(py 'open("docs/g2.md","w").write("2")')"),\"never\"]}" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=1 LUNG_FUSE_USD=5 LUNG_JUDGE_URL="$DURL" OPENROUTER_API_KEY=k
O=$(outcome "$T/j-G")
[ "$(python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("outcome"), d.get("kind"))' <<<"$O")" = "blocked unpriced" ] && grep -q 'a model call.s cost cannot be known' "$T/out" \
  && ran_case || fail "G: an unpriceable call did not stop the run as blocked(unpriced): $O"
# --- G2: WITH THE ROUTE'S PRICES a reply that reports no cost is PRICED, and the run goes on: the same script as G, plus the
# three prices, ends done (the run is far below a 1 USD allowance)
run G2 "{\"replies\":[$(reply "$(py 'open("docs/g2.md","w").write("1")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=1 LUNG_FUSE_USD=5 LUNG_PRICE_IN=0.15 LUNG_PRICE_CACHED=0.015 LUNG_PRICE_OUT=0.6
[ "$(python3 -c 'import json,sys; print(json.load(sys.stdin)["outcome"])' <<<"$(outcome "$T/j-G2")")" = done ] && ran_case || fail "G2: the route's prices did not price a call that reported no cost ($(outcome "$T/j-G2"))"
# --- H: OFF NOTHING CHANGES. No LUNG_SPEND: a reply with no cost is not a stop, no judge is asked, and the run ends as it always
# did — even with the money variables set to something absurd, which are then not read at all
DLOG=$T/dec-H.jsonl; : > "$DLOG"; decisions '[{"progress":0.01,"success":0.01}]'
run H "{\"replies\":[$(reply "$(py 'open("docs/h.md","w").write("1")')"),$(reply "$(py 'open("docs/h2.md","w").write("2")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}" \
  LUNG_ALLOWANCE_USD=0.0001 LUNG_FUSE_USD=0.0001
[ "$(asked)" = 0 ] && [ "$(python3 -c 'import json,sys; print(json.load(sys.stdin)["outcome"])' <<<"$(outcome "$T/j-H")")" = done ] && [ -f "$T/work-H/docs/h2.md" ] \
  && ran_case || fail "H: with LUNG_SPEND unset the money settings changed the run ($(outcome "$T/j-H"), asked $(asked))"
rc=0; env LUNG_ALLOWANCE_USD=notanumber LUNG_FUSE_USD=1 LUNG_HOME="$T/home" .lake/build/bin/lung-agent limits > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && grep -q 'money             : off' "$T/out" && ran_case || fail "H2: off, an unreadable money setting was refused instead of being unread"
# --- I: THE ACCOUNT IS EXACT DOLLARS, at the scale the provider writes: `lung-agent limits` prints 0.0001 as 0.0001 and a
# millionth as 0.000001, and a cost the provider reports of 1.68e-05 reads as 16800000 picodollars (the spec's own theorem,
# exercised here through the settings reader: 0.0000168 is the same amount)
env LUNG_SPEND=1 LUNG_ALLOWANCE_USD=0.0000168 LUNG_FUSE_USD=1 LUNG_HOME="$T/home" .lake/build/bin/lung-agent limits > "$T/out" 2>&1
grep -q 'allowance 0.0000168 USD' "$T/out" && ran_case || fail "I: an amount of 0.0000168 USD did not print as itself: $(grep money "$T/out")"
# --- J: A REPLY THAT REPORTS NEITHER A COST NOR A USAGE STOPS `unpriced` EVEN WITH PRICES: the mock's `"no_usage": true`
# mode omits the usage object, so there is nothing to price and nothing to sum — a zero would hide a runaway
python3 - <<'PY' > "$T/nousage.json"
import json
print(json.dumps({"replies": [{"tool_calls": [{"name": "python", "arguments": {"code": "open(\"docs/j.md\",\"w\").write(\"1\")"}}]}], "no_usage": True}))
PY
run J "$(cat "$T/nousage.json")" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=1 LUNG_FUSE_USD=5 LUNG_PRICE_IN=0.15 LUNG_PRICE_CACHED=0.015 LUNG_PRICE_OUT=0.6 LUNG_JUDGE_URL="$DURL" OPENROUTER_API_KEY=k
O=$(outcome "$T/j-J")
[ "$(python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("outcome"), d.get("kind"))' <<<"$O")" = "blocked unpriced" ] \
  && ran_case || fail "J: a reply with no cost and no usage was priced instead of stopping unpriced: $O"
ran_done test_spend
# --- K: THE JOURNAL CARRIES WHAT EACH CALL COST (decision 0032, the ledger): with money on, every call that got a reply has a `usage` record whose `pc` is its exact cost in picodollars (the mock reports 0.0001 USD = 10^8);
# with money off, no record claims a cost (`pc` null: nothing is recorded that was not asked for). The orchestrator's agent port reads the run's spend from these records (`CallNumbers.spentOf`).
pcs() { python3 - "$1" <<'PY'
import json, sys
out = []
for line in open(sys.argv[1], errors="replace"):
    try: o = json.loads(line)
    except ValueError: continue
    if o.get("kind") == "usage":
        out.append(json.loads(o["j"]).get("pc"))
print(json.dumps(out))
PY
}
run K "$(costed "{\"replies\":[$(reply "$(py 'open("docs/k.md","w").write("1")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}")" \
  LUNG_SPEND=1 LUNG_ALLOWANCE_USD=1 LUNG_FUSE_USD=5
[ "$(pcs "$T/j-K")" = "[100000000, 100000000]" ] && ran_case || fail "K: the journal's usage records do not carry the picodollars each call cost: $(pcs "$T/j-K")"
run L "$(costed "{\"replies\":[$(reply "$(py 'open("docs/l.md","w").write("1")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}")"
[ "$(pcs "$T/j-L")" = "[null, null]" ] && ran_case || fail "L: with money off a usage record claims a cost: $(pcs "$T/j-L")"
# --- M: A CALL THAT GOT NO REPLY COSTS NOTHING: the provider fails (401), there is nothing to price, and the run must not end `unpriced` (it ended that way, killing a whole task on one provider timeout, until the money step charged only replies). The outcome is whatever the failure is.
run M '{"refuse":{"status":401,"message":"bad key"},"replies":["x"]}' LUNG_SPEND=1 LUNG_ALLOWANCE_USD=1 LUNG_FUSE_USD=5
[ "$(python3 -c 'import json,sys; print(json.load(sys.stdin).get("kind",""))' <<<"$(outcome "$T/j-M")")" != unpriced ] && ran_case || fail "M: a provider failure ended the run unpriced: $(outcome "$T/j-M")"
echo "the run's money (LUNG_SPEND=1): the allowance is a checkpoint that asks the decision model (a high answer extends, a confidently low one stops noProgress, a failed one extends), the fuse always stops, a reply with no cost and no prices stops unpriced, a reply with no cost and no usage stops unpriced even with prices, the route's prices price a provider that reports counts and no cost, the settings are exact dollars and an unreadable one is a usage error (exit 2); off, nothing changes: ok"
