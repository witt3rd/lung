#!/usr/bin/env bash
# Offline test of the chief (mock model, file ledger, stub steward and validator: no network, no spend).
#  1. take an ask, hand it to a steward, have a validator pass it, close it (the verified path);
#  2. an ask held for the principal stays held until a resolution carrying its key arrives;
#  3. an ask without a Done when is refused, never guessed.
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/ledger/asks" "$T/chief"
# close_ask checks that the delivered ref (`main`) is reachable from main in the chief's repo: give it a scratch repo with a local `main`, not the
# checkout the test happens to run in (a CI checkout has no local main branch; the test passed on a developer's machine only because it has one)
git init -q -b main "$T/repo" && git -C "$T/repo" -c user.name=t -c user.email=t@t commit -q --allow-empty -m init
export LUNG_REPO="$T/repo"
echo '{"issue":1,"title":"Add the thing","intent":"Add the thing.","done_when":"the thing exists","open":true}' > "$T/ledger/asks/1.json"
echo '{"issue":2,"title":"Pick a colour","intent":"Pick a colour for the logo.","done_when":"a colour is chosen","open":true}' > "$T/ledger/asks/2.json"
echo '{"issue":3,"title":"Vague","intent":"Make it better.","done_when":"","open":true}' > "$T/ledger/asks/3.json"
printf '#!/usr/bin/env bash\necho "stub steward: the thing was added and landed"\n' > "$T/steward"; chmod +x "$T/steward"
printf '#!/usr/bin/env bash\necho "validator args: $*"\necho "VERDICT: PASS"\n' > "$T/validator"; chmod +x "$T/validator"
run() {   # $1 = scripted replies (JSON list), $2 = output file
  port=$((21000 + RANDOM % 1000))
  MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" "{\"delay_ms\": 500, \"replies\": $1}" & srv=$!
  sleep 1
  LUNG_ROLE=chief LUNG_MAX_ITEMS=5 LUNG_CHIEF_DIR="${CHIEF_DIR:-$T/chief}" LUNG_LEDGER="file:$T/ledger" LUNG_STEWARD_CMD="${LUNG_STEWARD_CMD:-$T/steward}" LUNG_VALIDATE_CMD="$T/validator" \
    LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j" LUNG_CALLS_PER_HOUR=1000 \
    timeout 90 .lake/build/bin/lung-agent "Work the ledger." > "$2" 2>&1 || true
  kill $srv 2>/dev/null || true
}
# 1 + 3: verified path for ask 1, the vague ask refused
run '[{"tool_calls":[{"name":"list_asks"}]},{"tool_calls":[{"name":"take_ask","arguments":{"issue":1}},{"name":"take_ask","arguments":{"issue":3}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":1}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"verify_ask","arguments":{"issue":1,"ref":"main"}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":1}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":1}}]},"Ask 1 is done and verified; ask 3 needs a Done when."]' "$T/out1"
grep -q "steward for #1 finished" "$T/out1" && grep -q "PASSED it" "$T/out1" && grep -q "#1 closed" "$T/out1" || { echo "tier1: chief verified path failed" >&2; cat "$T/out1" >&2; exit 1; }
grep -q "has no Done when" "$T/out1" || { echo "tier1: the vague ask was not refused" >&2; cat "$T/out1" >&2; exit 1; }
grep -q "validator args: the thing exists main" "$T/chief/validator-1.log" || { echo "tier1: the validator was not given the ref" >&2; cat "$T/chief/validator-1.log" >&2; exit 1; }
grep -q "done and verified" "$T/ledger/out/1.log" || { echo "tier1: ledger note missing" >&2; exit 1; }
# 2: hold for the principal, then a resolution with the key closes the hold
run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":2}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":2}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":2}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":2,"question":"Which colour?","options":"red or blue","recommendation":"blue"}}]},"Ask 2 is held for the principal (key 1)."]' "$T/out2"
grep -q "held for the principal (key 1)" "$T/out2" || { echo "tier1: the hold was not made" >&2; cat "$T/out2" >&2; exit 1; }
[ -f "$T/ledger/decisions/2-1.md" ] || { echo "tier1: the decision was not posted to the ledger" >&2; exit 1; }
LUNG_CHIEF_DIR="$T/chief" .lake/build/bin/lung-agent resolve 1 "blue" >/dev/null
run '[{"tool_calls":[{"name":"list_items"}]},"Ask 2 was resolved: blue."]' "$T/out3"
grep -q "decision 1 for #2 was resolved by the principal: blue" "$T/out3" || { echo "tier1: the resolution did not reach the chief" >&2; cat "$T/out3" >&2; exit 1; }
# 5: a steward that dies without a report can be started again (bounded); a second start while it runs is refused
echo '{"issue":4,"title":"Flaky","intent":"Do the flaky thing.","done_when":"it is done","open":true}' > "$T/ledger/asks/4.json"
printf '#!/usr/bin/env bash\nif [ ! -f "%s/flaky-ran" ]; then touch "%s/flaky-ran"; echo "boom" >&2; exit 255; fi\necho "second try: worked"\n' "$T" "$T" > "$T/flaky"; chmod +x "$T/flaky"
LUNG_STEWARD_CMD="$T/flaky" run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":4}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":4}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":4}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":4}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":4}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":4,"question":"Merge it?","options":"yes or no","recommendation":"yes"}}]},"Ask 4 is held."]' "$T/out5"
grep -q "DIED (exit 255)" "$T/out5" && grep -q "finished (exit 0)" "$T/out5" && grep -q "second try: worked" "$T/out5" \
  || { echo "tier1: the steward restart path failed" >&2; cat "$T/out5" >&2; exit 1; }
# 6: verified but not landed: close_ask is refused (retiring needs proof the work landed); the merge decision is a keyed hold on the
#    done item, closed only by a resolution carrying its key
echo '{"issue":6,"title":"Pending merge","intent":"Do the unmerged thing.","done_when":"it is done","open":true}' > "$T/ledger/asks/6.json"
run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":6}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":6}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"verify_ask","arguments":{"issue":6,"ref":"agent/unmerged-branch"}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":6}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":6}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":6}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":6,"question":"Merge it?","options":"yes or no","recommendation":"yes"}}]},"Ask 6 is verified, not landed, and held for the merge decision."]' "$T/out6"
grep -q "has not landed on main" "$T/out6" && grep -q "held for the principal (key" "$T/out6" || { echo "tier1: the unlanded ask was retired or not held" >&2; cat "$T/out6" >&2; exit 1; }
grep -q 'stage\\":\\"done' "$T/chief/queue.journal" || { echo "tier1: the verified ask is not done in the chief's queue journal" >&2; exit 1; }
[ ! -e "$T/chief/items.jsonl" ] || { echo "tier1: the chief's queue must live in its journal, not in a file" >&2; exit 1; }
# 8: a chief process dies with an ask in flight; a fresh one reads its record and is told the ask is an orphan (it never guesses a steward is still there)
echo '{"issue":7,"title":"Slow","intent":"Do the slow thing.","done_when":"it is done","open":true}' > "$T/ledger/asks/7.json"
printf '#!/usr/bin/env bash\nexec sleep 6\n' > "$T/slow"; chmod +x "$T/slow"
rm -rf "$T/chief7"; mkdir -p "$T/chief7"
port=$((23000 + RANDOM % 500))
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" '{"delay_ms":500,"replies":[{"tool_calls":[{"name":"take_ask","arguments":{"issue":7}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":7}}]},"waiting"]}' & srv=$!
sleep 1
chief7() { env LUNG_ROLE=chief LUNG_MAX_ITEMS=5 LUNG_CHIEF_DIR="$T/chief7" LUNG_LEDGER="file:$T/ledger" LUNG_STEWARD_CMD="$T/slow" LUNG_VALIDATE_CMD="$T/validator" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 "$@"; }
chief7 LUNG_JOURNAL="$T/j7a" timeout 4 .lake/build/bin/lung-agent "Work the ledger." > "$T/out7a" 2>&1 || true
grep -q "steward" "$T/chief7/queue.journal" || { echo "tier1: the first chief did not record the ask" >&2; cat "$T/out7a" >&2; exit 1; }
kill $srv 2>/dev/null || true; sleep 1
port=$((port + 500))
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" '{"delay_ms":300,"replies":["noted"]}' & srv=$!
sleep 1
chief7 LUNG_JOURNAL="$T/j7b" timeout 30 .lake/build/bin/lung-agent "Carry on." > "$T/out7b" 2>&1 || true
kill $srv 2>/dev/null || true
grep -q "\[recovered: ask #7 " "$T/j7b" || { echo "tier1: the fresh chief was not told the ask is an orphan" >&2; cat "$T/chief7/queue.journal" "$T/out7a" >&2; exit 1; }
# 4: the GitHub ledger reads the charter's sub-issues (a `gh` shim returns canned JSON; writes are off, so nothing is posted)
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'SH'
#!/usr/bin/env bash
case "$*" in
  *sub_issues*) echo '[{"number":42,"title":"Fix the login","state":"open","body":"## Intent\nFix the login redirect.\nDone when: logging in lands on the dashboard"},{"number":43,"title":"Closed one","state":"closed","body":"x"}]' ;;
  *) echo "unexpected gh call: $*" >&2; exit 1 ;;
esac
SH
chmod +x "$T/bin/gh"
port=$((22000 + RANDOM % 1000))
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" '{"replies": [{"tool_calls":[{"name":"list_asks"}]}, "listed"]}' & srv=$!
sleep 1
PATH="$T/bin:$PATH" LUNG_ROLE=chief LUNG_CHIEF_DIR="$T/chief-gh" LUNG_LEDGER="gh:owner/repo#7" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" \
  LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/jgh" LUNG_CALLS_PER_HOUR=1000 timeout 60 .lake/build/bin/lung-agent "List." > "$T/out4" 2>&1 || true
kill $srv 2>/dev/null || true
grep -q "#42 \[not taken\] Fix the login" "$T/out4" && grep -q "Done when: logging" "$T/out4" && ! grep -q "#43" "$T/out4" \
  || { echo "tier1: the GitHub ledger did not parse the charter's sub-issues" >&2; cat "$T/out4" >&2; exit 1; }
# 7: a running steward can be steered (steer_steward), then reports; the chief reads the item
echo '{"issue":7,"title":"Slow","intent":"Do the slow thing.","done_when":"it is done","open":true}' > "$T/ledger/asks/7.json"
printf '#!/usr/bin/env bash\nsleep 4\necho "slow steward done"\n' > "$T/slow"; chmod +x "$T/slow"
LUNG_STEWARD_CMD="$T/slow" run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":7}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":7}}]},{"tool_calls":[{"name":"steer_steward","arguments":{"issue":7,"message":"please hurry"}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":7}}]},"Steered."]' "$T/out7"
grep -q "steer queued for #7's steward" "$T/out7" || { echo "tier1: steer_steward did not queue a steer" >&2; cat "$T/out7" >&2; exit 1; }
grep -q "#7 Slow" "$T/out7" || { echo "tier1: read_item did not show the item" >&2; cat "$T/out7" >&2; exit 1; }
# 9: the principal is away (their channel, `lung-agent away on`): progress is kept but not pushed to the ledger, what needs them still is, and the state is a record
echo '{"issue":9,"title":"While away","intent":"Do the thing while I am away.","done_when":"the thing exists","open":true}' > "$T/ledger/asks/9.json"
LUNG_CHIEF_DIR="$T/chief9" .lake/build/bin/lung-agent away on >/dev/null
CHIEF_DIR="$T/chief9" run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":9}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":9}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"verify_ask","arguments":{"issue":9,"ref":"main"}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":9}}]},"Verified while you were away."]' "$T/out9"
grep -q "the principal is now away" "$T/out9" || { echo "tier1: the chief was not told the principal is away" >&2; cat "$T/out9" >&2; exit 1; }
grep -q "done and verified" "$T/ledger/out/9.log" || { echo "tier1: work ready for review must be surfaced while away" >&2; cat "$T/out9" >&2; exit 1; }
! grep -q "steward finished" "$T/ledger/out/9.log" || { echo "tier1: progress must not be pushed while away" >&2; exit 1; }
grep -q '"kind":"away"' "$T/chief9/queue.journal" || { echo "tier1: the away state is not a record in the queue journal" >&2; exit 1; }
LUNG_CHIEF_DIR="$T/chief9" .lake/build/bin/lung-agent away off >/dev/null
# 10: hold keys repeat (the spec's `hold_key_fresh` is "max live key + 1", so a resolved hold frees its number), so a consumed resolution
#     must not outlive its use, and a key whose file exists is never issued: a later hold must wait for the principal, not be released by an old answer.
#     (a) hold, resolve, hold again: the second hold stays held; the consumed file is kept under resolutions/done/ and its key is not reused;
#     (b) a consumed file that was not moved (a crash between the journal write and the move, simulated) also blocks its key.
#     The mock model binds port 0 and prints it (ready when printed); it is killed by its exact pid.
echo '{"issue":10,"title":"Pick a size","intent":"Pick a size.","done_when":"a size is chosen","open":true}' > "$T/ledger/asks/10.json"
C10="$T/chief10"; mkdir -p "$T/fifo"
run0() {   # $1 = scripted replies (JSON list), $2 = output file, $3 = journal suffix; a fresh process each call, the same chief directory
  rm -f "$T/fifo/p"; mkfifo "$T/fifo/p"
  MOCK_LOG=/dev/null python3 scripts/mock_llm.py 0 "{\"delay_ms\": 300, \"replies\": $1}" > "$T/fifo/p" & srv=$!
  read -r _ port < "$T/fifo/p"
  LUNG_ROLE=chief LUNG_MAX_ITEMS=5 LUNG_CHIEF_DIR="$C10" LUNG_LEDGER="file:$T/ledger" LUNG_STEWARD_CMD="$T/steward" LUNG_VALIDATE_CMD="$T/validator" \
    LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j10-$3" LUNG_CALLS_PER_HOUR=1000 \
    timeout 90 .lake/build/bin/lung-agent "Work the ledger." > "$2" 2>&1 || true
  kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true
}
bad10() { echo "tier1: $1" >&2; cat "$2" >&2; exit 1; }
ASK='{"tool_calls":[{"name":"ask_principal","arguments":{"issue":10,"question":"Which size?","options":"S or L","recommendation":"S"}}]}'
LIST='{"tool_calls":[{"name":"list_items"}]}'
run0 '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":10}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":10}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":10}}]},'"$ASK"',"held"]' "$T/o10a" a
grep -q "held for the principal (key 1)" "$T/o10a" || bad10 "(10a) the first hold was not made" "$T/o10a"
LUNG_CHIEF_DIR="$C10" .lake/build/bin/lung-agent resolve 1 "small" >/dev/null
run0 '['"$LIST"','"$ASK"','"$LIST"','"$LIST"',"held again"]' "$T/o10b" b
grep -q "decision 1 for #10 was resolved by the principal: small" "$T/o10b" || bad10 "(10b) the first resolution was not consumed" "$T/o10b"
[ "$(grep -c "was resolved by the principal" "$T/o10b")" = 1 ] || bad10 "a second hold was released by the OLD answer, without asking the principal" "$T/o10b"
grep -q "held for the principal (key 2)" "$T/o10b" || bad10 "(10b) the second hold must take a key whose file does not exist (key 2)" "$T/o10b"
run0 '['"$LIST"',"still held"]' "$T/o10c" c
grep -q "#10 held .*(held: key 2)" "$T/o10c" && ! grep -q "was resolved by the principal" "$T/o10c" || bad10 "(10c) the second hold is not still waiting for the principal" "$T/o10c"
[ "$(cat "$C10/resolutions/done/1.txt")" = small ] && [ ! -e "$C10/resolutions/1.txt" ] || { echo "tier1: the consumed resolution was not moved to resolutions/done/" >&2; ls -R "$C10/resolutions" >&2; exit 1; }
# the principal answers the second hold: consumed once, kept as done/2.txt
LUNG_CHIEF_DIR="$C10" .lake/build/bin/lung-agent resolve 2 "large" >/dev/null
run0 '['"$LIST"',"released"]' "$T/o10d" d
grep -q "decision 2 for #10 was resolved by the principal: large" "$T/o10d" || bad10 "(10d) the second resolution was not consumed" "$T/o10d"
[ "$(cat "$C10/resolutions/done/2.txt")" = large ] && [ ! -e "$C10/resolutions/2.txt" ] || { echo "tier1: the second resolution was not moved to resolutions/done/" >&2; ls -R "$C10/resolutions" >&2; exit 1; }
# (b) the move did not happen (a crash between the journal write and the rename): the file is still in resolutions/; its key must not be issued
mv "$C10/resolutions/done/2.txt" "$C10/resolutions/2.txt"
run0 '['"$ASK"','"$LIST"','"$LIST"',"held a third time"]' "$T/o10e" e
grep -q "held for the principal (key 3)" "$T/o10e" || bad10 "(10e) the third hold must skip key 1 (done/) and key 2 (resolutions/, unmoved)" "$T/o10e"
! grep -q "was resolved by the principal" "$T/o10e" && grep -q "#10 held .*(held: key 3)" "$T/o10e" || bad10 "(10e) a stale resolution that survived a restart released a new hold" "$T/o10e"
echo "chief: a held ask is not released by a consumed answer; consumed resolutions move to resolutions/done/; no key with an existing file is issued: ok"
echo "chief: take, steward, validator pass, close; a held decision waits for its key; an ask without a Done when is refused: ok"
