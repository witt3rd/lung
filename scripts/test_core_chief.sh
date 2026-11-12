#!/usr/bin/env bash
# Offline test of the chief (mock model, file ledger, stub steward and validator: no network, no spend).
#  1. take an ask, hand it to a steward, have a validator pass it, close it (the verified path);
#  2. an ask held for the principal stays held until a resolution carrying its key arrives;
#  3. an ask without a Done when is refused, never guessed.
#  (4-10 below: GitHub ledger, steward restart, unlanded work, orphan recovery, steering, away, hold keys.)
# Speed: the sections are independent, so they run at the same time, each in its own directory (own ledger, chief dir, journals) against its own mock
# model on port 0. Nothing waits a fixed time for readiness: the mock prints its port once it is listening (that is the readiness signal), and a
# test that must catch a process mid-flight polls the record it is waiting for, with a bounded wait. Every section keeps all its assertions.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -uo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
T=$(mktemp -d); pids=(); trap 'kill "${pids[@]}" 2>/dev/null || true; rm -rf "$T"' EXIT
AGENT=.lake/build/bin/lung-agent

# --- helpers (used inside a section's subshell; D = the section's directory) ---
bad() { echo "tier1: $1" >&2; [ -z "${2:-}" ] || cat "$2" >&2; exit 1; }
section_init() {   # $1 = name: its directory, ledger, scratch git repo, stub members
  D="$T/$1"; mkdir -p "$D/ledger/asks" "$D/chief" "$D/fifo"
  # close_ask checks that the delivered ref (`main`) is reachable from main in the chief's repo: give it a scratch repo with a local `main`, not the
  # checkout the test happens to run in (a CI checkout has no local main branch; the test passed on a developer's machine only because it has one)
  git init -q -b main "$D/repo" && git -C "$D/repo" -c user.name=t -c user.email=t@t commit -q --allow-empty -m init
  export LUNG_REPO="$D/repo"
  printf '#!/usr/bin/env bash\necho "stub steward: the thing was added and landed"\n' > "$D/steward"; chmod +x "$D/steward"
  printf '#!/usr/bin/env bash\necho "validator args: $*"\necho "VERDICT: PASS"\n' > "$D/validator"; chmod +x "$D/validator"
}
ask() { echo "{\"issue\":$1,\"title\":\"$2\",\"intent\":\"$3\",\"done_when\":\"$4\",\"open\":true}" > "$D/ledger/asks/$1.json"; }
start_mock() {   # $1 = script JSON: sets srv and port; ready when the port is printed (the fifo read blocks until then, at most 10 s)
  rm -f "$D/fifo/p"; mkfifo "$D/fifo/p"
  MOCK_LOG=/dev/null python3 scripts/mock_llm.py 0 "$1" > "$D/fifo/p" & srv=$!
  read -t 10 -r _ port < "$D/fifo/p" && ran_case || bad "the mock model did not report a port"
}
stop_mock() { kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; }
chief_env() {   # $1 = journal; runs "$@" with the chief's environment (port from start_mock). CHIEF_EXEC=exec: replace the calling (backgrounded) subshell
  # with the command, so `$!` is the command's own pid, not a wrapper's (see sec_orphan)
  local j=$1; shift
  ${CHIEF_EXEC:-} env LUNG_ROLE=chief LUNG_MAX_ITEMS=5 LUNG_CHIEF_DIR="${CHIEF_DIR:-$D/chief}" LUNG_LEDGER="file:$D/ledger" LUNG_STEWARD_CMD="${LUNG_STEWARD_CMD:-$D/steward}" \
    LUNG_VALIDATE_CMD="$D/validator" LUNG_HOME="$D/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$j" \
    LUNG_CALLS_PER_HOUR=1000 "$@"
}
run() {   # $1 = scripted replies (JSON list), $2 = output file; a fresh mock and a fresh agent process each call
  start_mock "{\"delay_ms\": 100, \"replies\": $1}"
  chief_env "$D/j${3:-}" timeout 90 $AGENT "Work the ledger." > "$2" 2>&1 || true
  stop_mock
}
lung() { LUNG_CHIEF_DIR="${CHIEF_DIR:-$D/chief}" $AGENT "$@" >/dev/null; }

# --- 1 + 3 (verified path, the vague ask refused), then 2 (hold for the principal; a resolution with the key closes the hold) ---
sec_verified() {
  section_init verified
  ask 1 "Add the thing" "Add the thing." "the thing exists"
  ask 2 "Pick a colour" "Pick a colour for the logo." "a colour is chosen"
  ask 3 "Vague" "Make it better." ""
  run '[{"tool_calls":[{"name":"list_asks"}]},{"tool_calls":[{"name":"take_ask","arguments":{"issue":1}},{"name":"take_ask","arguments":{"issue":3}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":1}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"verify_ask","arguments":{"issue":1,"ref":"main"}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":1}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":1}}]},"Ask 1 is done and verified; ask 3 needs a Done when."]' "$D/out1"
  grep -q "steward for #1 finished" "$D/out1" && grep -q "PASSED it" "$D/out1" && grep -q "#1 closed" "$D/out1" && ran_case || bad "chief verified path failed" "$D/out1"
  grep -q "has no Done when" "$D/out1" && ran_case || bad "the vague ask was not refused" "$D/out1"
  grep -q "validator args: the thing exists main" "$D/chief/validator-1.log" && ran_case || bad "the validator was not given the ref" "$D/chief/validator-1.log"
  grep -q "done and verified" "$D/ledger/out/1.log" && ran_case || bad "ledger note missing"
  run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":2}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":2}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":2}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":2,"question":"Which colour?","options":"red or blue","recommendation":"blue"}}]},"Ask 2 is held for the principal (key 1)."]' "$D/out2"
  grep -q "held for the principal (key 1)" "$D/out2" && ran_case || bad "the hold was not made" "$D/out2"
  [ -f "$D/ledger/decisions/2-1.md" ] && ran_case || bad "the decision was not posted to the ledger"
  lung resolve 1 "blue"
  run '[{"tool_calls":[{"name":"list_items"}]},"Ask 2 was resolved: blue."]' "$D/out3"
  grep -q "decision 1 for #2 was resolved by the principal: blue" "$D/out3" && ran_case || bad "the resolution did not reach the chief" "$D/out3"
}

# --- 5: a steward that dies without a report can be started again (bounded); a second start while it runs is refused
# --- 6: verified but not landed: close_ask is refused (retiring needs proof the work landed); the merge decision is a keyed hold on the
#        done item, closed only by a resolution carrying its key
sec_restart() {
  section_init restart
  ask 4 "Flaky" "Do the flaky thing." "it is done"
  printf '#!/usr/bin/env bash\nif [ ! -f "%s/flaky-ran" ]; then touch "%s/flaky-ran"; echo "boom" >&2; exit 255; fi\necho "second try: worked"\n' "$D" "$D" > "$D/flaky"; chmod +x "$D/flaky"
  LUNG_STEWARD_CMD="$D/flaky" run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":4}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":4}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":4}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":4}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":4}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":4,"question":"Merge it?","options":"yes or no","recommendation":"yes"}}]},"Ask 4 is held."]' "$D/out5"
  grep -q "DIED (exit 255)" "$D/out5" && grep -q "finished (exit 0)" "$D/out5" && grep -q "second try: worked" "$D/out5" && ran_case || bad "the steward restart path failed" "$D/out5"
  ask 6 "Pending merge" "Do the unmerged thing." "it is done"
  run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":6}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":6}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"verify_ask","arguments":{"issue":6,"ref":"agent/unmerged-branch"}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":6}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":6}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":6}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":6,"question":"Merge it?","options":"yes or no","recommendation":"yes"}}]},"Ask 6 is verified, not landed, and held for the merge decision."]' "$D/out6"
  grep -q "has not landed on main" "$D/out6" && grep -q "held for the principal (key" "$D/out6" && ran_case || bad "the unlanded ask was retired or not held" "$D/out6"
  grep -q 'stage\\":\\"done' "$D/chief/queue.journal" && ran_case || bad "the verified ask is not done in the chief's queue journal"
  [ ! -e "$D/chief/items.jsonl" ] && ran_case || bad "the chief's queue must live in its journal, not in a file"
}

# --- 5b: the advice names only verbs the machine accepts: a steward that keeps dying is told to start again while it has restarts left (0 and 1 used), and
#         once the two restarts are spent it is told to ask the principal, not to call start_steward (which would be refused: LungSpec.ChiefSettle.restart_hint_legal)
sec_restart_spent() {
  section_init restartspent
  ask 12 "Always dies" "Do the doomed thing." "it is done"
  printf '#!/usr/bin/env bash\necho "boom" >&2; exit 255\n' > "$D/doomed"; chmod +x "$D/doomed"
  LUNG_STEWARD_CMD="$D/doomed" run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":12}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":12}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":12}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":12}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":12}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"list_asks"}]},"Ask 12 keeps dying."]' "$D/out12"
  grep -q "Restarts used: 0 of 2. Start it again with start_steward 12, or ask_principal" "$D/j" && grep -q "Restarts used: 1 of 2. Start it again with start_steward 12, or ask_principal" "$D/j" && ran_case || bad "(12) a steward with restarts left was not told it may start again" "$D/j"
  grep -q "Restarts used: 2 of 2. It cannot be started again from here: ask_principal" "$D/j" && ran_case || bad "(12) a steward whose restarts are spent was not told to ask the principal" "$D/j"
  ! grep -q "Restarts used: 2 of 2. Start it again" "$D/j" && ran_case || bad "(12) a steward whose restarts are spent was told to start again, a verb the machine refuses" "$D/j"
}

# --- 8: a chief process dies with an ask in flight; a fresh one reads its record and is told the ask is an orphan (it never guesses a steward is still there)
sec_orphan() {
  section_init orphan
  ask 7 "Slow" "Do the slow thing." "it is done"
  printf '#!/usr/bin/env bash\nexec sleep 5\n' > "$D/slow"; chmod +x "$D/slow"
  start_mock '{"delay_ms":100,"replies":[{"tool_calls":[{"name":"take_ask","arguments":{"issue":7}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":7}}]},"waiting"]}'
  # the first chief runs until its queue journal records the ask as handed to a steward (stage active), then it is killed by its pid. `$!` must be
  # the chief's own `timeout` process (CHIEF_EXEC=exec): bash 5.3 execs the last command of a backgrounded function by itself, bash 5.2 (the CI
  # runner's) does not, and `kill` of the wrapper subshell then left the chief alive, still holding the queue journal's lock: the fresh chief died
  # with "another live process holds ... queue.journal" and was never told the ask is an orphan. `timeout` forwards TERM and exits when the chief has.
  CHIEF_EXEC=exec LUNG_STEWARD_CMD="$D/slow" chief_env "$D/j7a" timeout 30 $AGENT "Work the ledger." > "$D/out7a" 2>&1 & first=$!
  for _ in $(seq 200); do grep -qs 'stage\\":\\"active' "$D/chief/queue.journal" && break; sleep 0.05; done
  grep -q 'stage\\":\\"active' "$D/chief/queue.journal" && ran_case || bad "the first chief did not record the ask in flight" "$D/out7a"
  kill $first 2>/dev/null || true; wait $first 2>/dev/null || true; stop_mock
  # the chief is dead (the wait returned) and its lock is released: no writer holds the queue journal
  start_mock '{"delay_ms":100,"replies":["noted"]}'
  LUNG_STEWARD_CMD="$D/slow" chief_env "$D/j7b" timeout 30 $AGENT "Carry on." > "$D/out7b" 2>&1 || true
  stop_mock
  grep -q "\[recovered: ask #7 " "$D/j7b" || { cat "$D/chief/queue.journal" "$D/out7a" >&2; bad "the fresh chief was not told the ask is an orphan"; }
}

# --- 4: the GitHub ledger reads the charter's sub-issues (a `gh` shim returns canned JSON; writes are off, so nothing is posted)
# --- 7: a running steward can be steered (steer_steward), then reports; the chief reads the item
sec_ledger_steer() {
  section_init ledger
  mkdir -p "$D/bin"
  cat > "$D/bin/gh" <<'SH'
#!/usr/bin/env bash
case "$*" in
  *sub_issues*) echo '[{"number":42,"title":"Fix the login","state":"open","body":"## Intent\nFix the login redirect.\nDone when: logging in lands on the dashboard"},{"number":43,"title":"Closed one","state":"closed","body":"x"}]' ;;
  *) echo "unexpected gh call: $*" >&2; exit 1 ;;
esac
SH
  chmod +x "$D/bin/gh"
  start_mock '{"replies": [{"tool_calls":[{"name":"list_asks"}]}, "listed"]}'
  PATH="$D/bin:$PATH" LUNG_ROLE=chief LUNG_VALIDATE_CMD="$D/validator" LUNG_CHIEF_DIR="$D/chief-gh" LUNG_LEDGER="gh:owner/repo#7" LUNG_HOME="$D/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" \
    LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$D/jgh" LUNG_CALLS_PER_HOUR=1000 timeout 60 $AGENT "List." > "$D/out4" 2>&1 || true
  stop_mock
  grep -q "#42 \[not taken\] Fix the login" "$D/out4" && grep -q "Done when: logging" "$D/out4" && ! grep -q "#43" "$D/out4" && ran_case || bad "the GitHub ledger did not parse the charter's sub-issues" "$D/out4"
  ask 7 "Slow" "Do the slow thing." "it is done"
  printf '#!/usr/bin/env bash\nsleep 2\necho "slow steward done"\n' > "$D/slow"; chmod +x "$D/slow"
  LUNG_STEWARD_CMD="$D/slow" run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":7}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":7}}]},{"tool_calls":[{"name":"steer_steward","arguments":{"issue":7,"message":"please hurry"}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":7}}]},"Steered."]' "$D/out7"
  grep -q "steer queued for #7's steward" "$D/out7" && ran_case || bad "steer_steward did not queue a steer" "$D/out7"
  grep -q "#7 Slow" "$D/out7" && ran_case || bad "read_item did not show the item" "$D/out7"
}

# --- 9: the principal is away (their channel, `lung-agent away on`): progress is kept but not pushed to the ledger, what needs them still is, and the state is a record
sec_away() {
  section_init away
  ask 9 "While away" "Do the thing while I am away." "the thing exists"
  lung away on
  run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":9}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":9}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"verify_ask","arguments":{"issue":9,"ref":"main"}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":9}}]},"Verified while you were away."]' "$D/out9"
  grep -q "the principal is now away" "$D/out9" && ran_case || bad "the chief was not told the principal is away" "$D/out9"
  grep -q "done and verified" "$D/ledger/out/9.log" && ran_case || bad "work ready for review must be surfaced while away" "$D/out9"
  ! grep -q "steward finished" "$D/ledger/out/9.log" && ran_case || bad "progress must not be pushed while away"
  grep -q '"kind":"away"' "$D/chief/queue.journal" && ran_case || bad "the away state is not a record in the queue journal"
  lung away off
}

# --- 10: a hold key is never reused (spec: `LungSpec.Chief.hold_key_never_reused`; the counter `nextKey` is reloaded as the maximum over ALL hold records
#     of the queue journal, resolved holds included). The principal's answer files stay where they were written (resolutions/KEY.txt): a key that
#     was ever given must never meet a later hold, or the old answer would release it without asking the principal.
#     (a) hold, resolve, hold again: the second hold takes a new key and stays held (this fails if keys are numbered past the LIVE holds only);
#     (b) after the second hold is resolved too, nothing is live: a fresh process still takes key 3, and the stale files 1.txt and 2.txt do not release it.
sec_keys() {
  section_init keys
  ask 10 "Pick a size" "Pick a size." "a size is chosen"
  ASK='{"tool_calls":[{"name":"ask_principal","arguments":{"issue":10,"question":"Which size?","options":"S or L","recommendation":"S"}}]}'
  LIST='{"tool_calls":[{"name":"list_items"}]}'
  run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":10}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":10}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":10}}]},'"$ASK"',"held"]' "$D/o10a" a
  grep -q "held for the principal (key 1)" "$D/o10a" && ran_case || bad "(10a) the first hold was not made" "$D/o10a"
  lung resolve 1 "small"
  run '['"$LIST"','"$ASK"','"$LIST"','"$LIST"',"held again"]' "$D/o10b" b
  grep -q "decision 1 for #10 was resolved by the principal: small" "$D/o10b" && ran_case || bad "(10b) the first resolution was not consumed" "$D/o10b"
  [ "$(grep -c "was resolved by the principal" "$D/o10b")" = 1 ] && ran_case || bad "a second hold was released by the OLD answer, without asking the principal" "$D/o10b"
  grep -q "held for the principal (key 2)" "$D/o10b" && ran_case || bad "(10b) the second hold must take a key never given before (key 2)" "$D/o10b"
  run '['"$LIST"',"still held"]' "$D/o10c" c
  grep -q "#10 held .*(held: key 2)" "$D/o10c" && ! grep -q "was resolved by the principal" "$D/o10c" && ran_case || bad "(10c) the second hold is not still waiting for the principal" "$D/o10c"
  lung resolve 2 "large"      # the principal answers the second hold
  run '['"$LIST"',"released"]' "$D/o10d" d
  grep -q "decision 2 for #10 was resolved by the principal: large" "$D/o10d" && ran_case || bad "(10d) the second resolution was not consumed" "$D/o10d"
  # (b) no hold is live now, and both answers (1.txt, 2.txt) are still on disk: a third hold, in a fresh process, takes key 3 (the counter is reloaded
  #     over every hold record, not just the live ones) and is not released by either old answer
  [ -e "$D/chief/resolutions/1.txt" ] && [ -e "$D/chief/resolutions/2.txt" ] || { ls -R "$D/chief/resolutions" >&2; bad "the principal's answer files are expected to stay in place"; }
  run '['"$ASK"','"$LIST"','"$LIST"',"held a third time"]' "$D/o10e" e
  grep -q "held for the principal (key 3)" "$D/o10e" && ran_case || bad "(10e) the third hold must take key 3: the counter must pass every key the journal ever recorded, resolved ones too" "$D/o10e"
  ! grep -q "was resolved by the principal" "$D/o10e" && grep -q "#10 held .*(held: key 3)" "$D/o10e" && ran_case || bad "(10e) a stale resolution released a new hold" "$D/o10e"
}

# --- 11: landed = the delivered pull request is MERGED (`gh pr view PR --json state`), not a ref reachable from the local main: a PR that GitHub
#     squash-merges leaves its branch unreachable from main. OPEN => close_ask is refused; MERGED => closed. The merge hold carries the PR URL.
sec_landed() {
  section_init landed
  mkdir -p "$D/bin"; PR=https://github.com/o/r/pull/9; echo OPEN > "$D/prstate"
  printf '#!/usr/bin/env bash\necho "$*" >> "%s/gh.log"\ncase "$*" in "pr view '"$PR"' --json state"*) cat "%s/prstate" ;; *) echo "unexpected gh call: $*" >&2; exit 1 ;; esac\n' "$D" "$D" > "$D/bin/gh"
  chmod +x "$D/bin/gh"
  ask 11 "Squash me" "Do the squashed thing." "it is done"
  PATH="$D/bin:$PATH" run '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":11}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":11}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"verify_ask","arguments":{"issue":11,"ref":"agent/squash","pr":"'"$PR"'"}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":11}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":11}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":11}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":11,"question":"Merge it?","options":"yes or no","recommendation":"yes"}}]},"Held for the merge."]' "$D/out11a" a
  grep -q "has not landed on main" "$D/out11a" && ! grep -q "#11 closed" "$D/out11a" && ran_case || bad "(11a) an OPEN pull request must not close the ask" "$D/out11a"
  grep -q "$PR" "$D/ledger/decisions/11-1.md" && ran_case || bad "(11a) the merge hold does not carry the pull request URL"
  echo MERGED > "$D/prstate"   # GitHub squash-merged it: the branch is NOT an ancestor of main, and the ask must close all the same
  PATH="$D/bin:$PATH" run '[{"tool_calls":[{"name":"verify_ask","arguments":{}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":11}}]},"Closed."]' "$D/out11b" b
  grep -q 'verify_ask needs `issue`' "$D/out11b" && ran_case || bad "(11b) a verb about an ask must refuse a missing issue" "$D/out11b"
  grep -q "#11 closed" "$D/out11b" && ran_case || bad "(11b) a MERGED pull request must close the ask" "$D/out11b"
  grep -q "^pr view $PR --json state" "$D/gh.log" && ran_case || bad "(11) the landed check did not ask gh about the pull request" "$D/gh.log"
}

names=(verified restart restart_spent orphan ledger_steer away keys landed)
for n in "${names[@]}"; do ( set -e; sec_$n ) > "$T/$n.log" 2>&1 & pids+=($!); done
fail=0
for i in "${!names[@]}"; do
  if ! wait "${pids[$i]}"; then fail=1; echo "chief: section ${names[$i]} FAILED" >&2; cat "$T/${names[$i]}.log" >&2; fi
done
[ "$fail" = 0 ] || exit 1
echo "chief: a hold key is never reused, so a held ask is not released by an old answer (hold, resolve, hold again; and across a restart with nothing live): ok"
ran_done test_core_chief
echo "chief: take, steward, validator pass, close; a held decision waits for its key; an ask without a Done when is refused: ok"
