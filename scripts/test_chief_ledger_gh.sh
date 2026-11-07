#!/usr/bin/env bash
# Tier 1: a `gh` failure in the chief's ledger writer is a REPORT, never fatal (docs/decisions/0005-fleet-model.md: the ledger is a reference, the queue is the
# chief's own record). A `gh` shim refuses every WRITE (a note, a decision request) with its own message; the chief must say that message and carry on to its report,
# so a missing label cost a link and not the run. Mock model, no network, no spend: the failing `gh` is a script.
#  1. the hold: the decision request `gh` refuses is said on stderr in `gh`'s own words and the run still ends normally (exit 0, the report, the hold in the record);
#  2. the resolution: the note `gh` refuses is said the same way and the run still reports the resolution it carried out;
#  3. a READ that `gh` refuses is still the run's failure: the chief does not work a charter it could not read (only writes were made forgiving).
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
AGENT=$(pwd)/.lake/build/bin/lung-agent
fail() { echo "tier1: chief-ledger-gh: $*" >&2; exit 1; }
T=$(mktemp -d); srv=""
trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; rm -rf "$T"' EXIT
msg="could not add label: 'awaiting-user' not found"      # gh's own words: what the principal should see, never a crash of the chief
mkdir -p "$T/bin" "$T/chief"
git init -q -b main "$T/repo" && git -C "$T/repo" -c user.name=t -c user.email=t@t commit -q --allow-empty -m init
# the failing gh: reads answer with one open sub-issue (GH_READ_FAIL=1: the read fails too), every WRITE exits 1 with its message on stderr
cat > "$T/bin/gh" <<SH
#!/usr/bin/env bash
echo "\$*" >> "$T/gh.log"
case "\$*" in
  *sub_issues*) if [ -n "\${GH_READ_FAIL:-}" ]; then echo "HTTP 502: Bad Gateway" >&2; exit 1; fi
                echo '[{"number":1,"title":"Gate check","state":"open","body":"## Intent\nDo it.\nDone when: it is done"}]' ;;
  *) echo "$msg" >&2; exit 1 ;;
esac
SH
chmod +x "$T/bin/gh"
printf '#!/usr/bin/env bash\necho "stub steward: done"\n' > "$T/steward"; chmod +x "$T/steward"
[ -x "$AGENT" ] && ran_case || fail "the agent binary is not built (.lake/build/bin/lung-agent)"
start_mock() {   # $1 = the scripted replies (a JSON list); port 0, ready when the port is printed
  : > "$T/mock.out"   # truncate HERE, not in the background child: a stale "PORT <old>" would satisfy the wait below before the child listens
  python3 scripts/mock_llm.py 0 "{\"delay_ms\": 20, \"replies\": $1}" > "$T/mock.out" & srv=$!
  for _ in $(seq 100); do grep -q '^PORT ' "$T/mock.out" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$T/mock.out"); [ -n "$port" ] && ran_case || fail "mock server not ready"
}
stop_mock() { kill "$srv" 2>/dev/null || true; wait "$srv" 2>/dev/null || true; srv=""; }
chief() {   # $1 = journal, $2 = output file, $3 = the mock's replies; the rest: extra environment. Sets rc
  start_mock "$3"
  set +e
  env LUNG_ROLE=chief LUNG_LEDGER="gh:o/r#1" LUNG_LEDGER_WRITE=1 PATH="$T/bin:$PATH" LUNG_CHIEF_DIR="$T/chief" LUNG_HOME="$T/home" \
    LUNG_REPO="$T/repo" LUNG_STEWARD_CMD="$T/steward" LUNG_JOURNAL="$1" LUNG_MAX_ITEMS=1 LUNG_CALLS_PER_HOUR=1000 \
    LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x "${@:4}" timeout 180 "$AGENT" "Work the ledger." > "$2" 2>&1
  rc=$?
  set -e
  stop_mock
}
# 1. the hold: take ask 1, hand it to a steward, and hold it once the steward has reported (the decision request is a WRITE: gh refuses it)
chief "$T/j1" "$T/out1" '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":1}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":1}}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":1,"question":"Which?","options":"a or b","recommendation":"a"}}]},{"tool_calls":[{"name":"list_items"}]},"Ask 1 is held."]'
[ "$rc" = 0 ] && ran_case || fail "a refused decision request killed the chief (exit $rc): $(tail -5 "$T/out1")"
grep -q "held for the principal (key 1)" "$T/out1" && ran_case || fail "the chief did not reach its report after the refused write: $(tail -20 "$T/out1")"
grep -qF "[ledger] gh issue failed: $msg; carrying on" "$T/out1" && ran_case || fail "the refused decision request was not reported in gh's own words: $(grep -n 'ledger\|uncaught' "$T/out1")"
! grep -q "uncaught exception" "$T/out1" && ran_case || fail "the refused write was thrown, not reported: $(grep -n uncaught "$T/out1")"
grep -q "issue comment 1 --repo o/r --body ## Decision required (key 1)" "$T/gh.log" && ran_case || fail "the decision request was not attempted: $(cat "$T/gh.log")"
grep -q 'stage\\":\\"held' "$T/chief/queue.journal" && ran_case || fail "the hold is not in the chief's record"
w=$(grep -c "^issue " "$T/gh.log"); n=$(grep -cF "[ledger] gh issue failed: $msg; carrying on" "$T/out1")
[ "$w" -ge 1 ] && [ "$n" = "$w" ] && ran_case || fail "every refused write must be reported once ($w refused writes, $n reports): $(cat "$T/gh.log")"
# 2. the resolution: the principal answers the hold; the note that says so is a WRITE, refused again, and the run carries on to say what it did
LUNG_CHIEF_DIR="$T/chief" LUNG_HOME="$T/home" "$AGENT" resolve 1 blue > /dev/null && ran_case || fail "the principal's resolve failed"
: > "$T/gh.log"
chief "$T/j2" "$T/out2" '[{"tool_calls":[{"name":"list_items"}]},{"tool_calls":[{"name":"list_items"}]},"Ask 1 was resolved: blue."]'
[ "$rc" = 0 ] && ran_case || fail "a refused ledger note killed the chief (exit $rc): $(tail -5 "$T/out2")"
grep -q "decision 1 for #1 was resolved by the principal: blue" "$T/out2" && ran_case || fail "the resolution did not reach the chief: $(tail -20 "$T/out2")"
grep -qF "[ledger] gh issue failed: $msg; carrying on" "$T/out2" && ran_case || fail "the refused note was not reported in gh's own words: $(grep -n 'ledger\|uncaught' "$T/out2")"
! grep -q "uncaught exception" "$T/out2" && ran_case || fail "the refused note was thrown, not reported: $(grep -n uncaught "$T/out2")"
grep -q "issue comment 1 --repo o/r --body decision 1 resolved by the principal: blue" "$T/gh.log" && ran_case || fail "the note was not attempted: $(cat "$T/gh.log")"
# 3. a READ that gh refuses is still fatal: the chief does not work a charter it could not read (the fail-closed side of the same boundary)
: > "$T/gh.log"
chief "$T/j3" "$T/out3" '[{"tool_calls":[{"name":"list_asks"}]},"x"]' GH_READ_FAIL=1
[ "$rc" != 0 ] && ran_case || fail "a charter gh could not read must fail the run (exit 0)"
grep -q "uncaught exception: gh api failed: HTTP 502: Bad Gateway" "$T/out3" && ran_case || fail "the unreadable charter was not said in gh's own words: $(tail -5 "$T/out3")"
! grep -q "issue comment" "$T/gh.log" && ran_case || fail "a chief that could not read its charter still wrote to it: $(cat "$T/gh.log")"
ran_done test_chief_ledger_gh
echo "tier1: chief-ledger-gh: a gh failure in the ledger writer is reported in gh's own words and the chief carries on; an unreadable charter still fails the run: ok"
