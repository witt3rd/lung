#!/usr/bin/env bash
# Tier 1: scripts/red-check's KNOWN-FLAKY rule (scripts/known-flaky.txt: entries are debt, `test owner YYYY-MM-DD issue#`, an expired entry is not listed). When Tier 1 of main's latest push failed and the failed
# log names ONLY listed tests, red-check runs `gh run rerun --failed` ONCE and waits (RED_RERUN_WAIT) for the rerun's Tier 1: success => green, else red; every rerun is a line in the log. Negative cases (a gh shim):
# a non-listed failure, a mix, an expired entry, a failure naming no test, a run already rerun, a refused rerun, a rerun that is red, a rerun that never finishes: red, and no second rerun; a fix PR needs none.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
rcheck=$(pwd)/scripts/red-check
fail() { echo "tier1: known-flaky: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; export T
cat > "$T/gh" <<'SH'
#!/bin/bash
echo "$@" >> $T/gh.calls
case "$1 $2" in
  "run list") printf '77\tabc123def456\tfeat: the red one\n';;
  "variable get") echo "gh: HTTP 404: Not Found" >&2; exit 1;;
  "run rerun") [ ! -e $T/refuse ] || { echo "cannot rerun" >&2; exit 1; }; echo 2 > $T/attempt;;
  "run view") case "$*" in
     *--log-failed*) cat $T/faillog;;
     *attempt*) cat $T/attempt;;
     *) if [ -e $T/attempt ] && [ "$(cat $T/attempt)" = 2 ] && [ -e $T/after ]; then l=$(head -1 $T/after); [ "$(wc -l < $T/after)" -le 1 ] || sed -i 1d $T/after; printf 'tier1\t%s\ntier2\t\n' "$l"
        else printf 'tier1\tfailure\ntier2\t\n'; fi;;
   esac;;
esac
SH
chmod +x "$T/gh"; printf '#!/bin/sh\necho "$1" >> "%s/sleeps"\n' "$T" > "$T/sleep"; chmod +x "$T/sleep"
printf '# header\ntest_flaky.sh me 2026-11-11 #1\ntest_old.sh me 2000-01-01 #2\n' > "$T/kf"
export GH="$T/gh" RED_SLEEP="$T/sleep" RED_TIER1_WAIT=0 RED_FREEZE="$T/freeze" RED_FLAKY_LOG="$T/flaky.log" KNOWN_FLAKY="$T/kf" RED_TODAY=2026-11-05 RED_RERUN_POLL=10 RED_RERUN_WAIT=60
log() { printf '2026-11-05T10:00:00Z FLAKY scripts/%s: exit 1 in the parallel run, then passed when re-run alone\nrun-tests-parallel: FAILED (flaky: scripts/%s)\n' "$1" "$1"; }
case_() {  # case_ FAILLOG-TEST... ; set $T/after first (the rerun's Tier 1 conclusions, one per look); runs red-check: rc, out
  rm -f "$T/gh.calls" "$T/sleeps" "$T/attempt" "$T/refuse" "$T/flaky.log"; echo 1 > "$T/attempt"
  : > "$T/faillog"; for t in "$@"; do log "$t" >> "$T/faillog"; done
  "$rcheck" "${ARGS[@]}" > "$T/out" 2>&1 && rc=0 || rc=$?; }
reruns() { grep -c '^run rerun' "$T/gh.calls" || true; }; ARGS=()
# 1. a listed failure, the rerun is green (after two looks that find it still running): landing proceeds; one rerun, a log line, two sleeps
printf '%s\n' '' '' success > "$T/after"; case_ test_flaky.sh
[ "$rc" = 0 ] && [ "$(reruns)" = 1 ] && grep -q 'run rerun 77 --failed' "$T/gh.calls" && [ "$(wc -l < "$T/sleeps")" = 2 ] && [ "$(wc -l < "$T/flaky.log")" = 1 ] && grep -q 'test_flaky.sh: rerun --failed: green' "$T/flaky.log" && ran_case || fail "a listed flake with a green rerun did not pass ($rc, reruns $(reruns)): $(cat "$T/out") $(cat "$T/flaky.log")"
# 2. a failure that is not listed: red, NO rerun
printf 'success\n' > "$T/after"; case_ test_other.sh
[ "$rc" = 10 ] && [ "$(reruns)" = 0 ] && [ ! -e "$T/flaky.log" ] && grep -q 'not on the known-flaky list' "$T/out" && ran_case || fail "a non-listed failure was not red without a rerun ($rc, reruns $(reruns)): $(cat "$T/out")"
# 3. a listed failure whose rerun is red: red, one rerun, the log says red
printf 'failure\n' > "$T/after"; case_ test_flaky.sh
[ "$rc" = 10 ] && [ "$(reruns)" = 1 ] && grep -q 'rerun --failed: red' "$T/flaky.log" && ran_case || fail "a listed flake with a red rerun was not red ($rc): $(cat "$T/out")"
# 4. the rerun never finishes in RED_RERUN_WAIT (60 s: six 10 s sleeps): red, the log says timeout
printf '\n' > "$T/after"; case_ test_flaky.sh
[ "$rc" = 10 ] && [ "$(reruns)" = 1 ] && [ "$(awk '{s+=$1} END {print s}' "$T/sleeps")" = 60 ] && grep -q 'rerun --failed: timeout' "$T/flaky.log" && ran_case || fail "a rerun that never finishes was not red after the wait ($rc): $(cat "$T/out")"
# 5. a mix of a listed and a non-listed test: red, no rerun; an EXPIRED entry is not listed: red, no rerun
printf 'success\n' > "$T/after"; case_ test_flaky.sh test_other.sh
[ "$rc" = 10 ] && [ "$(reruns)" = 0 ] && ran_case || fail "a listed + a non-listed failure was rerun or not red ($rc)"
case_ test_old.sh; [ "$rc" = 10 ] && [ "$(reruns)" = 0 ] && ran_case || fail "an EXPIRED entry was rerun or not red ($rc): $(cat "$T/out")"
RED_TODAY=2000-01-01 case_ test_old.sh; [ "$rc" = 0 ] && [ "$(reruns)" = 1 ] && ran_case || fail "the same entry on its expiry day was not listed ($rc)"
# 6. a failure that names no test (a build failure): red, no rerun; an already rerun run (attempt 2): red, no second rerun; a refused rerun: red, logged
case_; [ "$rc" = 10 ] && [ "$(reruns)" = 0 ] && ran_case || fail "a failure naming no test was rerun or not red ($rc)"
case_ test_flaky.sh; : > "$T/gh.calls"; echo 2 > "$T/attempt"; printf 'failure\n' > "$T/after"; "$rcheck" > "$T/out" 2>&1 && rc=0 || rc=$?
[ "$rc" = 10 ] && [ "$(reruns)" = 0 ] && grep -q 'no second rerun' "$T/out" && ran_case || fail "a run on its second attempt was rerun again or not red ($rc): $(cat "$T/out")"
rm -f "$T/gh.calls" "$T/attempt" "$T/flaky.log"; echo 1 > "$T/attempt"; touch "$T/refuse"; "$rcheck" > "$T/out" 2>&1 && rc=0 || rc=$?
[ "$rc" = 10 ] && [ "$(reruns)" = 1 ] && grep -q 'rerun --failed: refused' "$T/flaky.log" && ran_case || fail "a refused rerun was not red and logged ($rc): $(cat "$T/out")"; rm -f "$T/refuse"
# 7. the PR is the fix: it lands on the red main with no rerun
printf 'success\n' > "$T/after"; ARGS=(--title "fix(tests): x"); case_ test_flaky.sh; [ "$rc" = 0 ] && [ "$(reruns)" = 0 ] && ran_case || fail "a fix PR was rerun for or blocked ($rc)"; ARGS=()
# 8. the real list is well formed (its lint), and the lander's own tests are in the serial group
env -u KNOWN_FLAKY scripts/lint-known-flaky.sh >/dev/null && ran_case || fail "scripts/known-flaky.txt does not pass its lint"
for t in test_land test_known_flaky test_tier2_revert test_tier2_watchdog; do grep -qE "^serial=\\(([^)]* )?scripts/$t\\.sh[ )]" scripts/tier1.sh && ran_case || fail "$t is not in the serial group of scripts/tier1.sh"; done
ran_done test_known_flaky
echo "known-flaky: a listed test's failure on main is rerun once (green => landing proceeds, red or no result => red, logged); an unlisted, mixed, expired, unnamed, already-rerun or refused case is red without a second rerun; a fix PR needs none: ok"
