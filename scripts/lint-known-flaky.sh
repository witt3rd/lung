#!/usr/bin/env bash
# Lint: scripts/known-flaky.txt is DEBT, not a place to hide a flake (scripts/red-check reruns main's failed Tier 1 once for a listed test). Per entry `test_name owner YYYY-MM-DD issue#`:
#   1. four fields; the name is an existing scripts/test_*.sh, listed once; the owner is not empty; the date is a real date AT MOST 7 DAYS FROM TODAY (the expiry: an expired entry is red-check's plain failure);
#   2. the issue is `#N` or `-`, and a test that GUARDS the lander, red-check or the gates themselves (its text names scripts/land, red-check, tier1, tier2, the run-tests runner, a gate...) needs a root-cause issue `#N`.
# The lint has a negative self-test (a scratch list: every bad shape must fail, a good one pass). Usage: scripts/lint-known-flaky.sh   (env for the self-test: KNOWN_FLAKY, KF_TESTS_DIR, LINT_TODAY)
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
guard_re='scripts/(land|red-check|tier1|tier2|run-tests|known-flaky|gate-|baseline-|protected-|regen-|lint-|cgate|ClosureGate|select-tests|infra-re)'
check() {  # check LIST TESTSDIR TODAY: prints one line per violation
  local list=$1 dir=$2 today=$3 max n o d i x seen=" " ln=0 line
  max=$(date -u -d "$today +7 days" +%F)
  while IFS= read -r line || [ -n "$line" ]; do ln=$((ln + 1))
    case $line in ''|'#'*) continue;; esac
    read -r n o d i x <<<"$line"
    if [ -z "${i:-}" ] || [ -n "${x:-}" ]; then echo "line $ln: want 'test_name owner YYYY-MM-DD issue#': $line"; continue; fi
    [[ "$n" =~ ^test_[A-Za-z0-9_-]+\.sh$ ]] && [ -f "$dir/$n" ] || echo "line $ln: $n is not an existing test script"
    case $seen in *" $n "*) echo "line $ln: $n is listed twice";; esac; seen="$seen$n "
    if ! [[ "$d" =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}$ ]] || ! date -u -d "$d" +%F >/dev/null 2>&1; then echo "line $ln: $n: the expiry '$d' is not a date (YYYY-MM-DD)"
    elif [[ "$d" > "$max" ]]; then echo "line $ln: $n: the expiry $d is more than 7 days from today ($today): at most $max"; fi
    [[ "$i" =~ ^(#[0-9]+|-)$ ]] || echo "line $ln: $n: the issue '$i' is not #N or -"
    if [ -f "$dir/$n" ] && grep -Eq "$guard_re" "$dir/$n" && ! [[ "$i" =~ ^#[0-9]+$ ]]; then echo "line $ln: $n guards the lander, red-check or the gates: it needs a root-cause issue number (#N)"; fi
  done < "$list"
}
today=${LINT_TODAY:-$(date -u +%F)}
if [ -z "${KNOWN_FLAKY:-}" ]; then
  # negative self-test on a scratch list: every bad entry fails (and says why), the good one passes
  t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; echo 'scripts/land' > "$t/test_guard.sh"; echo 'echo hi' > "$t/test_plain.sh"
  max=$(date -u -d "$today +7 days" +%F); far=$(date -u -d "$today +8 days" +%F)
  while IFS='|' read -r want entry; do
    printf '%s\n' "$entry" > "$t/list"; got=$(check "$t/list" "$t" "$today")
    if [ "$want" = ok ]; then [ -z "$got" ] || { echo "lint-known-flaky: self-test: a good entry was flagged: $entry: $got" >&2; exit 1; }
    else [[ "$got" == *"$want"* ]] || { echo "lint-known-flaky: self-test: not flagged ($want): $entry (got: $got)" >&2; exit 1; }; fi
  done <<EOT
ok|test_guard.sh me $max #12
ok|test_plain.sh me $max -
7 days|test_plain.sh me $far -
needs a root-cause issue|test_guard.sh me $max -
not an existing test|test_nothere.sh me $max -
not a date|test_plain.sh me 2026-13-45 -
not #N or -|test_plain.sh me $max issue-12
want 'test_name|test_plain.sh me $max
want 'test_name|test_plain.sh me $max #1 extra
EOT
  printf 'test_plain.sh me %s -\ntest_plain.sh me %s -\n' "$max" "$max" > "$t/list"; [[ "$(check "$t/list" "$t" "$today")" == *"listed twice"* ]] || { echo "lint-known-flaky: self-test: a duplicate was not flagged" >&2; exit 1; }
fi
list=${KNOWN_FLAKY:-scripts/known-flaky.txt}; bad=$(check "$list" "${KF_TESTS_DIR:-scripts}" "$today")
[ -z "$bad" ] || { echo "lint-known-flaky: $list:" >&2; echo "$bad" >&2; exit 1; }
n=$(grep -Evc '^(#|[[:space:]]*$)' "$list" || true); echo "lint-known-flaky: $n entr$([ "$n" = 1 ] && echo y || echo ies) (debt: fix and remove), ok"
