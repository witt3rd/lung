#!/usr/bin/env bash
# Tier 1: scripts/list-tests.sh (the sorted glob Tier 1 runs in parallel) can fail. In a scratch tree: test scripts are listed sorted with the e2e
# acceptance runs left out; a NEW test script appears with no other edit; a misnamed one (would never run) is an error; an empty tree is an error.
# And the real tier1.sh declares no test script by hand any more (a stale `par scripts/test_x.sh` would run it twice).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(pwd); fail() { echo "tier1: list-tests: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; mkdir "$T/scripts"
export ROOT=$T
if "$root/scripts/list-tests.sh" 2>/dev/null; then fail "an empty tree passed"; fi
touch "$T/scripts/test_b.sh" "$T/scripts/test_a.sh" "$T/scripts/test_e2e_x.sh" "$T/scripts/helper.sh"
[ "$("$root/scripts/list-tests.sh" | tr '\n' ' ')" = "scripts/test_a.sh scripts/test_b.sh " ] || fail "wrong list (sorted, no e2e, no helper): $("$root/scripts/list-tests.sh" | tr '\n' ' ')"
touch "$T/scripts/test_c.sh"; [ "$("$root/scripts/list-tests.sh" | wc -l)" = 3 ] || fail "a new test script was not picked up"
for bad in scripts/foo_test.sh scripts/test-foo.sh scripts/tests_foo.sh scripts/test.sh; do
  touch "$T/$bad"; if "$root/scripts/list-tests.sh" 2>/dev/null; then fail "misnamed $bad was silently skipped"; fi; rm "$T/$bad"
done
unset ROOT
[ -z "$(grep -n '^par scripts/test_' scripts/tier1.sh)" ] || fail "scripts/tier1.sh declares a test script by hand: $(grep -n '^par scripts/test_' scripts/tier1.sh | head -2)"
[ -n "$("$root/scripts/list-tests.sh")" ] && "$root/scripts/list-tests.sh" | grep -qx scripts/test_list_tests.sh || fail "the real tree does not list this script"
echo "list-tests: ok"
