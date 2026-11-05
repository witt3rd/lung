#!/usr/bin/env bash
# Tier 1: scripts/list-tests.sh (the sorted glob Tier 1 runs in parallel) can fail. In a scratch tree: test scripts are listed sorted with the e2e
# acceptance runs left out; a NEW test script appears with no other edit; a misnamed one (would never run) is an error; an empty tree is an error.
# And the real tier1.sh declares no test script by hand any more (a stale `par scripts/test_x.sh` would run it twice).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); fail() { echo "tier1: list-tests: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; mkdir "$T/scripts"
export ROOT=$T
if "$root/scripts/list-tests.sh" 2>/dev/null; then fail "an empty tree passed"; fi
touch "$T/scripts/test_b.sh" "$T/scripts/test_a.sh" "$T/scripts/test_e2e_x.sh" "$T/scripts/helper.sh"
[ "$("$root/scripts/list-tests.sh" | tr '\n' ' ')" = "scripts/test_a.sh scripts/test_b.sh " ] && ran_case || fail "wrong list (sorted, no e2e, no helper): $("$root/scripts/list-tests.sh" | tr '\n' ' ')"
touch "$T/scripts/test_c.sh"; [ "$("$root/scripts/list-tests.sh" | wc -l)" = 3 ] && ran_case || fail "a new test script was not picked up"
for bad in scripts/foo_test.sh scripts/test-foo.sh scripts/tests_foo.sh scripts/test.sh; do
  touch "$T/$bad"; if "$root/scripts/list-tests.sh" 2>/dev/null; then fail "misnamed $bad was silently skipped"; fi; rm "$T/$bad"
done
# the set only grows (--since): in a scratch git repo a removed test script is detected, an added one and a removed e2e run are not
unset ROOT
g=$T/g; mkdir -p "$g/scripts"; ( cd "$g" && git init -q -b main . && git config user.email t@t && git config user.name t && git config core.hooksPath /dev/null
  touch scripts/test_a.sh scripts/test_b.sh scripts/test_e2e_z.sh scripts/helper.sh && git add -A && git commit -qm base
  ROOT=$g "$root/scripts/list-tests.sh" --since HEAD && ran_case || fail "an unchanged tree failed --since"
  touch scripts/test_c.sh; rm scripts/test_e2e_z.sh; ROOT=$g "$root/scripts/list-tests.sh" --since HEAD && ran_case || fail "an added test or a removed e2e run failed --since"
  rm scripts/test_b.sh; if ROOT=$g "$root/scripts/list-tests.sh" --since HEAD 2>"$T/e"; then fail "a removed test script passed --since"; fi; grep -q 'scripts/test_b.sh' "$T/e" && ran_case || fail "--since did not name the removed script"
  git mv scripts/test_a.sh scripts/test_a2.sh; if ROOT=$g "$root/scripts/list-tests.sh" --since HEAD 2>/dev/null; then fail "a renamed test script passed --since"; fi ) || exit 1
hand=$(grep -n '^par scripts/test_' scripts/tier1.sh || true)
[ -z "$hand" ] && ran_case || fail "scripts/tier1.sh declares a test script by hand: $hand"
real=$("$root/scripts/list-tests.sh"); case $'\n'$real$'\n' in *$'\nscripts/test_list_tests.sh\n'*) ;; *) fail "the real tree does not list this script";; esac
ran_done test_list_tests
echo "list-tests: ok"
