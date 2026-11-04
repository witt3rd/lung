#!/usr/bin/env bash
# The test scripts Tier 1 runs in parallel: every scripts/test_*.sh, sorted, except the Tier 2 acceptance runs (scripts/test_e2e_*.sh: minutes long, run by
# scripts/tier2.sh). Adding a test script edits no shared file (write reservations): the name IS the declaration. A script that LOOKS like a test but would
# never be picked up (foo_test.sh, test-foo.sh, tests_foo.sh, test.sh) is an error, not a silent skip. ROOT overrides the repository root (self-test only).
export LC_ALL=C
set -euo pipefail
cd "${ROOT:-$(dirname "$0")/..}"
for f in scripts/*_test.sh scripts/test-*.sh scripts/tests_*.sh scripts/test.sh; do
  [ -e "$f" ] && { echo "list-tests: $f looks like a test script but is not named scripts/test_<name>.sh: it would never run" >&2; exit 1; }
done
list() { for f in scripts/test_*.sh; do
  [ -e "$f" ] || { echo "list-tests: no scripts/test_*.sh found" >&2; exit 1; }
  case $f in scripts/test_e2e_*.sh) ;; *) echo "$f";; esac
done; }
# --since REF: the set only grows. A test script that REF (the merge-base with main) ran and this tree does not is an error: deleting or renaming a test is a
# decision for whoever owns the gate, never a side effect of an edit (the glob made the list implicit, so this is what keeps "the same scripts run" checkable).
if [ "${1:-}" = --since ]; then
  ref=${2:?usage: list-tests.sh [--since REF]}; now=$(list)
  old=$(git ls-tree --name-only "$ref" scripts/ | grep -E '^scripts/test_[^/]*\.sh$' | grep -v '^scripts/test_e2e_' || true)
  gone=$(comm -23 <(printf '%s\n' "$old" | LC_ALL=C sort) <(printf '%s\n' "$now" | LC_ALL=C sort) | sed '/^$/d')
  [ -z "$gone" ] || { echo "list-tests: test script(s) run at $ref are gone: $(echo $gone)" >&2; exit 1; }
  exit 0
fi
list
