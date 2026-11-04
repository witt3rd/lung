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
for f in scripts/test_*.sh; do
  [ -e "$f" ] || { echo "list-tests: no scripts/test_*.sh found" >&2; exit 1; }
  case $f in scripts/test_e2e_*.sh) ;; *) echo "$f";; esac
done
