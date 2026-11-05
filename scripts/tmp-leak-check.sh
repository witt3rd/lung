#!/usr/bin/env bash
# Tier 1: the test run must not leak into the shared temp directory (a past run left tens of thousands of directories in /tmp and exhausted its inodes). `begin` records
# what is in the base temp directory (the parent of Tier 1's private TMPDIR, or LEAK_BASE); `end` FAILS naming any new entry that is not Tier 1's own run directory
# (lung-tier1.*) or another concurrent run's. Tests must use mktemp -d (under the private TMPDIR) and remove it. Negative self-test: scripts/test_tmp_leak_check.sh.
# fm-* entries are firstmate infrastructure (fm-remote-*) that other processes on a shared host create in /tmp during a run: not lung's, so ignored.
set -euo pipefail
base=${LEAK_BASE:-$(dirname "${TMPDIR:-/tmp/x}")}
snap=${LEAK_SNAP:-${TMPDIR:?tmp-leak-check: TMPDIR unset}/tmp-leak.snap}
list() { find "$base" -mindepth 1 -maxdepth 1 -printf '%f\n' 2>/dev/null | { grep -Ev '^(lung-tier1|fm-)' || true; } | LC_ALL=C sort; }
case "${1:-}" in
  begin) list > "$snap";;
  end) new=$(LC_ALL=C comm -13 "$snap" <(list))
       if [ -n "$new" ]; then echo "tmp-leak-check: FAILED: the run left entries in $base (a test must clean up after itself: mktemp -d and trap rm -rf):" >&2; sed "s/^/  /" <<<"$new" >&2; exit 1; fi
       echo "tmp-leak-check: ok (no new entry in $base)";;
  *) echo "usage: tmp-leak-check.sh begin|end" >&2; exit 2;;
esac
