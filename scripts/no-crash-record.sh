#!/usr/bin/env bash
# Tier 1 wrapper around scripts/lib-no-crash-record.sh, one plain command per call so tier1.sh stays plain steps: `begin` stamps the start in $TMPDIR (Tier 1's private run dir),
# `end` FAILS when coredumpctl gained a record for a test executable since (skips with a note without coredumpctl).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-no-crash-record.sh
f="${TMPDIR:?no-crash-record: TMPDIR unset}/no-crash-record.t0"
case "${1:-}" in
  begin) nocrash_begin; echo "$nocrash_t0" > "$f";;
  end) nocrash_t0=$(cat "$f"); nocrash_end;;
  *) echo "usage: no-crash-record.sh begin|end" >&2; exit 2;;
esac
