#!/usr/bin/env bash
# Every command line of `lung-agent` (arguments, exit code, stdout, stderr, the files the principal's channel writes) against the committed transcript
# scripts/golden/cli.txt, byte for byte (docs/decisions/0001-direction.md: behaviour is pinned before it moves; the grammar is the spec's LungSpec.Cli).
# A diff is a change of behaviour: either it is a bug in the change, or the change says so and re-pins with `scripts/test_cli_golden.sh --write`.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
G=scripts/golden/cli.txt
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
scripts/cli_golden.sh > "$T/now.txt"
if [ "${1:-}" = "--write" ]; then cp "$T/now.txt" "$G"; echo "cli golden: written $G"; exit 0; fi
if ! diff -u "$G" "$T/now.txt" > "$T/diff.txt"; then echo "tier1: cli golden: a command line behaves differently from scripts/golden/cli.txt:" >&2; head -60 "$T/diff.txt" >&2; exit 1; fi
# the check can fail: one byte changed in the pinned transcript must be reported
sed '0,/^exit 0$/s//exit 1/' "$G" > "$T/mut.txt"
if diff -q "$T/mut.txt" "$T/now.txt" >/dev/null; then echo "tier1: cli golden: the comparison cannot fail" >&2; exit 1; fi
cases=$(grep -c '^== lung-agent' "$G")
[ "$cases" -ge 90 ] && ran_case || { echo "tier1: cli golden: only $cases cases pinned (the transcript is missing or truncated)" >&2; exit 1; }
ran_done test_cli_golden
echo "cli golden: $cases command lines, byte for byte (exit code, stdout, stderr, files written): ok"
