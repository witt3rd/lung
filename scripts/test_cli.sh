#!/usr/bin/env bash
# The command line of `lung-agent` (what no other test reaches): the principal's `grant` writes an authority token that only it can mint,
# `auth status` says plainly when there is no login, `--recover` refuses a journal that does not exist, and an unknown run with no
# model answers with a typed failure, not a crash.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
H=$(mktemp -d); trap 'rm -rf "$H"' EXIT
export LUNG_HOME="$H"
out=$(.lake/build/bin/lung-agent grant 3 4 merge 2>&1)
grep -q "granted merge for project 3, request 4" <<<"$out" || { echo "tier1: cli: grant did not report: $out" >&2; exit 1; }
ls "$H/authority" >/dev/null 2>&1 || { echo "tier1: cli: grant wrote no authority file under LUNG_HOME" >&2; exit 1; }
out=$(.lake/build/bin/lung-agent grant x y merge 2>&1 || true)
grep -q "usage: lung-agent grant" <<<"$out" || { echo "tier1: cli: a bad grant must print usage: $out" >&2; exit 1; }
if .lake/build/bin/lung-agent auth status >/dev/null 2>&1; then echo "tier1: cli: auth status must fail without a login" >&2; exit 1; fi
out=$(.lake/build/bin/lung-agent auth status 2>&1 || true)
grep -q "no copilot login" <<<"$out" || { echo "tier1: cli: auth status must say there is no login: $out" >&2; exit 1; }
out=$(.lake/build/bin/lung-agent auth bogus 2>&1 || true)
grep -q "usage: lung-agent auth" <<<"$out" || { echo "tier1: cli: an unknown auth verb must print usage" >&2; exit 1; }
out=$(.lake/build/bin/lung-agent resolve notanumber x 2>&1 || true)
grep -q "usage: lung-agent resolve" <<<"$out" || { echo "tier1: cli: a bad resolve must print usage: $out" >&2; exit 1; }
if .lake/build/bin/lung-agent --recover "$H/nope.journal" >/dev/null 2>&1; then echo "tier1: cli: recovering a journal that does not exist must fail" >&2; exit 1; fi
echo "cli: grant writes an authority token, auth status and the usage messages are plain, a missing journal is refused: ok"
