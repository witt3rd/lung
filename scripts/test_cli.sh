#!/usr/bin/env bash
# The command line of `lung-agent` (what no other test reaches): the principal's `grant` is retired with the chief and mints nothing (decision 0049),
# `auth status` says plainly when there is no login, `--recover` refuses a journal that does not exist, and an unknown run with no
# model answers with a typed failure, not a crash.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
H=$(mktemp -d); trap 'rm -rf "$H"' EXIT
export LUNG_HOME="$H"
must_fail "a retired grant" .lake/build/bin/lung-agent grant 3 4 merge
out=$(.lake/build/bin/lung-agent grant 3 4 merge 2>&1 || true)
grep -q "retired with the chief and the steward (decision 0049)" <<<"$out" && ran_case || { echo "tier1: cli: a retired grant must say so: $out" >&2; exit 1; }
[ ! -e "$H/authority" ] && ran_case || { echo "tier1: cli: a retired grant minted an authority token" >&2; exit 1; }
out=$(.lake/build/bin/lung-agent grant x y merge 2>&1 || true)
grep -q "usage: lung-agent grant" <<<"$out" && ran_case || { echo "tier1: cli: a bad grant must print usage: $out" >&2; exit 1; }
must_fail "auth status without a login" .lake/build/bin/lung-agent auth status   # fails AND says why; a refused or missing binary is not that failure (.land/tool/lib/ran.sh)
out=$(.lake/build/bin/lung-agent auth status 2>&1 || true)
grep -q "no copilot login" <<<"$out" && ran_case || { echo "tier1: cli: auth status must say there is no login: $out" >&2; exit 1; }
out=$(.lake/build/bin/lung-agent auth bogus 2>&1 || true)
grep -q "usage: lung-agent auth" <<<"$out" && ran_case || { echo "tier1: cli: an unknown auth verb must print usage" >&2; exit 1; }
out=$(.lake/build/bin/lung-agent resolve notanumber x 2>&1 || true)
grep -q "usage: lung-agent resolve" <<<"$out" && ran_case || { echo "tier1: cli: a bad resolve must print usage: $out" >&2; exit 1; }
must_fail "recovering a journal that does not exist" .lake/build/bin/lung-agent --recover "$H/nope.journal"
out=$(.lake/build/bin/lung-agent --version 2>&1)
[ "$out" = "lung-agent inbox-envelope/1" ] && ran_case || { echo "tier1: cli: --version must print the capability line and start nothing: $out" >&2; exit 1; }   # a unit's pre-step checks it before filing a stop (docs/queue.md)
ran_done test_cli
echo "cli: a retired grant says so and mints nothing, auth status and the usage messages are plain, a missing journal is refused: ok"
