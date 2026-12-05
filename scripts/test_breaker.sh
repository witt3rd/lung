#!/usr/bin/env bash
# The call breaker: a hard machine-wide ceiling on model calls (a recursive steward once made 585+ paid calls). With a cap of 1 the
# second call on this machine in the hour is refused before it reaches the provider, and a refusal is a quota failure (never retried).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
H=$(mktemp -d); trap 'rm -rf "$H"' EXIT
out=$(LUNG_HOME="$H" LUNG_WINDOW=128000 LUNG_CALLS_PER_HOUR=1 LUNG_BASE_URL=http://127.0.0.1:9/v1 LUNG_JOURNAL="$H/j" .lake/build/bin/lung-agent "hi" 2>&1 || true)
grep -q "call breaker open" <<<"$out" && ran_case || { echo "tier1: the call breaker did not open: $out" >&2; exit 1; }
grep -q "ProviderClass.quota" <<<"$out" && ran_case || { echo "tier1: a breaker refusal must be a quota failure: $out" >&2; exit 1; }
[ "$(wc -l < "$H/calls.log")" = 1 ] && ran_case || { echo "tier1: the breaker log must hold exactly the one allowed call" >&2; exit 1; }
ran_done test_breaker
echo "call breaker: refuses past its cap, as a quota failure, with one call recorded: ok"
