#!/usr/bin/env bash
# The call breaker: a hard machine-wide ceiling on model calls (a recursive steward once made 585+ paid calls). With a cap of 1 the
# second call on this machine in the hour is refused before it reaches the provider, and a refusal is a quota failure (never retried).
set -euo pipefail
cd "$(dirname "$0")/.."
H=$(mktemp -d); trap 'rm -rf "$H"' EXIT
out=$(LUNG_HOME="$H" LUNG_CALLS_PER_HOUR=1 LUNG_BASE_URL=http://127.0.0.1:9/v1 LUNG_JOURNAL="$H/j" .lake/build/bin/lung-agent "hi" 2>&1 || true)
printf '%s' "$out" | grep -q "call breaker open" || { echo "tier1: the call breaker did not open: $out" >&2; exit 1; }
printf '%s' "$out" | grep -q "ProviderClass.quota" || { echo "tier1: a breaker refusal must be a quota failure: $out" >&2; exit 1; }
[ "$(wc -l < "$H/calls.log")" = 1 ] || { echo "tier1: the breaker log must hold exactly the one allowed call" >&2; exit 1; }
echo "call breaker: refuses past its cap, as a quota failure, with one call recorded: ok"
