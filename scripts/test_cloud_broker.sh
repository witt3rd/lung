#!/usr/bin/env bash
# Offline unit test of the Cloud Factory S2 Credential Broker Worker (cloud/broker/src/index.ts):
# - Verifies wrangler.jsonc Secrets Store bindings & zero Doppler references.
# - Runs cloud/broker/test/broker.test.ts via Node's native TypeScript test runner.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

fail() { echo "tier1: cloud_broker: $1" >&2; exit 1; }

[ -f cloud/broker/wrangler.jsonc ] && [ -f cloud/broker/src/index.ts ] && ran_case || fail "missing cloud/broker files"

grep -q '"secrets_store_secrets"' cloud/broker/wrangler.jsonc && ! grep -qi 'doppler' cloud/broker/wrangler.jsonc cloud/broker/src/index.ts && ran_case || fail "wrangler.jsonc missing secrets_store_secrets or references doppler"

NODE_BIN=$(command -v /usr/bin/node || command -v node)
out=$("$NODE_BIN" --test --experimental-strip-types cloud/broker/test/broker.test.ts) || { echo "$out" >&2; fail "broker.test.ts failed"; }
echo "$out" | grep -q 'fail 0' && ran_case || fail "unexpected node --test output: $out"

ran_done test_cloud_broker
