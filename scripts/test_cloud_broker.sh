#!/usr/bin/env bash
# Offline unit test of the Cloud Factory S2 Credential Broker Worker (cloud/broker/src/index.ts):
# - Verifies wrangler.jsonc JSONC structure, Secrets Store bindings, non-secret vars, & zero Doppler references.
# - Runs cloud/broker/test/broker.test.ts via Node's native TypeScript test runner.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

fail() { echo "tier1: cloud_broker: $1" >&2; exit 1; }

[ -f cloud/broker/wrangler.jsonc ] && [ -f cloud/broker/src/index.ts ] && ran_case || fail "missing cloud/broker files"

! grep -qi 'doppler' cloud/broker/wrangler.jsonc cloud/broker/src/index.ts && ran_case || fail "unexpected doppler reference in cloud/broker"

python3 - cloud/broker/wrangler.jsonc <<'PY' && ran_case || fail "wrangler.jsonc missing expected S2 Secrets Store bindings or vars"
import json, re, sys

raw = open(sys.argv[1]).read()
lines = [l for l in raw.splitlines() if not re.match(r'^\s*//', l)]
cfg = json.loads("\n".join(lines))

assert cfg["name"] == "lung-credential-broker"

expected_bindings = {
    "BROKER_BEARER_TOKEN",
    "PUBLICATION_BEARER_TOKEN",
    "OPENROUTER_MGMT_KEY",
    "GITHUB_APP_PRIVATE_KEY_PEM",
    "R2_API_TOKEN",
    "R2_PARENT_ACCESS_KEY_ID",
    "CLICKHOUSE_INSERT_USER",
    "CLICKHOUSE_INSERT_PASSWORD",
}
secrets = cfg.get("secrets_store_secrets", [])
actual_bindings = {item["binding"]: item for item in secrets}
assert set(actual_bindings.keys()) == expected_bindings, f"bindings mismatch: {set(actual_bindings.keys())}"
for name, item in actual_bindings.items():
    assert item.get("store_id"), f"missing store_id for {name}"
    assert item.get("secret_name") == name, f"secret_name mismatch for {name}"

vars_cfg = cfg.get("vars", {})
for key in (
    "OPENROUTER_API_BASE",
    "GITHUB_API_BASE",
    "CLOUDFLARE_API_BASE",
    "GITHUB_TOKEN_MAX_TTL_SECONDS",
    "OPENROUTER_KEY_DEFAULT_TTL_SECONDS",
    "R2_DEFAULT_TTL_SECONDS",
    "CLICKHOUSE_DEFAULT_TTL_SECONDS",
):
    assert vars_cfg.get(key), f"missing vars.{key}"

# Root secrets must never appear in plaintext vars
assert not any(k in vars_cfg for k in expected_bindings)
PY

NODE_BIN=$(command -v /usr/bin/node || command -v node)
out=$("$NODE_BIN" --test --experimental-strip-types cloud/broker/test/broker.test.ts) || { echo "$out" >&2; fail "broker.test.ts failed"; }
echo "$out" | grep -q 'fail 0' && ran_case || fail "unexpected node --test output: $out"

ran_done test_cloud_broker
