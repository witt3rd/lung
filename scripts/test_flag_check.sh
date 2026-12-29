#!/usr/bin/env bash
# Offline process-boundary test of `lung-check` flag-check subcommands (decision 0081, I-10 rf-check-4):
# - `--flag-check --report --json`: exits 0 with valid JSON (`ev == "flag_check"`, `mode == "flag-check"`,
#   `ok == true`), non-empty `switches` and `envReads`, well-typed entries, and unlisted subsets.
# - `--bool-switches --json` / `--bool-switches --report`: isolates switch checking (empty unwired/env lists),
#   exits 1 iff `unlistedSwitches` is non-empty (0 otherwise), and prints human summary in `--report` mode.
# - `--unwired-spec --report --json` and `--allow-unwired MOD`: isolates unwired-spec checking and verifies
#   `--allow-unwired` removes the named module from `unlistedUnwired` without altering `unwiredSpecs`.
# - Invalid CLI options / missing option arguments exit 2 with empty stdout and stderr naming the error.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

LC=$PWD/.lake/build/bin/lung-check
[ -x "$LC" ] || { echo "tier1: flag-check: missing binary $LC" >&2; exit 1; }
# Hold through importModules, not just compilation: concurrent ClosureGate and
# flag-check imports stalled lease renewal in the pool (delivery 7905).
exec 9>.lake/test-build.lock
flock 9
lake build LungSpec Lung Lung.OrchestrateExe Lung.QueueExe Lung.StewardExe Lung.WorkExe Lung.ServeExe Lung.DispatchExe Lung.JudgeReportExe Lung.TelemetryExe Lung.OnboardExe >/dev/null

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-flag-check.XXXXXX")
trap 'rm -rf -- "$T"' EXIT

fail() {
  echo "tier1: flag-check: $1" >&2
  [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2
  exit 1
}

run_lc() {
  local rc=0
  "$LC" "$@" > "$T/out" 2> "$T/err" || rc=$?
  printf '%s' "$rc" > "$T/rc"
}

assert_fail2() {
  local label=$1 pattern=$2 rc
  rc=$(cat "$T/rc")
  [ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -qE "$pattern" "$T/err" && ran_case ||
    fail "$label: expected exit=2 empty stdout matching '$pattern', got exit=$rc out='$(cat "$T/out")'"
}

# 1. CLI usage / missing-argument errors (exit 2, empty stdout)
run_lc --flag-check --bogus-flag
assert_fail2 "unknown option" '^lung-check flag-check: unknown flag-check option: --bogus-flag$'

run_lc --bool-switches --allow-switch
assert_fail2 "missing --allow-switch arg" '^lung-check bool-switches: --allow-switch requires a definition name$'

run_lc --unwired-spec --allow-unwired
assert_fail2 "missing --allow-unwired arg" '^lung-check unwired-spec: --allow-unwired requires a module name$'

run_lc --flag-check --allow-env
assert_fail2 "missing --allow-env arg" '^lung-check flag-check: --allow-env requires an environment variable name$'

# 2. `--flag-check --report --json`: full report schema and subset invariants (no hardcoded open-flag counts)
run_lc --flag-check --report --json
rc=$(cat "$T/rc")
[ "$rc" = 0 ] && [ ! -s "$T/err" ] && ran_case ||
  fail "--flag-check --report --json: expected exit=0 empty stderr, got exit=$rc"

cp "$T/out" "$T/flag_check.json"
python3 - "$T/flag_check.json" <<'PY' && ran_case || fail "--flag-check --report --json: schema or subset invariant failed"
import json, sys

d = json.load(open(sys.argv[1]))
assert d.get("ev") == "flag_check", d.get("ev")
assert d.get("mode") == "flag-check", d.get("mode")
assert d.get("ok") is True, d.get("ok")

for k in ("switches", "unlistedSwitches", "unwiredSpecs", "unlistedUnwired", "envReads", "unlistedEnvs"):
    assert isinstance(d.get(k), list), f"{k} is not a list"

assert len(d["switches"]) > 0, "expected non-empty switches"
assert len(d["envReads"]) > 0, "expected non-empty envReads"

for s in d["switches"]:
    assert isinstance(s.get("name"), str) and s["name"], s
    assert isinstance(s.get("module"), str) and s["module"], s
    assert isinstance(s.get("signature"), str) and s["signature"], s

for u in d["unwiredSpecs"]:
    assert isinstance(u.get("module"), str) and u["module"], u
    assert isinstance(u.get("defs"), int) and u["defs"] > 0, u

for e in d["envReads"]:
    assert isinstance(e.get("name"), str) and e["name"], e
    assert isinstance(e.get("source"), str) and e["source"], e
    assert e.get("kind") in ("IO.getEnv", "script"), e

sw_names = {s["name"] for s in d["switches"]}
assert {s["name"] for s in d["unlistedSwitches"]} <= sw_names

uw_mods = {u["module"] for u in d["unwiredSpecs"]}
assert {u["module"] for u in d["unlistedUnwired"]} <= uw_mods

env_keys = {(e["name"], e["source"], e["kind"]) for e in d["envReads"]}
assert {(e["name"], e["source"], e["kind"]) for e in d["unlistedEnvs"]} <= env_keys
PY

# 3. `--bool-switches --json` (non-report): isolates switches and sets exit code from unlistedSwitches
run_lc --bool-switches --json
rc=$(cat "$T/rc")
[ ! -s "$T/err" ] && ran_case || fail "--bool-switches --json: unexpected stderr"
python3 - "$T/out" "$rc" <<'PY' && ran_case || fail "--bool-switches --json: exit code or payload mismatch"
import json, sys

d = json.load(open(sys.argv[1]))
rc = int(sys.argv[2])
assert d.get("ev") == "flag_check", d.get("ev")
assert d.get("mode") == "bool-switches", d.get("mode")
assert len(d["switches"]) > 0, "expected non-empty switches"
assert d["unwiredSpecs"] == [] and d["unlistedUnwired"] == []
assert d["envReads"] == [] and d["unlistedEnvs"] == []

if d["unlistedSwitches"]:
    assert d["ok"] is False and rc == 1, (d["ok"], rc)
else:
    assert d["ok"] is True and rc == 0, (d["ok"], rc)
PY

# 4. `--bool-switches --report` (human-readable): prints only the bool-switches summary
run_lc --bool-switches --report
rc=$(cat "$T/rc")
[ "$rc" = 0 ] && [ ! -s "$T/err" ] &&
  grep -q '^flag-check: bool-switches=[0-9][0-9]* unlisted=[0-9][0-9]*$' "$T/out" &&
  ! grep -q '^flag-check: unwired-specs=' "$T/out" &&
  ! grep -q '^flag-check: env-reads=' "$T/out" && ran_case ||
  fail "--bool-switches --report: unexpected exit=$rc or summary output"

# 5. `--unwired-spec --report --json` and `--allow-unwired` override
run_lc --unwired-spec --report --json
rc=$(cat "$T/rc")
[ "$rc" = 0 ] && [ ! -s "$T/err" ] && ran_case ||
  fail "--unwired-spec --report --json: expected exit=0 empty stderr, got exit=$rc"

cp "$T/out" "$T/unwired.json"
first_unwired=$(python3 - "$T/unwired.json" <<'PY'
import json, sys

d = json.load(open(sys.argv[1]))
assert d.get("ev") == "flag_check", d.get("ev")
assert d.get("mode") == "unwired-spec", d.get("mode")
assert d.get("ok") is True, d.get("ok")
assert d["switches"] == [] and d["unlistedSwitches"] == []
assert d["envReads"] == [] and d["unlistedEnvs"] == []
print(d["unlistedUnwired"][0]["module"] if d["unlistedUnwired"] else "")
PY
)
ran_case

if [ -n "$first_unwired" ]; then
  run_lc --unwired-spec --allow-unwired "$first_unwired" --report --json
  rc=$(cat "$T/rc")
  [ "$rc" = 0 ] && [ ! -s "$T/err" ] && ran_case ||
    fail "--unwired-spec --allow-unwired: expected exit=0 empty stderr, got exit=$rc"
  python3 - "$T/unwired.json" "$T/out" "$first_unwired" <<'PY' && ran_case || fail "--allow-unwired did not remove module from unlistedUnwired"
import json, sys

before = json.load(open(sys.argv[1]))
after = json.load(open(sys.argv[2]))
mod = sys.argv[3]
assert after["unwiredSpecs"] == before["unwiredSpecs"], "unwiredSpecs changed"
after_mods = [u["module"] for u in after["unlistedUnwired"]]
assert mod not in after_mods, f"{mod} still in unlistedUnwired"
assert len(after_mods) == len(before["unlistedUnwired"]) - 1, (len(after_mods), len(before["unlistedUnwired"]))
PY
fi

ran_done test_flag_check
echo "flag-check boundary (--flag-check, --bool-switches, --unwired-spec, --allow-unwired, CLI errors): ok"
