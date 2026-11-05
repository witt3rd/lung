#!/usr/bin/env bash
# Tier 1: scripts/tier1-clean hides the run's LUNG_* knobs, MOCK_*, GIT_CONFIG_* and OPENROUTER_API_KEY from Tier 1, gives it its own LUNG_HOME, keeps everything else, passes
# the arguments and returns the command's exit code; and the two callers that run a Tier 1 on behalf of a fleet member default to it (the validator gate, the lander).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
fail() { echo "tier1: tier1-clean: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
out=$(env LUNG_DEPTH=2 LUNG_ROLE=steward LUNG_CALLS_PER_HOUR=7 LUNG_HOME=/nonexistent/home MOCK_LOG=x GIT_CONFIG_COUNT=1 OPENROUTER_API_KEY=k KEEP_ME=yes LUNG_SELECT=1 LUNG_SELECT_BASE=origin/main TMPDIR="$T" TIER1_CLEAN_CMD="env" scripts/tier1-clean)
for v in LUNG_DEPTH LUNG_ROLE LUNG_CALLS_PER_HOUR MOCK_LOG GIT_CONFIG_COUNT OPENROUTER_API_KEY; do
  ! grep -q "^$v=" <<<"$out" && ran_case || fail "$v reached Tier 1"
done
grep -q '^KEEP_ME=yes$' <<<"$out" && ran_case || fail "an unrelated variable was removed"
grep -q '^LUNG_SELECT=1$' <<<"$out" && grep -q '^LUNG_SELECT_BASE=origin/main$' <<<"$out" && ran_case || fail "Tier 1's own selection switches were removed"
home=$(sed -n 's/^LUNG_HOME=//p' <<<"$out"); [ -n "$home" ] && [ "$home" != /nonexistent/home ] && ran_case || fail "Tier 1 got no scratch LUNG_HOME of its own: '$home'"
[ ! -e "$home" ] && ran_case || fail "the scratch LUNG_HOME was left behind: $home"
[ -z "$(ls -A "$T")" ] && ran_case || fail "tier1-clean left files in TMPDIR: $(ls "$T")"
[ "$(TIER1_CLEAN_CMD='printf %s' scripts/tier1-clean a b)" = ab ] && ran_case || fail "arguments were not passed on"
printf '#!/usr/bin/env bash\nexit 13\n' > "$T/exit13"; chmod +x "$T/exit13"
rc=0; TMPDIR="$T" TIER1_CLEAN_CMD="$T/exit13" scripts/tier1-clean || rc=$?
[ "$rc" = 13 ] && ran_case || fail "the command's exit code was not returned (got $rc)"
grep -q 'tier1-clean' scripts/validate_gate && grep -q 'tier1-clean' scripts/land-direct && ran_case || fail "the validator gate and the lander do not default to tier1-clean"
ran_done test_tier1_clean
echo "tier1: tier1-clean: the run's environment is hidden from Tier 1, the exit code and arguments pass through, the gate and the lander use it: ok"
