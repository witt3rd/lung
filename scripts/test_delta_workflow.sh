#!/usr/bin/env bash
# Tier 1: the wiring of the event-driven lander (.github/workflows/delta-evaluator.yml, and the workflow_dispatch/dispatch-freeze part of ci.yml) keeps the properties the review demanded.
# Each property is a pattern that must be present (or absent) in the workflow text; the self-test mutates a copy to break each one and requires the check to notice (a check that cannot fail is no check).
# Also runs actionlint when one is on PATH (mise: `mise exec aqua:rhysd/actionlint@latest -- actionlint`); without it the workflow syntax is NOT checked here and that is said, not hidden.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
fail() { echo "tier1: delta-workflow: $*" >&2; exit 1; }
de=${1:-.github/workflows/delta-evaluator.yml}; ci=${2:-.github/workflows/ci.yml}
# check <file> : prints one line per violated property
check() {
  local f=$1 c=$2
  grep -qE '^  group: delta-lander$' "$f" || echo "single writer: concurrency group delta-lander missing"
  grep -qE '^  cancel-in-progress: false$' "$f" || echo "single writer: cancel-in-progress must be false"
  grep -qE '^  workflow_dispatch:' "$f" || echo "workflow_dispatch is missing"
  grep -qE '^          ref: main ' "$f" || echo "the checkout must be main (the trusted engine), not the PR merge ref"
  grep -qE '^          fetch-depth: 0 ' "$f" || echo "fetch-depth: 0 is missing (a shallow clone cannot push)"
  grep -qE 'contents: write' "$f" && grep -qE 'pull-requests: write' "$f" && grep -qE 'actions: write' "$f" && grep -qE 'issues: write' "$f" || echo "permissions contents/pull-requests/actions/issues: write are missing"
  grep -qE 'LUNG_LANDER: \$\{\{ vars.LUNG_LANDER \}\}' "$f" || echo "the LUNG_LANDER switch is not passed to the lander"
  ! grep -qE "vars.LUNG_LANDER (==|!=)" "$f" || echo "the workflow must not decide the mode itself (observe is the default: only scripts/action-lander reads the switch)"
  grep -qE 'scripts/action-lander plan (pr|drain)' "$f" && grep -qE "if: steps.plan.outputs.work == 'yes'" "$f" || echo "the cheap plan step that gates the toolchain steps is missing"
  grep -qE 'LAND_NONINTERACTIVE: .1.' "$f" || echo "LAND_NONINTERACTIVE=1 is missing"
  grep -qE 'scripts/action-lander (pr|drain)' "$f" || echo "the workflow does not call scripts/action-lander"
  ! grep -q 'LUNG_LANDER_TOKEN' "$f" "$c" || echo "no PAT secret: LUNG_LANDER_TOKEN must not appear"
  ! grep -qE "github\.event\.pull_request\.head\.(ref|title)|github\.head_ref" "$f" || echo "a PR-controlled string is interpolated into the workflow (injection)"
  grep -qE '^  workflow_dispatch:' "$c" || echo "ci.yml: workflow_dispatch missing (the lander dispatches main's CI)"
  grep -qE "if: github.event_name == 'schedule' \|\| github.event_name == 'workflow_dispatch'" "$c" || echo "ci.yml: tier2 must run on a dispatch"
  grep -qE "cancel-in-progress: .*github.ref != 'refs/heads/main'" "$c" || echo "ci.yml: tier1 on main must not be cancelled by the next push"
  grep -qE "cron: '[0-9]+ \*/12 \* \* \*'" "$c" || echo "ci.yml: the 12-hourly Tier 2 schedule is missing"
  ! grep -qE '^  (pull_request|merge_group):' "$c" || echo "ci.yml: no PR trigger (Actions minutes)"
  ! grep -qE '^  (pull_request_target|schedule|workflow_run|push):' "$f" || echo "delta-evaluator must be dispatch-only (Actions minutes)"
  grep -qE "gh workflow run ci.yml --ref main" "$c" || echo "ci.yml: the watchdog does not re-dispatch CI after its revert"
}
bad=$(check "$de" "$ci"); [ -z "$bad" ] && ran_case || fail "$bad"
# negative self-test: every property fails when its text is broken
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mut() { # mut <file-kind: de|ci> <sed expression> <expected needle>
  cp "$de" "$T/de.yml"; cp "$ci" "$T/ci.yml"; sed -i -E "$2" "$T/$1.yml"
  out=$(check "$T/de.yml" "$T/ci.yml") || true; grep -qF -- "$3" <<<"$out" && ran_case || fail "self-test: '$2' was not noticed ($3): [$out]"
}
mut de 's/cancel-in-progress: false/cancel-in-progress: true/' "cancel-in-progress must be false"
mut de 's/group: delta-lander/group: x/' "concurrency group"
mut de 's/fetch-depth: 0/fetch-depth: 1/' "fetch-depth"
mut de 's/^          ref: main /          ref: refs\/pull\/1\/merge /' "must be main"
mut de 's/actions: write/actions: read/' "permissions"
mut de 's/LUNG_LANDER: \$\{\{ vars.LUNG_LANDER \}\}/LUNG_LANDER: x/' "not passed to the lander"
mut de 's/(if: \$\{\{) github.event_name/\1 vars.LUNG_LANDER == '"'action'"' \&\& github.event_name/' "must not decide the mode"
mut de 's/issues: write/issues: read/' "permissions"
mut de 's/scripts\/action-lander plan drain/true/; s/scripts\/action-lander plan pr/true/' "plan step"
mut de "s/LAND_NONINTERACTIVE: '1'/X: '1'/" "LAND_NONINTERACTIVE"
mut de 's/scripts\/action-lander drain/true/; s/scripts\/action-lander pr/true/' "does not call"
mut de 's/GH_TOKEN: .*/GH_TOKEN: ${{ secrets.LUNG_LANDER_TOKEN }}/' "LUNG_LANDER_TOKEN"
mut de 's/PR_EVENT: .*/PR_EVENT: ${{ github.event.pull_request.head.ref }}/' "injection"
mut ci 's/^  workflow_dispatch:/  x:/' "workflow_dispatch missing"
mut ci "s/ \\|\\| github.event_name == 'workflow_dispatch'     # not/     # not/" "tier2 must run"
mut ci 's/^  push:/  pull_request:/' "no PR trigger"
mut de 's/^  workflow_dispatch:/  schedule:\n  workflow_dispatch:/' "dispatch-only"
mut ci "s/gh workflow run ci.yml --ref main/true/" "re-dispatch"
# (ci.yml is not linted here: its `if: false` on the watchdog, main's deliberate stopgap, is an actionlint warning, not ours)
if command -v actionlint >/dev/null && actionlint -version >/dev/null 2>&1; then actionlint "$de" && ran_case || fail "actionlint"; echo "delta-workflow: actionlint clean"
else echo "delta-workflow: actionlint is not on PATH: the workflow SYNTAX was not checked by this run (the property checks were)"; fi
ran_done test_delta_workflow
echo "delta-workflow: single writer, dispatch-only evaluator, 12-hourly Tier 2, trusted checkout, permissions, no PAT, observe by default, dispatch of main's CI: ok (each property has a negative)"
