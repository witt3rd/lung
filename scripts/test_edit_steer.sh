#!/usr/bin/env bash
# Offline test (mock model, the real jail) of the edit-milestone notice EXPERIMENT (LungSpec.EditSteer, docs/decisions/0020-typed-outcomes.md), behind LUNG_EDIT_STEER=1 (off by default): at 40% and 70% of the allowance,
# while the work tree has no edit, the model is shown ONE line in the tail of that request only ("no edit yet: write your best edit now"). Read from what the mock was shown: the line is in the tail of the request that
# crosses a milestone, never in the history of the next (ephemeral: at most once per request, each notice shown on one request), never once the tree is edited, never with the flag off, never outside a git work tree.
# MOCK ONLY: whether a notice changes what a model does is the captain's later, capped, live trial.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
. scripts/git-hermetic.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
export LUNG_ORIENT=0 LUNG_SKILLS=0   # hermetic: the AGENTS.md and skills on the path above TMPDIR are not an input of the prompt this test counts (the same pin as scripts/fgate.sh)
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: edit steer: $1" >&2; cat "$T/out" >&2; exit 1; }
jstr() { python3 -c 'import json,sys; print(json.dumps(sys.argv[1]))' "$1"; }
py() { printf '{"tool_calls":[{"name":"python","arguments":{"code":%s}}]}' "$(jstr "$1")"; }
BIG=$(python3 -c 'print("Fix it. " + "padding " * 4000)')     # each call costs about 10k units: with a 40k allowance the milestones are crossed on the 3rd and 4th calls, then the final call
run() {  # run NAME GIT(1|0) REPLIES-JSON [ENV...]
  local name=$1 git=$2 R=$3; shift 3
  stopmock; rm -rf "$T/work-$name" "$T/bodies-$name"; mkdir -p "$T/work-$name/docs" "$T/bodies-$name"
  [ "$git" = 1 ] && git -C "$T/work-$name" init -q && git -C "$T/work-$name" -c user.email=t@t -c user.name=t commit -q --allow-empty -m init
  MOCK_BODIES="$T/bodies-$name" MOCK_LOG="$T/mock-$name.log" mock_serve "$R"
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_BUDGET=45000 \
    LUNG_JOURNAL="$T/j-$name" LUNG_WORKDIR="$T/work-$name" LUNG_PY_STATE="$T/state-$name" "$@" \
    timeout 90 .lake/build/bin/lung-agent "$BIG" > "$T/out" 2>&1 || true
}
notices() { cat "$T/bodies-$1"/*.json 2>/dev/null | grep -o 'no edit yet' | wc -l; }
per_body_max() { local m=0 n; for f in "$T/bodies-$1"/*.json; do n=$(grep -o 'no edit yet' "$f" | wc -l); [ "$n" -le "$m" ] || m=$n; done; echo "$m"; }
recs() { grep -c '"kind":"notice"' "$T/j-$1" || true; }
READ="$(py 'print(1)'),$(py 'print(2)'),$(py 'print(3)'),$(py 'print(4)'),\"stopped\""
# A: ON, a git tree, no edit: notices are shown, each request carries at most one, the notice is not in the history of a later request, each is journaled
run A 1 "{\"replies\":[$READ]}" LUNG_EDIT_STEER=1
n=$(notices A); r=$(recs A)
[ "$n" -ge 1 ] && [ "$n" -le 2 ] && [ "$(per_body_max A)" = 1 ] && [ "$n" = "$r" ] && ran_case || fail "A: notices shown $n, journaled $r, at most one per request wanted (max $(per_body_max A))"
grep -q "40% of your allowance" "$T/bodies-A"/3.json && ran_case || fail "A: the 40% notice was not on the third request"
! grep -q "40% of your allowance" "$T/bodies-A"/4.json && ran_case || fail "A: the 40% notice leaked into the next request's history"
# B: the tree is edited first: no notice at all
run B 1 "{\"replies\":[$(py 'open("docs/a.md","w").write("x")'),$READ]}" LUNG_EDIT_STEER=1
[ "$(notices B)" = 0 ] && [ "$(recs B)" = 0 ] && ran_case || fail "B: a notice was shown although the tree had an edit"
# C: OFF (no flag): nothing, however long the run goes without an edit
run C 1 "{\"replies\":[$READ]}"
[ "$(notices C)" = 0 ] && [ "$(recs C)" = 0 ] && ran_case || fail "C: a notice was shown with the experiment off"
# D: ON but not a git work tree (the edit state is unknown): nothing
run D 0 "{\"replies\":[$READ]}" LUNG_EDIT_STEER=1
[ "$(notices D)" = 0 ] && ran_case || fail "D: a notice was shown where the edit state is unknown"
ran_done test_edit_steer
echo "edit steer (LUNG_EDIT_STEER=1, mock): the 40% and 70% notice is the tail of one request only, never in history, never with an edit, never off: ok"
