#!/usr/bin/env bash
# Offline test of `lung-work` (decision 0043): the supervised worker as a program. A real clone, a real `git worktree`, the host profile and the claim as files; the three outside tools are stubs
# (`doppler`, `lung-orchestrate`, and `lung-agent route` through the profile's lung_bin). What it pins: the branch and its uniqueness, the report written where the supervisor named it
# (atomically, and only when the orchestrator reported), a word of the pool's own as a typed `runFailed`, the evidence kept, everything the run made destroyed (and `reap` doing the same for a killed worker's leftovers).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
W=$PWD/.lake/build/bin/lung-work
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: work: $1" >&2; exit 1; }
mkdir -p "$T/bin" "$T/tool/scripts" "$T/tool/pool" "$T/tmp" "$T/home/runs"
git init -q --bare -b main "$T/origin.git"
git clone -q "$T/origin.git" "$T/clone" 2>/dev/null
( cd "$T/clone" && git config user.email t@t && git config user.name t && echo hi > README && git add -A && git commit -qm init && git push -q origin HEAD:main )
printf '#!/bin/sh\nexit 0\n' > "$T/tool/scripts/task"; chmod +x "$T/tool/scripts/task"
printf '#!/bin/sh\nwhile [ "$1" != -- ]; do shift; done; shift; exec "$@"\n' > "$T/bin/doppler"
printf '#!/bin/sh\n[ "$1" = route ] || exit 3\njq -c . "$2" >> "%s/route.log"\ncase "$ROUTE" in refuse) echo nope >&2; exit 1;; *) echo "{\\"class\\":\\"everyday\\",\\"level\\":\\"normal\\",\\"model\\":\\"routed/m\\",\\"reasoning\\":\\"low\\",\\"classSource\\":\\"router\\",\\"levelSource\\":\\"router\\"}";; esac\n' "$T" > "$T/bin/lung-agent"
printf '#!/bin/sh\ncp "$1" "%s/spec.copy"; jq -r .agent.env.LUNG_TASK_JOURNALS "$1" | { read -r j; echo journal > "$j/orch.journal"; }; echo "$LAND_ATTEMPTS $LAND_DEADLINE" > "%s/orch.env"; [ "$ORCH" = silent ] && exit 0\necho "progress"; echo "{\\"outcome\\":{\\"outcome\\":\\"done\\"},\\"landed\\":\\"0123456789abcdef\\",\\"calls\\":3,\\"promptTokens\\":10,\\"cachedTokens\\":5,\\"spent\\":42,\\"rounds\\":1}"\n' "$T" "$T" > "$T/bin/lung-orchestrate"
chmod +x "$T/bin/doppler" "$T/bin/lung-agent" "$T/bin/lung-orchestrate"
jq -n --arg tool "$T/tool" --arg clone "$T/clone" --arg lb "$T/bin/lung-agent" \
  '{id:"t1", model:"base/m", lung_bin:$lb, calls_per_hour:60, verify_rounds:6, orchestrate_fuse_usd:"2", route:1, sessions:1, orchestrate:1,
    classes:{everyday:{model:"routed/m", fuse_usd:"1.5"}}, repos:{lung:$tool, proj:$clone}}' > "$T/home/host.json"
claim() { jq -nc --arg id "$1" --arg p "$2" --arg rc "${3:-}" --arg rr "${4:-}" '{claimed:$id, msg:1, gen:1, body:({id:$id, project:$p, intent:"make the change", done_when:"it is made"} + (if $rc == "" then {} else {route_class:$rc, route_reasoning:$rr} end))}' > "$T/claim.$1.json"; }
work() { local id=$1; shift; mkdir -p "$T/home/runs/$id"; rm -f "$T/report.$id.json"
  env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_CLAIM_FROM="$T/claim.$id.json" LUNG_REPORT_FILE="$T/report.$id.json" LUNG_KEEP_RUN="$T/kept" "$@" "$W" run > "$T/out.$id" 2>&1; }
leftovers() { git -C "$T/clone" worktree list | wc -l; }

# a landed item: the report is the orchestrator's, the worktree and the scratch are gone, the evidence is kept
claim item1 proj everyday high; work item1 && ran_case || fail "a landed item: lung-work failed: $(cat "$T/out.item1")"
[ "$(jq -c '.outcome.outcome' "$T/report.item1.json")" = '"done"' ] && [ "$(jq -r .landed "$T/report.item1.json")" = 0123456789abcdef ] && ran_case || fail "the report is not the orchestrator's last line"
[ ! -e "$T/report.item1.json.tmp" ] && ran_case || fail "the report's temporary file was left"
[ "$(leftovers)" = 1 ] && ran_case || fail "the worktree was not destroyed"
[ ! -e "$T/home/runs/item1" ] && ran_case || fail "the run record was not destroyed"
[ -z "$(ls -d "$T"/tmp/lung-run.* 2>/dev/null)" ] && ran_case || fail "the scratch directory was not destroyed"
! git -C "$T/clone" rev-parse --verify -q refs/heads/agent/item1 >/dev/null && ran_case || fail "a landed foreign item keeps its branch"
for f in orch-spec.json orch-report.json change.patch; do [ -e "$T/kept/item1/$f" ] && ran_case || fail "evidence $f was not kept"; done
S="$T/kept/item1/orch-spec.json"
# B4: the orchestrator's journals directory is kept as evidence, after a run and after reap
[ "$(cat "$T/kept/item1/journals/orch.journal" 2>/dev/null)" = journal ] && ran_case || fail "the run's journals were not kept as evidence"
# B5: the router is handed the item's own body, once per run (the stub orchestrator runs one round; the router is asked before it)
[ "$(wc -l < "$T/route.log")" = 1 ] && ran_case || fail "the router ran $(wc -l < "$T/route.log") times in one run, not once"
[ "$(jq -c '[.intent, .route_class, .route_reasoning]' "$T/route.log")" = '["make the change","everyday","high"]' ] && ran_case || fail "the router was not handed the item's intent, route_class and route_reasoning"
[ "$(jq -r .taskId "$S")" = item1 ] && ran_case || fail "the spec's task id is not the item's"
[ "$(jq -r .fuse "$S")" = 1500000000000 ] && ran_case || fail "the fuse is not the routed class's own (1.5 USD in picodollars)"
[ "$(jq -r '.prompt | startswith("make the change")' "$S")" = true ] && ran_case || fail "the prompt does not start with the intent"
[ "$(jq -c .lander "$S")" = '["mise","exec","--","scripts/land-direct"]' ] && ran_case || fail "the lander argv is wrong"
[ "$(jq -c '.agent.command[0:2]' "$S")" = '["bash","-c"]' ] && ran_case || fail "the agent's command is not the wrapper"
[ "$(jq -r '.agent.env | [.LUNG_TASK_OUTCOME, .LUNG_TASK_SESSION, .LUNG_PROVIDER] | join(",")' "$S")" = 1,1,openrouter ] && ran_case || fail "the harness seams are not set"
[ "$(jq -r '.agent.env.LUNG_TASK_LAUNCH | startswith("env ") and endswith(" doppler run -p fleet -c dev_work --")' "$S")" = true ] && ran_case || fail "the launch string is not env members then the doppler seam"
[ "$(jq -r '.agent.env.LUNG_TASK_LAUNCH | contains("LUNG_MODEL=routed/m") and contains("LUNG_INSTANCE=item1 ") and contains("LUNG_SESSION=1") and contains("LUNG_SPEND=1")' "$S")" = true ] && ran_case || fail "the launch lacks the routed model, the instance, the session or the spend switch"
[ "$(jq -c '.agent.env.LUNG_CLAIM_FROM' "$S")" = null ] && ran_case || fail "an ambient LUNG_ variable of the worker reaches the agent"
[ "$(jq -r '.agent.env.TMPDIR | endswith("/tmp")' "$S")" = true ] && ran_case || fail "the agent's TMPDIR is not the scratch's"
[ "$(cat "$T/orch.env")" = "30 3600" ] && ran_case || fail "the orchestrator did not get LAND_ATTEMPTS and LAND_DEADLINE"
# the branch is the first free name
( cd "$T/clone" && git branch agent/item2 origin/main )
claim item2 proj; work item2 && ran_case || fail "a taken branch: lung-work failed"
[ "$(jq -r .taskId "$T/kept/item2/orch-spec.json")" = item2-2 ] && ran_case || fail "a taken branch name is not made unique"
# the router refusing is the host's configured route, not an error
claim item3 proj; work item3 ROUTE=refuse && ran_case || fail "a refusing router failed the run"
grep -q "the router refused" "$T/out.item3" && ran_case || fail "a refused route is not said"
[ "$(jq -r .fuse "$T/kept/item3/orch-spec.json")" = 2000000000000 ] && ran_case || fail "with no class the host's own fuse (2 USD) is not used"
# an orchestrator that reports nothing: no report file (the supervisor sees the worker gone), and still cleaned up
claim item4 proj; work item4 ORCH=silent && ran_case || fail "a silent orchestrator failed the worker"
[ ! -e "$T/report.item4.json" ] && ran_case || fail "a report was written when the orchestrator reported nothing"
[ "$(leftovers)" = 1 ] && ran_case || fail "the worktree of a silent run was not destroyed"
# a word of the pool's own: a typed runFailed carrying it
claim item5 'bad/name'; work item5 && ran_case || fail "a bad project failed the worker"
[ "$(jq -r '.outcome.kind' "$T/report.item5.json")" = runFailed ] && jq -e '.outcome.reason | contains("badProject")' "$T/report.item5.json" >/dev/null && ran_case || fail "a bad project is not a runFailed carrying badProject"
claim item6 unmapped; work item6 && ran_case || fail "a project with no clone failed the worker"
jq -e '.outcome.reason | contains("noRepoForProject") or contains("repoUnreadable")' "$T/report.item6.json" >/dev/null && ran_case || fail "an unmapped project is not a typed end"
# the clone URL is the host profile's data: with no repo_url template the project is refused, saying which key to set (worker and script alike)
jq -e '.outcome.reason | contains("repoUnreadable")' "$T/report.item6.json" >/dev/null && grep -q "repo_url" "$T/out.item6" && grep -q "repo_urls" "$T/out.item6" && ran_case || fail "neither repo_urls nor repo_url is not refused naming both keys"
cp "$PWD/pool/repo-cache" "$T/tool/pool/repo-cache"
rc=0; env -u LUNG_REPO_URL LUNG_HOME="$T/home" "$T/tool/pool/repo-cache" unmapped > "$T/rc.out" 2> "$T/rc.err" || rc=$?
[ "$rc" = 2 ] && grep -q "repo_url" "$T/rc.err" && grep -q "repo_urls" "$T/rc.err" && ran_case || fail "repo-cache without LUNG_REPO_URL did not exit 2 naming repo_urls and repo_url"
# the URL from the profile's template: {name} is the project, the clone is made from it, the item runs
mkdir -p "$T/forge" && git clone -q --bare "$T/origin.git" "$T/forge/cached.git"
cp "$T/home/host.json" "$T/home/host.json.orig"; jq --arg t "$T/forge/{name}.git" '. + {repo_url:$t}' "$T/home/host.json.orig" > "$T/home/host.json"
claim item8 cached; work item8 && ran_case || fail "a project cloned from the profile's repo_url failed: $(cat "$T/out.item8")"
[ -d "$T/home/repos/cached/.git" ] && [ "$(jq -r .landed "$T/report.item8.json")" = 0123456789abcdef ] && ran_case || fail "the clone of the profile's repo_url template was not made or the item did not run"
# a template with no {name} is refused, naming the key
jq --arg t "$T/forge/fixed.git" '. + {repo_url:$t}' "$T/home/host.json.orig" > "$T/home/host.json"; rm -rf "$T/home/repos/cached"
claim item9 cached; work item9 && ran_case || fail "a template without {name} failed the worker"
grep -q "repo_url" "$T/out.item9" && jq -e '.outcome.reason | contains("repoUnreadable")' "$T/report.item9.json" >/dev/null && [ ! -e "$T/home/repos/cached" ] && ran_case || fail "a template without {name} was not refused naming repo_url"
# one profile, two owners: an explicit URL for one project (a repository the template cannot name), the template for another
mkdir -p "$T/forge2" && git clone -q --bare "$T/origin.git" "$T/forge2/other.git"
jq --arg t "$T/forge/{name}.git" --arg u "$T/forge2/other.git" '. + {repo_url:$t, repo_urls:{other:$u}}' "$T/home/host.json.orig" > "$T/home/host.json"; rm -rf "$T/home/repos/cached"
claim item10 other; work item10 && ran_case || fail "a project with its own repo_urls entry failed: $(cat "$T/out.item10")"
claim item11 cached; work item11 && ran_case || fail "a project on the template beside an explicit one failed: $(cat "$T/out.item11")"
[ -d "$T/home/repos/other/.git" ] && [ -d "$T/home/repos/cached/.git" ] && [ "$(git -C "$T/home/repos/other" remote get-url origin)" = "$T/forge2/other.git" ] && [ "$(git -C "$T/home/repos/cached" remote get-url origin)" = "$T/forge/cached.git" ] && ran_case || fail "the explicit URL and the template were not each used for their own project"
# an explicit entry with no template at all still serves its project, and another project is refused naming both keys
jq --arg u "$T/forge2/other.git" '. + {repo_urls:{other:$u}}' "$T/home/host.json.orig" > "$T/home/host.json"; rm -rf "$T/home/repos/other" "$T/home/repos/cached"
claim item12 other; work item12 && ran_case || fail "an explicit entry with no template failed: $(cat "$T/out.item12")"
claim item13 cached; work item13 && ran_case || fail "a project with neither key failed the worker"
grep -q "repo_urls" "$T/out.item13" && grep -q "repo_url" "$T/out.item13" && jq -e '.outcome.reason | contains("repoUnreadable")' "$T/report.item13.json" >/dev/null && [ ! -e "$T/home/repos/cached" ] && ran_case || fail "a project with neither key was not refused naming both keys"
cp "$T/home/host.json.orig" "$T/home/host.json"
# reap: what a killed worker left is kept and destroyed by the same code
mkdir -p "$T/home/runs/item7" "$T/tmp/lung-run.dead" "$T/tmp/lung-run.dead/journals"
git -C "$T/clone" worktree add -q "$T/clone.wt/agent-item7" -b agent/item7 origin/main
echo hi > "$T/clone.wt/agent-item7/new.txt"
base=$(git -C "$T/clone" rev-parse origin/main)
echo "$T/clone" > "$T/home/runs/item7/repo"; echo proj > "$T/home/runs/item7/project"; echo "$T/clone.wt/agent-item7" > "$T/home/runs/item7/work"; echo agent/item7 > "$T/home/runs/item7/branch"
echo "$T/tmp/lung-run.dead" > "$T/home/runs/item7/scratch"; echo "$base" > "$T/home/runs/item7/base"; echo journal > "$T/tmp/lung-run.dead/journals/j"
env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_KEEP_RUN="$T/kept" "$W" reap item7 && ran_case || fail "reap failed"
[ "$(cat "$T/kept/item7/journals/j" 2>/dev/null)" = journal ] && ran_case || fail "reap did not keep the killed worker's journals"
grep -q new.txt "$T/kept/item7/change.patch" && ran_case || fail "reap did not keep the unsaved work as change.patch"
[ ! -e "$T/clone.wt/agent-item7" ] && [ ! -e "$T/home/runs/item7" ] && [ ! -e "$T/tmp/lung-run.dead" ] && ran_case || fail "reap left the worktree, the run record or the scratch"
git -C "$T/clone" rev-parse --verify -q refs/heads/agent/item7 >/dev/null && ran_case || fail "reap deleted a branch that never landed (the artifact rule)"
ran_done test_work
echo "lung-work: the worker is a program: a landed item reports the orchestrator's line and leaves nothing; a taken branch is made unique; a refusing router is the host's route; a silent run writes no report; the pool's own words are typed; reap cleans a killed worker's leavings: ok"
