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
cat > "$T/bin/psql" <<'PSQL'
#!/bin/sh
q=$(cat)
case "$q" in
  *grant_event*)
    jq -c '{body:.body,grant_event:"issued"} | if env.CHANGED then .body.intent="other" else . end' "$LUNG_CLAIM_FROM"; exit $? ;;
  *lung.read_patch*)
    [ -n "${PRIOR_PATCH:-}" ] || exit 0
    jq -nc --slurpfile c "$LUNG_CLAIM_FROM" --rawfile patch "$PRIOR_PATCH" '{body:$c[0].body,source:"fuse1",project:"proj",base:"old",choice:"salvage_and_split",spent:15,fuse:15,patch:$patch}';;
  *lung_worker.delivery_policy*)
    jq -c '{delivery:{project:.body.project,task:.claimed,message:.msg,generation:.gen},body:.body,project_requirement:"exempt",task_requirement:"exempt"} | if env.SUBSTITUTE_BODY then .body.intent="substitute" else . end' "$LUNG_CLAIM_FROM"; exit $? ;;
  *review_council*)
    case ${TEST_COUNCIL:-} in
      unavailable) exit 2;;
      missing) exit 0;;
      required) jq -c '{delivery:{project:.body.project,task:.claimed,message:.msg,generation:.gen},body:.body,policy:{revision:"p",roles:["audit"],required:["audit"]},author:"writer"}' "$LUNG_CLAIM_FROM";;
      *) echo unconfigured;;
    esac; exit 0;;
  *lung.acceptance_dispatch*)
    [ -z "${POLICY_DOWN:-}" ] || exit 2
    printf '%s\n' "${POLICY_ROWS-exempt:exempt}"; exit 0 ;;
esac
[ -z "${PG_DOWN:-}" ] || exit 2
case "$q" in
  *lung_worker.start_job*) printf 't\n';;
  *lung_worker.reserve_job_prepare*)
    printf '{"msg":1,"gen":%s,"item":"%s","host":"db-host-01","project":"proj","provider":"or-primary","model":"routed/m","class":"everyday","allowance":"proj-usd","pico":1500000000000}\n' "${RECEIPT_GEN:-1}" "${RECEIPT_ID:-dbhost1}"
    ;;
  *lung_worker.routing*)
    printf '{"host_id":"db-host-01","project":"proj","project_id":"p1","balances":[{"provider_ref":"or-primary","allowance_id":"proj-usd","remaining_pico":%s,"held_pico":1,"floor_pico":1}],"providers":[{"project_id":"p1","project":"proj","provider_ref":"or-primary","provider_kind":"openrouter","priority":0,"credential_source":"login","credential_ref":"proj-login","allowance_id":"proj-usd","adapter":{},"version":1}],"routes":[{"project_id":"%s","model_class":"everyday","hop_order":0,"provider_ref":"or-primary","model_id":"routed/m","is_default":true,"version":1}]}\n' "${REMAINING:-1500000000002}" "${ROUTE_PID:-p1}"
    ;;
  *lung.project_providers*)
    [ -z "${PG_EMPTY:-}" ] || exit 0
    case "$q" in
      *3d8fe19f-7d72-4b37-8acb-86434a10acf9*) p=cached ;;
      *7050fb6f-cd3e-4b14-85e2-3616b29bf13e*) p=other ;;
      *) p=proj ;;
    esac
    src=${PG_CRED_SRC:-login}
    cref=${PG_CRED_REF:-${p}-login}
    printf '{"project_id":"00000000-0000-0000-0000-000000000001","project":"%s","provider_ref":"or-primary","provider_kind":"openrouter","priority":0,"credential_source":"%s","credential_ref":"%s","allowance_id":"%s-usd","adapter":{},"version":1}\n' "$p" "$src" "$cref" "$p"
    ;;
  *lung.project_model_routes*)
    [ -z "${PG_EMPTY:-}" ] || exit 0
    printf '{"project_id":"00000000-0000-0000-0000-000000000001","model_class":"everyday","hop_order":0,"provider_ref":"or-primary","model_id":"routed/m","reasoning":{"low":"low","normal":"normal","high":"high"},"cache_word":null,"is_default":true,"version":1}\n'
    ;;
  *"insert into lung.asks"*)
    printf '%s\n' "$*" >> "${ASK_LOG:-/dev/null}"
    printf '%s\n' "$q" >> "${ASK_SQL:-/dev/null}"
    ;;
  *"from lung_worker.profile"*)
    [ -z "${HP_EMPTY:-}" ] || exit 0
    printf '{"host_id":"db-host-01","labels":["linux"],"repos":["proj"],"repo_urls":{"proj":"%s"},"repo_url_template":null,"credentials":{"proj-login":{"project":"proj","login":{"store":"%s"}}},"limits":{"calls_per_hour":60,"http_ms":90000,"py_ms":600000,"fuse_pico":1500000000000,"claim_reserve_gb":0},"telemetry_sink":null,"judge":null,"updated_at":"2026-11-26T00:00:00Z"}\n' "$HP_REPO" "$HP_OAUTH"
    ;;
esac
PSQL
printf '#!/bin/sh\n[ "$1" = route ] || exit 3\njq -c . "$2" >> "%s/route.log"\ncase "$ROUTE" in refuse) echo nope >&2; exit 1;; *) echo "{\\"class\\":\\"everyday\\",\\"level\\":\\"normal\\",\\"model\\":\\"routed/m\\",\\"reasoning\\":\\"low\\",\\"classSource\\":\\"router\\",\\"levelSource\\":\\"router\\"}";; esac\n' "$T" > "$T/bin/lung-agent"
printf '#!/bin/sh\nif [ -n "$RECORD_GATE" ]; then echo "$LUNG_ACCEPTANCE_REQUEST" > "$RECORD_GATE"; fi\nif [ -n "$RECORD_COUNCIL" ]; then printf "%%s\\n" "$LUNG_REVIEW_COUNCIL" "$LUNG_COUNCIL_DELIVERY" > "$RECORD_COUNCIL"; fi\necho "$*" > "%s/orch.argv"; cp "$1" "%s/spec.copy"; jq -r .agent.env.LUNG_TASK_JOURNALS "$1" | { read -r j; echo journal > "$j/orch.journal"; }; echo "$LAND_ATTEMPTS $LAND_DEADLINE" > "%s/orch.env"; [ "$ORCH" = silent ] && exit 0\nif [ -n "$ORCH_FUSE" ]; then wd=$(jq -r .workdir "$1"); echo "partial salvage work" > "$wd/salvage.txt"; fuse=$(jq -r .fuse "$1"); echo "{\\"outcome\\":{\\"outcome\\":\\"blocked\\",\\"kind\\":\\"fuse\\",\\"reason\\":\\"the task reached its money ceiling\\",\\"citations\\":[]},\\"landed\\":null,\\"calls\\":2,\\"promptTokens\\":100,\\"cachedTokens\\":0,\\"spent\\":$fuse,\\"rounds\\":1}"; exit 0; fi\nif [ -n "$STAGE_SLEEP" ]; then sc=$(jq -r .scratch "$1"); echo "{\\"action\\":{\\"action\\":\\"runAgent\\"},\\"ms\\":1500}" >> "$sc/trace.jsonl"; echo "{\\"action\\":{\\"action\\":\\"validate\\"},\\"ms\\":300}" >> "$sc/trace.jsonl"; sleep 2; fi\necho "progress"; echo "{\\"outcome\\":{\\"outcome\\":\\"done\\"},\\"landed\\":\\"0123456789abcdef\\",\\"calls\\":3,\\"promptTokens\\":10,\\"cachedTokens\\":5,\\"spent\\":42,\\"rounds\\":1}"\n' "$T" "$T" "$T" > "$T/bin/lung-orchestrate"
chmod +x "$T/bin/doppler" "$T/bin/psql" "$T/bin/lung-agent" "$T/bin/lung-orchestrate"
jq -n --arg tool "$T/tool" --arg clone "$T/clone" --arg lb "$T/bin/lung-agent" --arg oauth "$T/oauth" \
  '{id:"t1", model:"base/m", lung_bin:$lb, calls_per_hour:60, verify_rounds:6, orchestrate_fuse_usd:"2", route:1, sessions:1, orchestrate:1,
    queue:{host:"localhost", port:5432, db:"lung"},
    credentials:{"proj-login":{project:"proj", login:{store:$oauth}}},
    classes:{everyday:{fuse_usd:"1.5"}}, repos:{lung:$tool, proj:$clone}}' > "$T/home/host.json"
claim() { jq -nc --arg id "$1" --arg p "$2" --arg rc "${3:-}" --arg rr "${4:-}" '{claimed:$id, msg:1, gen:1, body:({id:$id, project:$p, intent:"make the change", done_when:"it is made"} + (if $rc == "" then {} else {route_class:$rc, route_reasoning:$rr} end))}' > "$T/claim.$1.json"; }
work() { local id=$1; shift; mkdir -p "$T/home/runs/$id"; rm -f "$T/report.$id.json"
  env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_CLAIM_FROM="$T/claim.$id.json" LUNG_REPORT_FILE="$T/report.$id.json" LUNG_KEEP_RUN="$T/kept" "$@" "$W" run > "$T/out.$id" 2>&1; }
leftovers() { git -C "$T/clone" worktree list | wc -l; }

# No independent executor on this worker: required, absent, ambiguous and
# unreachable policies must not reach even the configured ordinary lander.
for rows in 'required:required' 'required:exempt' 'exempt:required' '' $'exempt:exempt\nrequired:required'; do
  claim policyhold proj
  work policyhold POLICY_ROWS="$rows" && [ "$(jq -r .outcome.kind "$T/report.policyhold.json")" = runFailed ] && ran_case || fail 'ordinary dispatch accepted invalid authority'
done
claim policylost proj
work policylost POLICY_DOWN=1 && [ "$(jq -r .outcome.kind "$T/report.policylost.json")" = runFailed ] && ran_case || fail 'ordinary dispatch accepted unavailable policy'
printf '#!/bin/sh\nexit 1\n' > "$T/assessor"
chmod +x "$T/assessor"
claim norunner proj
work norunner POLICY_ROWS=required:required LUNG_ACCEPTANCE_ASSESSOR="$T/missing" LUNG_ACCEPTANCE_LANDER="$T/assessor" &&
  jq -e '.outcome.outcome=="blocked" and .landed==null' "$T/report.norunner.json" >/dev/null && ran_case || fail 'missing evaluator allowed ordinary execution'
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
[ "$(jq -r '.agent.env | [.LUNG_TASK_SESSION == null, .LUNG_PROVIDER] | join(",")' "$S")" = true,openrouter ] && ran_case || fail "the harness seams are not set"
[ "$(jq -r --arg o "$T/oauth" '.agent.env.LUNG_TASK_LAUNCH | startswith("env ") and contains("LUNG_OAUTH_DIR=" + $o) and (endswith(" doppler run -p fleet -c dev_work --") | not)' "$S")" = true ] && ran_case || fail "the launch string for a login binding is not env members with LUNG_OAUTH_DIR and empty tail"
[ "$(jq -r '.agent.env.LUNG_TASK_LAUNCH | contains("LUNG_MODEL=routed/m") and contains("LUNG_INSTANCE=item1 ") and contains("LUNG_FUSE_USD=") and (contains("LUNG_SESSION=") | not)' "$S")" = true ] && ran_case || fail "the launch lacks the routed model, the instance or the fuse, or still emits LUNG_SESSION"
[ "$(jq -c '.agent.env.LUNG_CLAIM_FROM' "$S")" = null ] && ran_case || fail "an ambient LUNG_ variable of the worker reaches the agent"
[ "$(jq -r '.agent.env.TMPDIR | endswith("/tmp")' "$S")" = true ] && ran_case || fail "the agent's TMPDIR is not the scratch's"
[ "$(cat "$T/orch.env")" = "30 3600" ] && ran_case || fail "the orchestrator did not get LAND_ATTEMPTS and LAND_DEADLINE"
# Required work goes to the same orchestrator with only delivery coordinates.
claim gated proj everyday high
work gated POLICY_ROWS=exempt:required RECORD_GATE="$T/gate.json" LUNG_ACCEPTANCE_ASSESSOR="$T/assessor" LUNG_ACCEPTANCE_LANDER="$T/assessor" &&
  jq -e '. == {project:"proj",task:"gated",message:1,generation:1}' "$T/gate.json" >/dev/null && ran_case || fail 'required gate lost at worker boundary'
# An exemption from beneficiary assessment is not an exemption from specialist review.
for mode in missing unavailable required; do
  claim "refuse-$mode" proj
  work "refuse-$mode" TEST_COUNCIL="$mode" && [ ! -e "$T/kept/refuse-$mode/orch-spec.json" ] &&
    jq -e '.outcome.kind=="runFailed"' "$T/report.refuse-$mode.json" >/dev/null && ran_case || fail 'incomplete council reached author'
done
for kind in required exempt; do
  id="bound-$kind";claim "$id" proj everyday high
  work "$id" TEST_COUNCIL=required POLICY_ROWS="exempt:$kind" RECORD_GATE="$T/check-$kind" RECORD_COUNCIL="$T/review-$kind" \
    LUNG_COUNCIL_SELECTOR=/select LUNG_COUNCIL_REVIEWER=/review LUNG_ACCEPTANCE_ASSESSOR="$T/assessor" LUNG_ACCEPTANCE_LANDER="$T/assessor" &&
    jq -se --arg id "$id" '.[0]=={author:"writer",command:"/review",selector:"/select",required:["audit"],roles:["audit"],revision:"p"} and .[1]=={project:"proj",task:$id,message:1,generation:1}' "$T/review-$kind" >/dev/null && ran_case || fail 'project council lost'
done
[ -z "$(<"$T/check-exempt")" ] && jq -e '.task=="bound-required"' "$T/check-required" >/dev/null && ran_case || fail 'council changed acceptance requirement'
# the branch is the first free name
( cd "$T/clone" && git branch agent/item2 origin/main )
claim item2 proj; work item2 && ran_case || fail "a taken branch: lung-work failed"
[ "$(jq -r .taskId "$T/kept/item2/orch-spec.json")" = item2-2 ] && ran_case || fail "a taken branch name is not made unique"
# the router refusing uses the DB profile's routeDefault ("everyday"), failing closed if DB is unreachable or missing
claim item3 proj; work item3 ROUTE=refuse && ran_case || fail "a refusing router failed the run"
grep -q "the router refused" "$T/out.item3" && ran_case || fail "a refused route is not said"
[ "$(jq -r .fuse "$T/kept/item3/orch-spec.json")" = 1500000000000 ] && ran_case || fail "with routeDefault=everyday, its class fuse (1.5 USD) was not used"
# fail closed when Postgres is unreachable or project has no provider profile
claim item3db proj; work item3db PG_DOWN=1 && [ "$(jq -r '.outcome.kind' "$T/report.item3db.json")" = runFailed ] && grep -q "provider DB unreachable" "$T/out.item3db" && ran_case || fail "unreachable Postgres did not fail closed"
claim item3empty proj; work item3empty PG_EMPTY=1 && [ "$(jq -r '.outcome.kind' "$T/report.item3empty.json")" = runFailed ] && grep -q "no provider profile in database" "$T/out.item3empty" && ran_case || fail "missing DB provider profile did not fail closed"
# an orchestrator that reports nothing: no report file (the supervisor sees the worker gone), and still cleaned up
claim item4 proj; work item4 ORCH=silent && ran_case || fail "a silent orchestrator failed the worker"
[ ! -e "$T/report.item4.json" ] && ran_case || fail "a report was written when the orchestrator reported nothing"
[ "$(leftovers)" = 1 ] && ran_case || fail "the worktree of a silent run was not destroyed"
# a word of the pool's own: a typed runFailed carrying it
claim item5 'bad/name'; work item5 && ran_case || fail "a bad project failed the worker"
[ "$(jq -r '.outcome.kind' "$T/report.item5.json")" = runFailed ] && jq -e '.outcome.reason | contains("badProject")' "$T/report.item5.json" >/dev/null && ran_case || fail "a bad project is not a runFailed carrying badProject"
# the typed cause (RunFailedCause, producer P1): the step and its exit code ride beside the kind, and the item's own retryOf; the kind and reason are unchanged
[ "$(jq -c '.outcome.cause | [.cause, .step, .exit, .retryOf]' "$T/report.item5.json")" = '["setupStep","project",1,null]' ] && ran_case || fail "a bad project's report does not record its typed cause (setupStep project 1): $(cat "$T/report.item5.json")"
claim item6 unmapped; work item6 && ran_case || fail "a project with no clone failed the worker"
jq -e '.outcome.reason | contains("noRepoForProject") or contains("repoUnreadable")' "$T/report.item6.json" >/dev/null && ran_case || fail "an unmapped project is not a typed end"
# the clone URL is the host profile's data: with no repo_url template the project is refused, saying which key to set (worker and script alike)
jq -e '.outcome.reason | contains("repoUnreadable")' "$T/report.item6.json" >/dev/null && grep -q "repo_url" "$T/out.item6" && grep -q "repo_urls" "$T/out.item6" && ran_case || fail "neither repo_urls nor repo_url is not refused naming both keys"
cp "$PWD/pool/repo-cache" "$T/tool/pool/repo-cache"
rc=0; env -u LUNG_REPO_URL LUNG_HOME="$T/home" "$T/tool/pool/repo-cache" unmapped > "$T/rc.out" 2> "$T/rc.err" || rc=$?
[ "$rc" = 2 ] && grep -q "repo_url" "$T/rc.err" && grep -q "repo_urls" "$T/rc.err" && ran_case || fail "repo-cache without LUNG_REPO_URL did not exit 2 naming repo_urls and repo_url"
# the URL from the profile's template: {name} is the project, the clone is made from it, the item runs
mkdir -p "$T/forge" && git clone -q --bare "$T/origin.git" "$T/forge/cached.git"
cp "$T/home/host.json" "$T/home/host.json.orig"; jq --arg t "$T/forge/{name}.git" --arg oauth "$T/oauth" '. + {repo_url:$t} | .credentials["cached-login"] = {project:"cached", login:{store:$oauth}}' "$T/home/host.json.orig" > "$T/home/host.json"
claim item8 cached; work item8 && ran_case || fail "a project cloned from the profile's repo_url failed: $(cat "$T/out.item8")"
[ -d "$T/home/repos/cached/.git" ] && [ "$(jq -r .landed "$T/report.item8.json")" = 0123456789abcdef ] && ran_case || fail "the clone of the profile's repo_url template was not made or the item did not run"
# a template with no {name} is refused, naming the key
jq --arg t "$T/forge/fixed.git" '. + {repo_url:$t}' "$T/home/host.json.orig" > "$T/home/host.json"; rm -rf "$T/home/repos/cached"
claim item9 cached; work item9 && ran_case || fail "a template without {name} failed the worker"
grep -q "repo_url" "$T/out.item9" && jq -e '.outcome.reason | contains("repoUnreadable")' "$T/report.item9.json" >/dev/null && [ ! -e "$T/home/repos/cached" ] && ran_case || fail "a template without {name} was not refused naming repo_url"
# one profile, two owners: an explicit URL for one project (a repository the template cannot name), the template for another
mkdir -p "$T/forge2" && git clone -q --bare "$T/origin.git" "$T/forge2/other.git"
jq --arg t "$T/forge/{name}.git" --arg u "$T/forge2/other.git" --arg oauth "$T/oauth" '. + {repo_url:$t, repo_urls:{other:$u}} | .credentials["cached-login"] = {project:"cached", login:{store:$oauth}} | .credentials["other-login"] = {project:"other", login:{store:$oauth}}' "$T/home/host.json.orig" > "$T/home/host.json"; rm -rf "$T/home/repos/cached"
claim item10 other; work item10 && ran_case || fail "a project with its own repo_urls entry failed: $(cat "$T/out.item10")"
claim item11 cached; work item11 && ran_case || fail "a project on the template beside an explicit one failed: $(cat "$T/out.item11")"
[ -d "$T/home/repos/other/.git" ] && [ -d "$T/home/repos/cached/.git" ] && [ "$(git -C "$T/home/repos/other" remote get-url origin)" = "$T/forge2/other.git" ] && [ "$(git -C "$T/home/repos/cached" remote get-url origin)" = "$T/forge/cached.git" ] && ran_case || fail "the explicit URL and the template were not each used for their own project"
# an explicit entry with no template at all still serves its project, and another project is refused naming both keys
jq --arg u "$T/forge2/other.git" --arg oauth "$T/oauth" '. + {repo_urls:{other:$u}} | .credentials["other-login"] = {project:"other", login:{store:$oauth}}' "$T/home/host.json.orig" > "$T/home/host.json"; rm -rf "$T/home/repos/other" "$T/home/repos/cached"
claim item12 other; work item12 && ran_case || fail "an explicit entry with no template failed: $(cat "$T/out.item12")"
claim item13 cached; work item13 && ran_case || fail "a project with neither key failed the worker"
grep -q "repo_urls" "$T/out.item13" && grep -q "repo_url" "$T/out.item13" && jq -e '.outcome.reason | contains("repoUnreadable")' "$T/report.item13.json" >/dev/null && [ ! -e "$T/home/repos/cached" ] && ran_case || fail "a project with neither key was not refused naming both keys"
cp "$T/home/host.json.orig" "$T/home/host.json"
# the route at launch (mesh wiring step 2, host profile key `identities`, absent = off): an item addressed `to` an identity of the mesh file's registry is launched with its profile and `LUNG_IDENTITY`; an unknown one starts nothing
mesh="$T/mesh.json"; jq -n '{identities:[{id:"forge",profile:"coder"},{id:"augur",profile:"being"}]}' > "$mesh"
cp "$T/home/host.json" "$T/home/host.json.noid"; jq '. + {identities:1}' "$T/home/host.json.noid" > "$T/home/host.id.json"
claimto() { jq -nc --arg id "$1" --argjson extra "$2" '{claimed:$id, msg:1, gen:1, body:({id:$id, project:"proj", intent:"make the change", done_when:"it is made"} + $extra)}' > "$T/claim.$1.json"; }
launch_of() { jq -r '.agent.env.LUNG_TASK_LAUNCH' "$T/kept/$1/orch-spec.json"; }
# The task can lower the operator's fuse, not raise it. Exercise both the
# orchestrator input and the direct report launch (pool messages 7836/7837).
jq '.orchestrate_fuse_usd=25 | del(.classes.everyday.fuse_usd)' "$T/home/host.json.noid" > "$T/home/host.json"
route_before=$(wc -l < "$T/route.log")
budget='{"allowance_usd":"0.40","fuse_usd":"0.75"}'
claimto bounded "$budget"; work bounded
jq -e '.fuse == 750000000000 and (.agent.env.LUNG_TASK_LAUNCH | split(" ") |
  index("LUNG_ALLOWANCE_USD=0.40") != null and index("LUNG_FUSE_USD=0.75") != null)' "$T/spec.copy" >/dev/null && ran_case || fail 'orchestrated task lost its money settings'
cp "$T/tool/scripts/task" "$T/task.orig"
cat > "$T/tool/scripts/task" <<'REPORT'
#!/bin/bash
set -eu
[ "$1" = --report ]
# Cross the whole-second reporting boundary without an orchestrator trace.
sleep 1
read -ra launch <<< "$LUNG_TASK_LAUNCH"
"${launch[@]}" sh -c 'printf "%s|%s" "$LUNG_ALLOWANCE_USD" "$LUNG_FUSE_USD"' > "$HOME/report-budget"
REPORT
claimto smallreport "$(jq -c '. + {task_kind:"report",deliverable:"finding"}' <<<"$budget")"; work smallreport
[ "$(cat "$T/report-budget")" = '0.40|0.75' ] && ran_case || fail 'report process inherited the operator fuse'
jq -e '.stagesS.agent >= 1 and .stagesS.prebuild == 0 and .stagesS.validate == 0 and .stagesS.push == 0' "$T/report.smallreport.json" >/dev/null && ran_case || fail 'untraced report lost its agent duration'
for mode in live moved withdrawn substituted; do
  rm -f "$T/report-budget"
  checkout=$(git -C "$T/clone" rev-parse origin/main); event=issued; extra=()
  case $mode in moved) checkout=old;; withdrawn) event=expired;; substituted) extra=(CHANGED=1);; esac
  claimto "observe-$mode" "$(jq -c --arg checkout "$checkout" --arg event "$event" '. + {task_kind:"report",deliverable:"finding",verification_checkout:$checkout,verification_terms:$event}' <<<"$budget")"
  work "observe-$mode" "${extra[@]}"
  if [[ $mode == live ]];then
    [ -s "$T/report-budget" ] && ran_case || fail 'authorized report not launched'
  else
    [ ! -e "$T/report-budget" ] && jq -e '.outcome.outcome=="blocked"' "$T/report.observe-$mode.json" >/dev/null && ran_case || fail "unauthorized report: $mode"
  fi
done
cp "$T/task.orig" "$T/tool/scripts/task"
cp "$T/home/host.json.noid" "$T/home/host.json"
for invalid in '{"fuse_usd":"1.51"}' '{"fuse_usd":"0"}' '{"fuse_usd":null}' '{"fuse_usd":"invalid"}' '{"allowance_usd":"1","fuse_usd":"0.75"}'; do
  claimto badmoney "$invalid"; rm -f "$T/orch.argv"; work badmoney
  [ ! -e "$T/orch.argv" ] && jq -e '.outcome.outcome=="blocked"' "$T/report.badmoney.json" >/dev/null && ran_case || fail "launched invalid budget: $invalid"
done
[ "$(wc -l < "$T/route.log")" = "$route_before" ] && ran_case || fail 'budgeted task used separate classifier'
# flag on, a nameless item: the launch is byte for byte the launch with the flag off (the ids and scratch names aside), and carries neither member
claim idnta proj; work idnta LUNG_MESH="$mesh" && claim idntb proj && cp "$T/home/host.id.json" "$T/home/host.json" && work idntb LUNG_MESH="$mesh" && ran_case || fail "a nameless item with identities on failed the worker: $(cat "$T/out.idntb")"
normspec() { jq -S 'del(.deadlineMs)' "$1" | sed -E "s#lung-run\\.[A-Za-z0-9]+#S#g; s#idnt[ab]#ID#g"; }
[ "$(normspec "$T/kept/idnta/orch-spec.json")" = "$(normspec "$T/kept/idntb/orch-spec.json")" ] && ! launch_of idntb | grep -q 'LUNG_IDENTITY\|LUNG_AGENT_PROFILE' && ran_case || fail "with identities on, a nameless item's spec is not today's: $(diff <(normspec "$T/kept/idnta/orch-spec.json") <(normspec "$T/kept/idntb/orch-spec.json"))"
# flag on, a `to` the registry holds: the identity and the registry's profile reach the agent's launch
claimto idntc '{"to":"forge"}'; work idntc LUNG_MESH="$mesh" && ran_case || fail "an item to a registered identity failed the worker: $(cat "$T/out.idntc")"
launch_of idntc | grep -q ' LUNG_IDENTITY=forge ' && launch_of idntc | grep -q ' LUNG_AGENT_PROFILE=coder ' && [ "$(jq -r .landed "$T/report.idntc.json")" = 0123456789abcdef ] && ran_case || fail "the launch of an item to forge lacks LUNG_IDENTITY=forge and the registry's profile: $(launch_of idntc)"
claimto idntd '{"to":"augur"}'; work idntd LUNG_MESH="$mesh" && launch_of idntd | grep -q ' LUNG_IDENTITY=augur ' && launch_of idntd | grep -q ' LUNG_AGENT_PROFILE=being ' && ran_case || fail "the launch of an item to augur is not its own identity and profile"
# flag on, an item's own profile and a `to` together: refused, nothing started
claimto idnte '{"to":"forge","profile":"judge"}'; rc=0; work idnte LUNG_MESH="$mesh" || rc=$?
[ "$rc" = 4 ] && [ ! -e "$T/report.idnte.json" ] && grep -q 'profile. together with a .to.' "$T/out.idnte" && [ ! -e "$T/kept/idnte/orch-spec.json" ] && ran_case || fail "a profile with a to was not refused (exit $rc)"
# flag on, an unknown identity: no worker, no report (the lease lapses), nothing left, the typed reason told
claimto idntf '{"to":"ghost"}'; rc=0; work idntf LUNG_MESH="$mesh" || rc=$?
[ "$rc" = 4 ] && [ ! -e "$T/report.idntf.json" ] && grep -q 'unknown identity ghost' "$T/out.idntf" && [ ! -e "$T/kept/idntf/orch-spec.json" ] && [ ! -e "$T/home/runs/idntf" ] && [ "$(leftovers)" = 1 ] && ran_case || fail "an unknown identity was started, or left something (exit $rc): $(cat "$T/out.idntf")"
# a stale registry (no mesh file at all) refuses an item with a to and starts nothing; a nameless item does not need the mesh
claimto idntg '{"to":"forge"}'; rc=0; work idntg LUNG_MESH="$T/no-such-mesh.json" || rc=$?
[ "$rc" = 4 ] && [ ! -e "$T/report.idntg.json" ] && ran_case || fail "an item to an identity was started with no registry (exit $rc)"
claim idnth proj; work idnth LUNG_MESH="$T/no-such-mesh.json" && ran_case || fail "a nameless item needed the mesh file"
# flag OFF (the key absent): an item with a to is today's launch, carrying neither member, whatever the mesh file holds
cp "$T/home/host.json.noid" "$T/home/host.json"
claimto idnti '{"to":"ghost"}'; work idnti LUNG_MESH="$mesh" && ran_case || fail "with identities off, an item with a to failed the worker: $(cat "$T/out.idnti")"
! launch_of idnti | grep -q 'LUNG_IDENTITY\|LUNG_AGENT_PROFILE' && ran_case || fail "with identities off, the launch carries an identity member"
# MEMORY (decision 0073, slice 10): the host profile's optional `memory` object reaches the agent as `LUNG_MEMORY=1` and `LUNG_MEMORY_PROFILE=<json>` (the banks are derived from the profile word and the item's project,
# `LungSpec.MemoryBanks`); absent is today's launch; the token's VALUE is in no argument vector and no file, only the NAME of its variable travels. Offline: the stub orchestrator, no provider.
secret=s3cr3t-bearer-VALUE-0123
memprof() { launch_of "$1" | tr ' ' '\n' | sed -n 's/^LUNG_MEMORY_PROFILE=//p'; }
normmem() { jq -S 'del(.deadlineMs)' "$1" | sed -E "s#lung-run\\.[A-Za-z0-9]+#S#g; s#mem(on|off)#ID#g; s# LUNG_MEMORY=1##; s# LUNG_MEMORY_PROFILE=[^ ]*##"; }
cp "$T/home/host.json.noid" "$T/home/host.json"
claim memoff proj; work memoff MEMORY_TOKEN=$secret && ran_case || fail "no memory key: the worker failed: $(cat "$T/out.memoff")"
! launch_of memoff | grep -q 'LUNG_MEMORY' && ran_case || fail "a profile with no memory key gives the agent a memory member"
jq '. + {memory:{url:"http://memory.example:8080/memory", token_env:"MEMORY_TOKEN", timeout_ms:5000, zdr:true, profile:"coder", class_prefix:"lung-class-", domain_prefix:"lung-domain-", identity_bank:"cookie"}}' "$T/home/host.json.noid" > "$T/home/host.json"
claim memon proj; work memon MEMORY_TOKEN=$secret && ran_case || fail "a profile with memory: the worker failed: $(cat "$T/out.memon")"
[ "$(launch_of memon | tr ' ' '\n' | grep -c '^LUNG_MEMORY=1$')" = 1 ] && [ "$(memprof memon | wc -l)" = 1 ] && ran_case || fail "the launch lacks LUNG_MEMORY=1 or the profile is not one word: $(launch_of memon)"
[ "$(memprof memon | jq -S -c .)" = '{"memory_banks":["lung-class-coder","lung-domain-proj","cookie"],"memory_timeout_ms":5000,"memory_token_env":"MEMORY_TOKEN","memory_url":"http://memory.example:8080/memory","memory_write_bank":"lung-domain-proj","memory_zdr":true}' ] && ran_case || fail "the memory profile is not the rule's: $(memprof memon)"
launch_of memon | grep -q ' LUNG_MEMORY=1 LUNG_MEMORY_PROFILE={' && ran_case || fail "the two memory members are not adjacent and in order: $(launch_of memon)"
[ "$(normmem "$T/kept/memoff/orch-spec.json")" = "$(normmem "$T/kept/memon/orch-spec.json")" ] && ran_case || fail "with memory on, the rest of the spec is not today's: $(diff <(normmem "$T/kept/memoff/orch-spec.json") <(normmem "$T/kept/memon/orch-spec.json"))"
# the secret: its value is in no file the run wrote and no argument vector; the profile held only the variable's NAME
! grep -rqF --exclude="host.json*" "$secret" "$T" 2>/dev/null && ! grep -qF "$secret" "$T/orch.argv" && ran_case || fail "the token's value reached a file or an argument vector"
# a token that is a value (not a variable name) is refused, nothing started, and the value is not echoed
jq --arg v "$secret" '. + {memory:{url:"http://m/memory", token_env:$v, zdr:false, profile:"coder", class_prefix:"lung-class-", domain_prefix:"lung-domain-"}}' "$T/home/host.json.noid" > "$T/home/host.json"
claim membad proj; work membad MEMORY_TOKEN=$secret && ran_case || fail "a bad memory object failed the worker"
grep -q 'memory.token_env' "$T/out.membad" && [ ! -e "$T/kept/membad/orch-spec.json" ] && ! grep -rqF --exclude="host.json*" "$secret" "$T" 2>/dev/null && ran_case || fail "a token that is a value was not refused by name, or its value was echoed: $(cat "$T/out.membad")"
# the domain bank is the item's project: another project, the same rule, the other domain bank (the class bank unchanged)
jq '. + {memory:{url:"http://m/memory", token_env:"MEMORY_TOKEN", zdr:false, profile:"coder", class_prefix:"lung-class-", domain_prefix:"lung-domain-"}}' "$T/home/host.json.noid" > "$T/home/host.json"
jq --arg oauth "$T/oauth" '.repos.cached = .repos.proj | .credentials["cached-login"] = {project:"cached", login:{store:$oauth}}' "$T/home/host.json" > "$T/home/host.json.m" && mv "$T/home/host.json.m" "$T/home/host.json"
claim memdom cached; work memdom MEMORY_TOKEN=$secret && [ "$(memprof memdom | jq -c '[.memory_banks, .memory_write_bank, has("memory_timeout_ms")]')" = '[["lung-class-coder","lung-domain-cached"],"lung-domain-cached",false]' ] && ran_case || fail "another project does not get its own domain bank: $(memprof memdom)"
# Zero-Disk Docs (I-23): host-profile static_docs and dynamic_docs pass-through into LUNG_MEMORY_PROFILE, null omits both, and malformed values refuse cleanly
jq '. + {memory:{url:"http://m/memory", token_env:"MEMORY_TOKEN", zdr:false, profile:"coder", class_prefix:"lung-class-", domain_prefix:"lung-domain-", static_docs:["AGENTS.md","docs/arch.md"], dynamic_docs:["STATUS.md"]}}' "$T/home/host.json.noid" > "$T/home/host.json"
claim memdocs proj; work memdocs MEMORY_TOKEN=$secret && ran_case || fail "a profile with static_docs/dynamic_docs failed the worker: $(cat "$T/out.memdocs")"
[ "$(memprof memdocs | wc -l)" = 1 ] && [ "$(memprof memdocs | jq -c '{static_docs, dynamic_docs}')" = '{"static_docs":["AGENTS.md","docs/arch.md"],"dynamic_docs":["STATUS.md"]}' ] && ran_case || fail "static_docs/dynamic_docs did not pass through into LUNG_MEMORY_PROFILE: $(memprof memdocs)"
jq '. + {memory:{url:"http://m/memory", token_env:"MEMORY_TOKEN", zdr:false, profile:"coder", class_prefix:"lung-class-", domain_prefix:"lung-domain-", static_docs:null, dynamic_docs:null}}' "$T/home/host.json.noid" > "$T/home/host.json"
claim memdocsnull proj; work memdocsnull MEMORY_TOKEN=$secret && ran_case || fail "a profile with null static_docs/dynamic_docs failed the worker: $(cat "$T/out.memdocsnull")"
[ "$(memprof memdocsnull | jq -c '[has("static_docs"), has("dynamic_docs")]')" = '[false,false]' ] && ran_case || fail "null static_docs/dynamic_docs were not omitted from LUNG_MEMORY_PROFILE: $(memprof memdocsnull)"
jq '. + {memory:{url:"http://m/memory", token_env:"MEMORY_TOKEN", zdr:false, profile:"coder", class_prefix:"lung-class-", domain_prefix:"lung-domain-", static_docs:["bad doc"]}}' "$T/home/host.json.noid" > "$T/home/host.json"
claim membadstatic proj; work membadstatic MEMORY_TOKEN=$secret && ran_case || fail "a bad static_docs failed the worker"
grep -q 'memory.static_docs' "$T/out.membadstatic" && [ ! -e "$T/kept/membadstatic/orch-spec.json" ] && ran_case || fail "invalid static_docs was not refused naming memory.static_docs: $(cat "$T/out.membadstatic")"
jq '. + {memory:{url:"http://m/memory", token_env:"MEMORY_TOKEN", zdr:false, profile:"coder", class_prefix:"lung-class-", domain_prefix:"lung-domain-", dynamic_docs:[1]}}' "$T/home/host.json.noid" > "$T/home/host.json"
claim membaddyn proj; work membaddyn MEMORY_TOKEN=$secret && ran_case || fail "a bad dynamic_docs failed the worker"
grep -q 'memory.dynamic_docs' "$T/out.membaddyn" && [ ! -e "$T/kept/membaddyn/orch-spec.json" ] && ran_case || fail "invalid dynamic_docs was not refused naming memory.dynamic_docs: $(cat "$T/out.membaddyn")"
cp "$T/home/host.json.noid" "$T/home/host.json"
# the mutants of the route (a route that ignores `to`, an item's profile overriding an identity's) are the real reader's, shown to fail in Lung.IdentityCheck
# stage timing (`LungSpec.PoolEvent.Stages`): the report always carries `stagesS` with the six stages as whole seconds that sum to at most the run's wall time (the orchestrator's trace gives the agent and validate spans)
[ "$(jq -r 'has("stagesS")' "$T/report.item1.json")" = true ] && ran_case || fail "the report does not carry stagesS"
claim stg proj; t0=$(date +%s); work stg STAGE_SLEEP=1 && ran_case || fail "a run with stage timing failed: $(cat "$T/out.stg")"; t1=$(date +%s)
[ "$(jq -c '.stagesS | keys' "$T/report.stg.json")" = '["agent","cleanup","prebuild","prepare","push","queueWait","validate"]' ] && ran_case || fail "the stages are not the closed set of keys"
[ "$(jq -r '.stagesS | [.prepare,.prebuild,.agent,.validate,.push,.cleanup] | all(type == "number" and . >= 0 and . == floor)' "$T/report.stg.json")" = true ] && ran_case || fail "a stage is not a whole number of seconds"
[ "$(jq -r '.stagesS.agent' "$T/report.stg.json")" = 1 ] && [ "$(jq -r '.stagesS.queueWait' "$T/report.stg.json")" = null ] && ran_case || fail "the agent stage is not the trace's 1.5 s, or queueWait is not null"
[ "$(jq -r --argjson w $((t1 - t0)) '.stagesS | (.prepare + .prebuild + .agent + .validate + .push + .cleanup) <= $w' "$T/report.stg.json")" = true ] && [ "$(jq -r .landed "$T/report.stg.json")" = 0123456789abcdef ] && ran_case || fail "the stages exceed the run's wall time, or the report lost a member"
# telemetry (host profile key `telemetry`, absent = off): with it on a run leaves a spool whose lines are typed events with a gapless `seq`; with it off, nothing is written
claim tel1 proj; work tel1 && ran_case || fail "a run with telemetry off failed"
[ ! -e "$T/spool" ] && ran_case || fail "telemetry off wrote a spool"
cp "$T/home/host.json" "$T/home/host.json.notel"
jq --arg d "$T/spool" '. + {telemetry:{spool_dir:$d, tenant:"t0"}}' "$T/home/host.json.notel" > "$T/home/host.json"
claim tel2 proj; work tel2 LUNG_IMAGE=img0 LUNG_COMMIT=c0 && ran_case || fail "a run with telemetry on failed: $(cat "$T/out.tel2")"
S2="$T/spool/tel2.jsonl"
[ -s "$S2" ] && [ "$(stat -c %a "$S2")" = 600 ] && [ "$(stat -c %a "$T/spool")" = 700 ] && ran_case || fail "the spool is missing or not owner-only"
[ "$(jq -s -c '[.[].seq] == [range(1; length + 1)]' "$S2")" = true ] && ran_case || fail "the spool's seq are not 1..n"
[ "$(jq -s -r 'all(.version == 1 and .tenant == "t0" and .run == "tel2" and .item == "tel2" and .image == "img0" and .commit == "c0" and (.at | type) == "number" and (.instance | length) > 0)' "$S2")" = true ] && ran_case || fail "a spool line lacks its envelope"
[ "$(jq -s -c '[.[].kind]' "$S2")" = '["prepared","roundStarted","landed"]' ] && [ "$(jq -r 'select(.kind == "landed") | .sha' "$S2")" = 0123456789abcdef ] && ran_case || fail "the lifecycle events are not prepared, roundStarted, landed"
# a spool that cannot be written is never an error to the run: the batch is counted and the run still reports
chmod 500 "$T/spool"; rm -f "$T/spool/tel3.jsonl"
claim tel3 proj; work tel3 && ran_case || fail "an unwritable spool failed the run"
[ "$(jq -r .landed "$T/report.tel3.json")" = 0123456789abcdef ] && ran_case || fail "an unwritable spool changed the report"
chmod 700 "$T/spool"
cp "$T/home/host.json.notel" "$T/home/host.json"
# reap: what a killed worker left is kept and destroyed by the same code
mkdir -p "$T/home/runs/item7" "$T/tmp/lung-run.dead" "$T/tmp/lung-run.dead/journals"
git -C "$T/clone" worktree add -q "$T/clone.wt/agent-item7" -b agent/item7 origin/main
echo hi > "$T/clone.wt/agent-item7/new.txt"
base=$(git -C "$T/clone" rev-parse origin/main)
echo "$T/clone" > "$T/home/runs/item7/repo"; echo proj > "$T/home/runs/item7/project"; echo "$T/clone.wt/agent-item7" > "$T/home/runs/item7/work"; echo agent/item7 > "$T/home/runs/item7/branch"
echo "$T/tmp/lung-run.dead" > "$T/home/runs/item7/scratch"; echo "$base" > "$T/home/runs/item7/base"; echo journal > "$T/tmp/lung-run.dead/journals/j"
mkdir -p "$T/tmp/lung-run.dead/home"
printf '%s\n' '{"set":"spend","answers":{"progress":{"judgment":"failed"}}}' > "$T/checkpoint"
cp "$T/checkpoint" "$T/tmp/lung-run.dead/home/judgments.jsonl"
touch "$T/tmp/lung-run.dead/home/unrelated"
env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap item7 && ran_case || fail "reap failed"
[ "$(cat "$T/kept/item7/journals/j" 2>/dev/null)" = journal ] && ran_case || fail "reap did not keep the killed worker's journals"
cmp -s "$T/checkpoint" "$T/kept/item7/judgments.jsonl" && [ ! -e "$T/kept/item7/home" ] && [ ! -e "$T/kept/item7/unrelated" ] && ran_case || fail "reap must preserve only the judge trail from scratch home"
grep -q new.txt "$T/kept/item7/change.patch" && ran_case || fail "reap did not keep the unsaved work as change.patch"
[ ! -e "$T/clone.wt/agent-item7" ] && [ ! -e "$T/home/runs/item7" ] && [ ! -e "$T/tmp/lung-run.dead" ] && ran_case || fail "reap left the worktree, the run record or the scratch"
git -C "$T/clone" rev-parse --verify -q refs/heads/agent/item7 >/dev/null && ran_case || fail "reap deleted a branch that never landed (the artifact rule)"
# A based checkout can refuse removal even after evidence was saved. A
# locked worktree needs two forces; the worker must never override the lock.
rec="$T/home/runs/locked"; wt="$T/clone.wt/agent-locked"; scr="$T/tmp/lung-run.locked"
mkdir -p "$rec" "$scr/journals"
git -C "$T/clone" worktree add -q "$wt" -b agent/locked origin/main
git -C "$T/clone" worktree lock "$wt"
echo "$T/clone" > "$rec/repo"; echo proj > "$rec/project"; echo agent/locked > "$rec/branch"
echo "$wt" > "$rec/work"; echo "$base" > "$rec/base"; echo "$scr" > "$rec/scratch"
echo retained > "$scr/journals/j"; echo unpublished > "$wt/new.txt"
reap_locked() { env -i PATH="$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap locked; }
rc=0; reap_locked 2>"$T/locked.err" || rc=$?
[ "$rc" = 2 ] && [ -s "$T/locked.err" ] && [ -s "$rec/work" ] && [ -s "$scr/journals/j" ] &&
  [ "$(cat "$wt/new.txt")" = unpublished ] && [ "$(leftovers)" = 2 ] && ran_case || fail 'locked checkout lost evidence or ownership'
git -C "$T/clone" worktree unlock "$wt"
reap_locked && [ ! -e "$rec" ] && [ ! -e "$wt" ] && [ ! -e "$scr" ] && [ "$(leftovers)" = 1 ] &&
  grep -q unpublished "$T/kept/locked/change.patch" && [ -s "$T/kept/locked/journals/j" ] && ran_case || fail 'checkout retry or preserved patch failed'
# Interrupted foreign checkout: add succeeded but HEAD is not recorded yet.
# No patch base exists, so a refused Git removal must preserve the entire run.
rec="$T/home/runs/handoff"; wt="$T/clone.wt/agent-handoff"; sibling="$T/clone.wt/other"
mkdir -p "$rec" "$T/tmp/lung-run.handoff"
git -C "$T/clone" worktree add -q "$wt" -b agent/handoff origin/main
git -C "$T/clone" worktree add -q "$sibling" -b other origin/main
echo unrelated > "$sibling/local"
echo "$T/clone" > "$rec/repo"; echo proj > "$rec/project"; echo agent/handoff > "$rec/branch"
echo "$wt" > "$rec/work"; echo "$T/tmp/lung-run.handoff" > "$rec/scratch"
reap_handoff() { env -i PATH="$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap handoff; }
echo unpublished > "$wt/local"
rc=0; reap_handoff 2>"$T/reap.err" || rc=$?
[ "$rc" = 2 ] && [ -s "$T/reap.err" ] && [ -s "$rec/work" ] && [ -d "$T/tmp/lung-run.handoff" ] &&
  [ "$(cat "$wt/local")" = unpublished ] && ran_case || fail 'unbased dirty work or recovery record lost'
mv "$wt/local" "$T/saved"
reap_handoff && [ ! -e "$wt" ] && [ ! -e "$rec" ] && [ ! -e "$T/tmp/lung-run.handoff" ] &&
  [ "$(leftovers)" = 2 ] && [ "$(cat "$sibling/local")" = unrelated ] &&
  git -C "$T/clone" show-ref --verify --quiet refs/heads/agent/handoff && ran_case || fail 'handoff retry or sibling preservation failed'
mv "$sibling/local" "$T/saved-other"; git -C "$T/clone" worktree remove "$sibling"
# reap must retain the run record and report nonzero when rmScratch or rmRunDir fails,
# preserve kept evidence, and succeed on retry once the fault is removed.
rec_fail="$T/home/runs/rmfail"; scr_fail="$T/tmp/lung-run.rmfail"
mkdir -p "$rec_fail" "$scr_fail/journals" "$T/shim-bin"
echo "$T/clone" > "$rec_fail/repo"; echo proj > "$rec_fail/project"
echo "$scr_fail" > "$rec_fail/scratch"; echo journal-rmfail > "$scr_fail/journals/j"
real_rm=$(command -v rm)
cat > "$T/shim-bin/rm" <<SHIM
#!/bin/sh
for a in "\$@"; do
  if [ "\$a" = "\${FAIL_RM_TARGET:-}" ]; then
    echo "simulated rm failure on \$a" >&2
    exit 1
  fi
done
exec "$real_rm" "\$@"
SHIM
chmod +x "$T/shim-bin/rm"
rc=0; env -i FAIL_RM_TARGET="$scr_fail" PATH="$T/shim-bin:$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap rmfail 2>"$T/rmfail.err" || rc=$?
[ "$rc" = 2 ] && [ -s "$T/rmfail.err" ] && [ -d "$rec_fail" ] && [ -d "$scr_fail" ] &&
  [ "$(cat "$T/kept/rmfail/journals/j" 2>/dev/null)" = journal-rmfail ] && ran_case || fail "reap did not fail nonzero or retain record/evidence on rmScratch failure (exit $rc): $(cat "$T/rmfail.err" 2>/dev/null)"
# Retry without the rmScratch fault: reap succeeds, removes scratch and run record, preserves kept evidence.
env -i PATH="$T/shim-bin:$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap rmfail &&
  [ ! -e "$scr_fail" ] && [ ! -e "$rec_fail" ] &&
  [ "$(cat "$T/kept/rmfail/journals/j" 2>/dev/null)" = journal-rmfail ] && ran_case || fail "reap retry after clearing rmScratch fault failed"
# Also report rmRunDir failure nonzero and retain the run record.
rec_rundir="$T/home/runs/rmrundir"
mkdir -p "$rec_rundir"
echo proj > "$rec_rundir/project"
rc=0; env -i FAIL_RM_TARGET="$rec_rundir" PATH="$T/shim-bin:$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap rmrundir 2>"$T/rmrundir.err" || rc=$?
[ "$rc" = 2 ] && [ -s "$T/rmrundir.err" ] && [ -d "$rec_rundir" ] && ran_case || fail "reap did not fail nonzero or retain record on rmRunDir failure (exit $rc): $(cat "$T/rmrundir.err" 2>/dev/null)"
"$real_rm" -rf "$rec_rundir"
# reap must retain scratch journal and run record and report nonzero when cp -a fails on journals,
# and succeed on retry once the fault is removed.
rec_cp="$T/home/runs/cpfail"; scr_cp="$T/tmp/lung-run.cpfail"
mkdir -p "$rec_cp" "$scr_cp/journals"
echo "$T/clone" > "$rec_cp/repo"; echo proj > "$rec_cp/project"
echo "$scr_cp" > "$rec_cp/scratch"; echo journal-cpfail > "$scr_cp/journals/j"
real_cp=$(command -v cp)
cat > "$T/shim-bin/cp" <<SHIM
#!/bin/sh
for a in "\$@"; do
  if [ "\$a" = "\${FAIL_CP_TARGET:-}" ]; then
    echo "simulated cp failure on \$a" >&2
    exit 1
  fi
done
exec "$real_cp" "\$@"
SHIM
chmod +x "$T/shim-bin/cp"
rc=0; env -i FAIL_CP_TARGET="$scr_cp/journals" PATH="$T/shim-bin:$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap cpfail 2>"$T/cpfail.err" || rc=$?
[ "$rc" = 2 ] && [ -s "$T/cpfail.err" ] && [ -d "$rec_cp" ] && [ "$(cat "$scr_cp/journals/j" 2>/dev/null)" = journal-cpfail ] && ran_case ||
  fail "reap did not fail nonzero or retain record/source journal on cp -a failure (exit $rc): $(cat "$T/cpfail.err" 2>/dev/null)"
# Retry without the cp fault: reap succeeds, copies intact journal, removes scratch and run record.
env -i PATH="$T/shim-bin:$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" LUNG_KEEP_RUN="$T/kept" "$W" reap cpfail &&
  [ ! -e "$scr_cp" ] && [ ! -e "$rec_cp" ] &&
  [ "$(cat "$T/kept/cpfail/journals/j" 2>/dev/null)" = journal-cpfail ] && ran_case ||
  fail "reap retry after clearing cp fault failed"
# hard-cap escalation and salvage (HardCapEscalation): hitting LUNG_FUSE_USD preserves change.patch, writes escalation.json, attaches escalation to report, and opens exactly one lung.asks row with silence_default='wait'
claim fuse1 proj; work fuse1 ORCH_FUSE=1 ASK_LOG="$T/fuse1.asks" ASK_SQL="$T/fuse1.sql" && ran_case || fail "hard-cap escalation run failed: $(cat "$T/out.fuse1")"
grep -q "partial salvage work" "$T/kept/fuse1/change.patch" && ran_case || fail "hard-cap stop did not preserve worktree patch in kept/fuse1/change.patch"
[ -s "$T/kept/fuse1/escalation.json" ] && [ "$(jq -r .item_id "$T/kept/fuse1/escalation.json")" = fuse1 ] && [ "$(jq -r .patch_dir "$T/kept/fuse1/escalation.json")" = "kept/fuse1/" ] && [ "$(jq -r .ask_id "$T/kept/fuse1/escalation.json")" != null ] && ran_case || fail "escalation.json missing or malformed: $(cat "$T/kept/fuse1/escalation.json" 2>/dev/null)"
[ "$(jq -r '.outcome.kind' "$T/report.fuse1.json")" = fuse ] && [ "$(jq -r '.escalation.item_id' "$T/report.fuse1.json")" = fuse1 ] && [ "$(jq -r '.escalation.patch_dir' "$T/report.fuse1.json")" = "kept/fuse1/" ] && ran_case || fail "report did not carry typed escalation: $(cat "$T/report.fuse1.json")"
# A distinct worker consumes only evidence returned for the reviewed base.
for k in missing stale current; do
  id="recover-$k"; claim "$id" proj
  base=$(git -C "$T/clone" rev-parse origin/main)
  if [ "$k" = stale ]; then base=old; fi
  jq --arg base "$base" '.body.salvage={decision:"needed",target_base:$base}' "$T/claim.$id.json" > "$T/recovery.json"
  mv "$T/recovery.json" "$T/claim.$id.json"
  patch="$T/kept/fuse1/change.patch"; if [ "$k" = missing ]; then patch=; fi
  rm -f "$T/orch.argv"
  work "$id" PRIOR_PATCH="$patch" || fail "salvage $k worker failed"
  if [ "$k" = current ]; then
    jq -e '. as $s | (.agent.env.LUNG_TASK_RO == ($s.scratch+"/prior.patch")) and (.prompt | contains($s.scratch+"/prior.patch"))' "$T/kept/$id/orch-spec.json" >/dev/null && ran_case || fail 'candidate not handed to the agent read-only'
  else
    [ ! -e "$T/orch.argv" ] && jq -e '.landed==null' "$T/report.$id.json" >/dev/null && ran_case || fail "salvage $k started orchestration"
  fi
done
[ "$(wc -l < "$T/fuse1.asks")" = 1 ] && [ "$(wc -l < "$T/fuse1.sql")" = 1 ] && ran_case || fail "expected exactly 1 lung.asks insert, got $(wc -l < "$T/fuse1.asks")"
grep -q "'wait'" "$T/fuse1.sql" && grep -q "approve_tranche" "$T/fuse1.asks" && grep -q "salvage_and_split" "$T/fuse1.asks" && grep -q "abandon" "$T/fuse1.asks" && ran_case || fail "lung.asks insert lacked silence_default='wait' or the three typed choices"
# zero-config host bootstrap (slice 3): without LUNG_HOST_PROFILE, lung-work loads from lung.host_profiles using DB pointer + LUNG_HOST and fails closed on unreachable DB or missing host row
claim dbhost1 proj; mkdir -p "$T/home/runs/dbhost1"; rm -f "$T/report.dbhost1.json"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbhost LUNG_HOST=db-host-01 LUNG_TOOL_ROOT="$T/tool" HP_REPO="$T/clone" HP_OAUTH="$T/oauth" LUNG_CLAIM_FROM="$T/claim.dbhost1.json" LUNG_REPORT_FILE="$T/report.dbhost1.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.dbhost1" 2>&1 && [ "$(jq -r .landed "$T/report.dbhost1.json")" = 0123456789abcdef ] && ran_case || fail "zero-config DB host profile run failed: $(cat "$T/out.dbhost1")"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbhost LUNG_HOST=db-host-01 PG_DOWN=1 LUNG_CLAIM_FROM="$T/claim.dbhost1.json" LUNG_REPORT_FILE="$T/report.dbhost1.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.dbdown" 2>&1 || rc=$?
[ "$rc" = 2 ] && grep -q "host profile DB unreachable" "$T/out.dbdown" && ran_case || fail "zero-config unreachable DB did not fail closed (exit $rc): $(cat "$T/out.dbdown")"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbhost LUNG_HOST=db-host-01 HP_EMPTY=1 LUNG_CLAIM_FROM="$T/claim.dbhost1.json" LUNG_REPORT_FILE="$T/report.dbhost1.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.dbmiss" 2>&1 || rc=$?
[ "$rc" = 2 ] && grep -q "host profile not found in lung.host_profiles" "$T/out.dbmiss" && ran_case || fail "zero-config missing host row did not fail closed (exit $rc): $(cat "$T/out.dbmiss")"
[ -d "$T/home/repos/proj/.git" ] && jq -e --arg bin "$(dirname "$(realpath "$W")")/lung-agent" '.agent.env.LUNG_TASK_BIN==$bin' "$T/spec.copy" >/dev/null && ran_case || fail 'database launch did not use cache and sibling agent'
jq -e '.fuse == 1500000000000 and (.agent.env.LUNG_TASK_LAUNCH | split(" ") | index("LUNG_FUSE_USD=1.5") != null)' "$T/spec.copy" >/dev/null && ran_case || fail 'database worker lost the fractional fuse before launch'
claim dbswap proj; mkdir -p "$T/home/runs/dbswap"; rm -f "$T/orch.argv"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbhost LUNG_HOST=db-host-01 SUBSTITUTE_BODY=1 LUNG_TOOL_ROOT="$T/tool" HP_REPO="$T/clone" HP_OAUTH="$T/oauth" LUNG_CLAIM_FROM="$T/claim.dbswap.json" LUNG_REPORT_FILE="$T/report.dbswap.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.dbswap" 2>&1 &&
  [ ! -e "$T/orch.argv" ] && grep -q 'dispatch not authorized' "$T/out.dbswap" && ran_case || fail 'substituted delivery reached checkout'
# A route from a second project cannot be paired with this provider, even with an identical provider_ref.
claim dbmixed proj; mkdir -p "$T/home/runs/dbmixed"; rm -f "$T/orch.argv"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbhost LUNG_HOST=db-host-01 ROUTE_PID=p2 LUNG_TOOL_ROOT="$T/tool" HP_REPO="$T/clone" HP_OAUTH="$T/oauth" LUNG_CLAIM_FROM="$T/claim.dbmixed.json" LUNG_REPORT_FILE="$T/report.dbmixed.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.dbmixed" 2>&1 &&
  jq -e '.outcome.kind == "runFailed" and .landed == null' "$T/report.dbmixed.json" >/dev/null &&
  [ ! -e "$T/orch.argv" ] && grep -q 'worker routing scope mismatch' "$T/out.dbmixed" && ran_case || fail 'mixed-project route reached orchestration'
claim dbshort proj; mkdir -p "$T/home/runs/dbshort"; rm -f "$T/orch.argv" "$T/route.log"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbhost LUNG_HOST=db-host-01 REMAINING=1500000000001 LUNG_TOOL_ROOT="$T/tool" HP_REPO="$T/clone" HP_OAUTH="$T/oauth" LUNG_CLAIM_FROM="$T/claim.dbshort.json" LUNG_REPORT_FILE="$T/report.dbshort.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.dbshort" 2>&1 &&
  jq -e '.outcome.kind == "runFailed" and .landed == null' "$T/report.dbshort.json" >/dev/null &&
  [ ! -e "$T/orch.argv" ] && [ ! -e "$T/route.log" ] && ran_case || fail 'one-pico shortfall reached paid work'
claim dbstale proj; mkdir -p "$T/home/runs/dbstale"; rm -f "$T/orch.argv"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_POOL_PSQL="$T/bin/psql" PGHOST=localhost PGPORT=5432 PGDATABASE=lung PGUSER=h_dbhost LUNG_HOST=db-host-01 RECEIPT_GEN=2 RECEIPT_ID=dbstale LUNG_TOOL_ROOT="$T/tool" HP_REPO="$T/clone" HP_OAUTH="$T/oauth" LUNG_CLAIM_FROM="$T/claim.dbstale.json" LUNG_REPORT_FILE="$T/report.dbstale.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.dbstale" 2>&1 &&
  [ ! -e "$T/orch.argv" ] && grep -q 'reservation refused or unconfirmed' "$T/out.dbstale" && ran_case || fail 'stale reservation reached orchestration'
# broker-backed launch (decision 0070, zero Doppler in cloud): askRouter and run mint+revoke per-run keys, write 0600 LUNG_CREDENTIAL_FILE, and emit empty launch tail even if default_launcher is present or absent
cat > "$T/mock_broker.py" <<'PY'
import http.server, json, sys

LOG = sys.argv[1]
PORT_FILE = sys.argv[2]
seq = 0

class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_POST(self):
        global seq
        ln = int(self.headers.get("content-length", "0"))
        body = json.loads(self.rfile.read(ln) or "{}")
        auth = self.headers.get("authorization", "")
        with open(LOG, "a") as f:
            f.write(json.dumps({"path": self.path, "auth": auth, "body": body}) + "\n")
        if auth != "Bearer brk-tok-123":
            self.send_response(401)
            self.end_headers()
            self.wfile.write(b'{"ok":false,"error":"unauthorized"}')
            return
        if self.path == "/v1/openrouter/mint":
            seq += 1
            resp = {"ok": True, "key": f"sk-minted-{seq}", "hash": f"hash-{seq}", "name": f"{body.get('project')}:{body.get('run_id')}"}
            self.send_response(201)
            self.end_headers()
            self.wfile.write(json.dumps(resp).encode())
        elif self.path == "/v1/openrouter/revoke":
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b'{"ok":true}')
        else:
            self.send_response(404)
            self.end_headers()

srv = http.server.HTTPServer(("127.0.0.1", 0), H)
with open(PORT_FILE, "w") as f:
    f.write(str(srv.server_address[1]))
srv.serve_forever()
PY
python3 "$T/mock_broker.py" "$T/broker.log" "$T/broker.port" &
BRK_PID=$!
trap 'kill "$BRK_PID" 2>/dev/null || true; rm -rf "$T"' EXIT
for _ in $(seq 1 50); do [ -s "$T/broker.port" ] && break; sleep 0.05; done
BRK_URL="http://127.0.0.1:$(cat "$T/broker.port")"
cat > "$T/bin/doppler" <<'DOP'
#!/bin/sh
echo "doppler must not be called for broker" >&2
exit 99
DOP
chmod +x "$T/bin/doppler"
cat > "$T/bin/lung-agent" <<LA
#!/bin/sh
[ "\$1" = route ] || exit 3
jq -c . "\$2" >> "$T/route.log"
printf '%s|%s
' "\${LUNG_CREDENTIAL_FILE:-}" "\$(cat "\${LUNG_CREDENTIAL_FILE:-/dev/null}" 2>/dev/null || true)" > "$T/router.cred"
echo '{"class":"everyday","level":"normal","model":"routed/m","reasoning":"low","classSource":"router","levelSource":"router"}'
LA
chmod +x "$T/bin/lung-agent"
jq -n --arg tool "$T/tool" --arg clone "$T/clone" --arg lb "$T/bin/lung-agent" --arg ep "$BRK_URL"   '{id:"cloud1", model:"base/m", lung_bin:$lb, calls_per_hour:60, verify_rounds:6, orchestrate_fuse_usd:"2", route:1, sessions:1, orchestrate:1,
    default_launcher:["doppler","run","-p","fleet","-c","dev_work","--"],
    queue:{host:"localhost", port:5432, db:"lung"},
    credentials:{"proj-broker":{project:"proj", broker:{endpoint:$ep, identity:"w-cloud-1"}}},
    classes:{everyday:{fuse_usd:"1.5"}}, repos:{lung:$tool, proj:$clone}}' > "$T/home/host.broker.json"
claim brk1 proj; mkdir -p "$T/home/runs/brk1"; rm -f "$T/report.brk1.json"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.broker.json" LUNG_POOL_PSQL="$T/bin/psql" PG_CRED_SRC=broker PG_CRED_REF=proj-broker LUNG_BROKER_TOKEN=brk-tok-123 LUNG_CLAIM_FROM="$T/claim.brk1.json" LUNG_REPORT_FILE="$T/report.brk1.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.brk1" 2>&1 && ran_case || fail "broker-backed run failed: $(cat "$T/out.brk1")"
[ "$(jq -r .landed "$T/report.brk1.json")" = 0123456789abcdef ] && ran_case || fail "broker-backed run did not land"
[ "$(cat "$T/router.cred")" = "$(jq -r .scratch "$T/kept/brk1/orch-spec.json")/router.key|sk-minted-1" ] && ran_case || fail "askRouter did not receive broker-minted key file: $(cat "$T/router.cred")"
SB="$T/kept/brk1/orch-spec.json"
[ "$(jq -r '.agent.env.LUNG_TASK_LAUNCH | contains("LUNG_CREDENTIAL_FILE=") and (contains("doppler") | not) and (endswith("/credential.key") | not)' "$SB")" = true ] && ran_case || fail "broker launch string invalid: $(jq -r .agent.env.LUNG_TASK_LAUNCH "$SB")"
jq -r '.agent.env.LUNG_TASK_LAUNCH' "$SB" | grep -q "LUNG_CREDENTIAL_FILE=$(jq -r .scratch "$SB")/credential.key" && ran_case || fail "LUNG_CREDENTIAL_FILE did not point to scratch/credential.key"
[ "$(jq -s '[.[].path] | {mint: (map(select(. == "/v1/openrouter/mint")) | length), revoke: (map(select(. == "/v1/openrouter/revoke")) | length)}' "$T/broker.log" | jq -c '[.mint, .revoke]')" = '[2,2]' ] && ran_case || fail "expected 2 mints and 2 revokes (router + run), got: $(cat "$T/broker.log")"
jq -se '[.[] | select(.path=="/v1/openrouter/mint") | .body | [.limit_usd,.limit,.limit_pico]] == [[1,1,"1000000000000"],[1.5,1.5,"1500000000000"]]' "$T/broker.log" >/dev/null && ran_case || fail 'broker exposure differs from router or fractional worker fuse'
# fail closed with noAccess when broker token is missing (never falls back to doppler)
claim brk2 proj; mkdir -p "$T/home/runs/brk2"; rm -f "$T/report.brk2.json"
env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.broker.json" LUNG_POOL_PSQL="$T/bin/psql" PG_CRED_SRC=broker PG_CRED_REF=proj-broker LUNG_CLAIM_FROM="$T/claim.brk2.json" LUNG_REPORT_FILE="$T/report.brk2.json" LUNG_KEEP_RUN="$T/kept" "$W" run > "$T/out.brk2" 2>&1 && [ "$(jq -r '.outcome.kind' "$T/report.brk2.json")" = runFailed ] && grep -q "ended by the pool: noAccess" "$T/out.brk2"  && ran_case || fail "missing LUNG_BROKER_TOKEN did not fail closed with noAccess: $(cat "$T/out.brk2") $(cat "$T/report.brk2.json" 2>/dev/null)"
kill "$BRK_PID" 2>/dev/null || true

ran_done test_work
echo "lung-work: the worker is a program: a landed item reports the orchestrator's line and leaves nothing; a taken branch is made unique; a refusing router is the host's route; a silent run writes no report; the pool's own words are typed; reap cleans a killed worker's leavings: ok"
