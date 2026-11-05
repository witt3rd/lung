#!/usr/bin/env bash
# Tier 1: scripts/action-lander (the decision logic behind .github/workflows/delta-evaluator.yml) can act and can stop. A local bare remote plays GitHub; a gh shim serves JSON fixtures
# through the REAL jq filters of action-lander and scripts/land (it runs `jq` on the --jq expression, like gh); a stub engine records how it is called (one case runs the REAL scripts/land).
# Acts: lands a ready PR (engine called with LAND_NONINTERACTIVE=1 and the evaluated sha), dispatches main's CI after a landing and when main's HEAD has none, drains the OLDEST ready PR whose tier1 is green.
# OBSERVE (the default; any LUNG_LANDER but `action`): decides and COMMENTS (once per head+main), and can touch nothing: no merge, no push, no dispatch, no label edit, the engine only with --dry-run;
# the agreement log (Action decision vs a merge by the agent lander) and its streak. ACTIVE (LUNG_LANDER=action), stops (each with a negative): not ready, draft, fork, closed, superseded head, red main, frozen main (a fix/revert still lands, a green Tier 2 clears it), gh down (fail closed),
# a forged Certificate-Diff-Hash / a foreign Certificate-Base / a claimed non-PASS (REFUSED, `ready` removed, comment), a claimed PASS that skips nothing, a determinism-lint failure on the speculative
# combination, a protected-set PR whose gate diff worsens, a protected file no gate judges without an owner approval on that head, a failing relabel-attack suite, a failing/transient engine.
set -euo pipefail
export LC_ALL=C
unset LUNG_SELECT LUNG_SELECT_BASE   # land-direct runs Tier 1 with LUNG_SELECT=1: a test of what the landers pass on must not inherit the caller's value
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
root=$(pwd); al=$root/scripts/action-lander
. scripts/git-hermetic.sh   # no ambient identity/config/default branch/hooksPath: the CI runner has none of the developer's
fail() { echo "tier1: action-lander: $*" >&2; exit 1; }
command -v jq >/dev/null && ran_case || fail "jq is required (the shim runs the real --jq filters)"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
mkdir -p scripts spec; cp "$root/scripts/lint-determinism.sh" "$root/scripts/lint-pipefail.sh" "$root/scripts/closure-baseline.txt" scripts/
printf '%s\n' 'spec/' 'scripts/closure-baseline.txt' 'scripts/protected-paths.txt' > scripts/protected-paths.txt; echo '# none' > scripts/generated-paths.txt
echo "-- a" > spec/a.lean; printf 'line1\nline2\nline3\n' > code.txt
git add -A; git commit -qm base; git push -q origin HEAD:main
main() { git ls-remote origin refs/heads/main | cut -f1; }
# br <branch> <commit message...> : a branch off main; the caller edits, then `fin`
br() { git checkout -q -b "$1" origin/main; }
fin() { git add -A; git commit -q "${@:2}"; git push -q origin "$1"; git checkout -q --detach origin/main; }
# ---- the gh shim: fixtures are JSON, filters are the real ones
cat > "$T/gh" <<'SH'
#!/bin/bash
T=@T@
echo "$*" >> "$T/gh.calls"
[ ! -e "$T/ghdown" ] || { echo "gh: network unreachable" >&2; exit 1; }
expr=; prev=; for a in "$@"; do [ "$prev" = --jq ] && expr=$a; prev=$a; done
g() { git --git-dir="$T/remote.git" "$@"; }
case "$1 $2" in
  "pr view") [ -e "$T/pr.$3.json" ] || exit 1; jq -r "$expr" "$T/pr.$3.json";;
  "pr list") case "$*" in *"--state merged"*) jq -s 'map(select(.state=="MERGED"))' "$T"/pr.*.json | jq -r "$expr";; *) jq -s 'map(select(.state=="OPEN" and any(.labels[]; .name=="ready")))' "$T"/pr.*.json | jq -r "$expr";; esac;;
  "pr comment") printf 'PR %s: %s\n' "$3" "$5" >> "$T/comments"; jq --arg b "$5" '.comments+=[{body:$b}]' "$T/pr.$3.json" > "$T/pr.tmp" && mv "$T/pr.tmp" "$T/pr.$3.json";;
  "issue list") if [ -e "$T/issue.90.json" ]; then jq -s . "$T/issue.90.json" | jq -r "$expr"; fi;;
  "issue create") t=; b=; for a in "$@"; do [ "$prev" = --title ] && t=$a; [ "$prev" = --body ] && b=$a; prev=$a; done; jq -n --arg t "$t" --arg b "$b" '{number:90,title:$t,body:$b,comments:[]}' > "$T/issue.90.json"; echo "https://github.com/o/r/issues/90";;
  "issue comment") jq --arg b "$5" '.comments+=[{body:$b}]' "$T/issue.$3.json" > "$T/issue.tmp" && mv "$T/issue.tmp" "$T/issue.$3.json";;
  "issue view") jq -r "$expr" "$T/issue.$3.json";;
  "pr edit") jq 'del(.labels[]|select(.name=="ready"))' "$T/pr.$3.json" > "$T/pr.tmp" && mv "$T/pr.tmp" "$T/pr.$3.json";;
  "variable get") [ "$3" = LUNG_WATCHDOG ] && echo on;;   # the revert watchdog is ON (red-check honours the Tier 2 freeze only then)
  "run list") jq -r "$expr" "$T/runs.json";;
  "run view") jq -r "$expr" "$T/run.$3.json";;
  "workflow run") [ ! -e "$T/dispatchfail" ] || { echo "dispatch refused" >&2; exit 1; }; echo "$*" >> "$T/dispatch.log";;
  "pr merge") sha=; for a in "$@"; do [ "$prev" = --match-head-commit ] && sha=$a; prev=$a; done
     head=$(g rev-parse "refs/heads/$(jq -r .headRefName "$T/pr.$3.json")")
     [ "$head" = "$sha" ] || { echo "head moved" >&2; exit 1; }; g merge-base --is-ancestor main "$sha" || { echo "not up to date" >&2; exit 1; }; g update-ref refs/heads/main "$sha";;
esac
SH
sed -i "s|@T@|$T|" "$T/gh"; chmod +x "$T/gh"
cat > "$T/land" <<'SH'
#!/bin/bash
T=@T@
d=; [ "$1" != --dry-run ] || { d="DRY "; shift; }
echo "${d}$1 NONINT=${LAND_NONINTERACTIVE-unset} EXPECT=${LAND_EXPECT_HEAD-unset} SELECT=${LUNG_SELECT-unset}" >> "$T/land.calls"
mode=$(cat "$T/land.mode" 2>/dev/null || echo ok)
# the engine contract (scripts/land): the last stdout line is JSON; exit 0 landed (--dry-run: result would-land), 13 tier1, 10 blocked-red
j() { printf '{"pr":%s,"sha":null,"tier1_seconds":3,"handler_mass":null,"specified_share":null,"result":"%s","exit":%s}\n' "$1" "$2" "$3"; }
case $mode in
  ok) if [ -n "$d" ]; then echo "land: PR $1: dry run: would land abc"; j "$1" would-land 0; else echo "land: PR $1 sha abc tier1 3s"; j "$1" landed 0; fi;;
  fail) echo "land: PR $1: Tier 1 fails (log: x); not landing." >&2; j "$1" tier1 13; exit 13;;
  transient) echo "land: PR $1 is blocked: main is red" >&2; j "$1" blocked-red 10; exit 10;;
  silent) exit 1;;
esac
SH
sed -i "s|@T@|$T|" "$T/land"; chmod +x "$T/land"
export GH="$T/gh" LAND="$T/land" DISPATCH_RETRY_SLEEP=0
# ---- fixtures
sha_of() { git rev-parse "origin/$1"; }
# mkpr <n> <branch> <title> <created> [labels,comma] [flags: draft fork closed green nogreen] : the PR as `gh pr view/list --json` would show it
mkpr() {
  local n=$1 b=$2 title=$3 created=$4 labels=${5-ready} flags=${6-green}; git fetch -q origin
  jq -n --argjson n "$n" --arg b "$b" --arg t "$title" --arg c "$created" --arg sha "$(sha_of "$b")" --arg labels "$labels" --arg flags "$flags" '
    ($flags|split(" ")) as $f | {number:$n, state:(if ($f|index("closed")) then "MERGED" else "OPEN" end), isDraft:(($f|index("draft"))!=null), baseRefName:"main", headRefOid:$sha, headRefName:$b,
      isCrossRepository:(($f|index("fork"))!=null), title:$t, body:("Task-ID: t" + ($n|tostring) + "\nAgent-Run: journal-" + ($n|tostring)), createdAt:$c, labels:[($labels|split(",")|.[]|select(.!="")|{name:.})], reviews:[], comments:[],
      statusCheckRollup:[{name:"tier1", conclusion:(if ($f|index("green")) then "SUCCESS" else "FAILURE" end)}]}' > "$T/pr.$n.json"
}
approve() { local n=$1 oid=${2:-} assoc=${3:-OWNER}; [ -n "$oid" ] || oid=$(jq -r .headRefOid "$T/pr.$n.json"); jq --arg o "$oid" --arg a "$assoc" '.reviews+=[{state:"APPROVED",commit:{oid:$o},authorAssociation:$a}]' "$T/pr.$n.json" > "$T/pr.tmp"; mv "$T/pr.tmp" "$T/pr.$n.json"; }
# ci <t1> <t2> : main's newest push run, with its two jobs ("" = still running)
ci() { rm -f "$T/work/.git/lung-tier2-freeze"; jq -n --arg s "$(main)" '[{databaseId:50,headSha:$s,displayTitle:"feat: the red one",event:"push"}]' > "$T/runs.json"
  jq -n --arg a "$1" --arg b "$2" '{jobs:[{name:"tier1",conclusion:(if $a=="" then null else $a end)},{name:"tier2",conclusion:(if $b=="" then null else $b end)}]}' > "$T/run.50.json"; }
run() { (cd "$T/work" && "$al" "$@") >"$T/out" 2>&1 && rc=0 || rc=$?; }
lands() { if [ -e "$T/land.calls" ]; then wc -l < "$T/land.calls" | tr -d ' '; else echo 0; fi; }
dispatches() { if [ -e "$T/dispatch.log" ]; then wc -l < "$T/dispatch.log" | tr -d ' '; else echo 0; fi; }
haslabel() { jq -e '.labels[]|select(.name=="ready")' "$T/pr.$1.json" >/dev/null; }
# expect_stop <name> <rc> <needle> : no engine call, the output names why
expect_stop() { local name=$1 want=$2 needle=$3 n0=$4; [ "$rc" = "$want" ] && grep -qF -- "$needle" "$T/out" && [ "$(lands)" = "$n0" ] && ran_case || fail "$name: rc=$rc (want $want), engine calls $(lands) (want $n0), needle '$needle': $(cat "$T/out")"; }
base_sha=$(main)
br ok; echo ok > ok.txt; fin ok -m "feat: ok"
br ok2; echo ok2 > ok2.txt; fin ok2 -m "feat: ok2"
ci success success; mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z
# ---- helpers for the observe tests
mkcert() { local name=$1 base=$2 hash=$3 st=$4 file=$5; br "$name"; echo "$name" > "$file"; git add -A; git commit -q -m "feat: $name" -m "$(printf 'Certificate-Base: %s\nCertificate-Status: %s\nCertificate-Diff-Hash: %s' "$base" "$st" "$hash")"; git push -q origin "$name"; git checkout -q --detach origin/main; }
ncom() { jq '.comments|length' "$T/pr.$1.json"; }
lastcom() { jq -r '.comments[-1].body' "$T/pr.$1.json"; }
safe() { ! grep -qE '^(pr merge|pr edit|workflow run|issue close|pr close)' "$T/gh.calls" 2>/dev/null && { [ ! -e "$T/land.calls" ] || ! grep -qv '^DRY ' "$T/land.calls"; }; }   # observe touched nothing and called the engine only with --dry-run
addcom() { jq --arg b "$2" '.comments+=[{body:$b}]' "$T/pr.$1.json" > "$T/pr.tmp"; mv "$T/pr.tmp" "$T/pr.$1.json"; }
export GITHUB_OUTPUT=$T/gho
# ---- OBSERVE: the default (unset, or any value but `action`): it decides and comments; a merge is not reachable
unset LUNG_LANDER; ci success success
git checkout -q -b ob origin/main; echo ob > ob.txt; git add -A; git commit -q -m "feat: ob"; git push -q origin ob; git checkout -q --detach origin/main
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z
run pr 1; [ "$rc" = 0 ] && grep -q "OBSERVE PR 1: every check passed" "$T/out" && [ "$(lands)" = 1 ] && [ "$(ncom 1)" = 1 ] && grep -q "decision=land -->" <<<"$(lastcom 1)" && grep -q "would \*\*land\*\*" <<<"$(lastcom 1)" && safe && ran_case || fail "observe did not decide and comment (and nothing else): rc=$rc $(cat "$T/out" "$T/land.calls")"
grep -qx "DRY 1 NONINT=1 EXPECT=$(sha_of ok) SELECT=unset" "$T/land.calls" && ran_case || fail "the engine was not asked for a dry run of the evaluated head: $(cat "$T/land.calls")"
run pr 1; [ "$rc" = 0 ] && grep -q "already decided" "$T/out" && [ "$(lands)" = 1 ] && [ "$(ncom 1)" = 1 ] && ran_case || fail "observe decided the same head on the same main twice: $(cat "$T/out")"
git checkout -q -b mv origin/main; echo mv > mv.txt; git add -A; git commit -q -m "feat: mv"; git push -q origin mv:main; git checkout -q --detach origin/main; ci success success; git fetch -q origin
run pr 1; [ "$(lands)" = 2 ] && [ "$(ncom 1)" = 2 ] && safe && ran_case || fail "observe did not decide again after main moved: $(cat "$T/out")"
LUNG_LANDER=off run pr 1; LUNG_LANDER=shadow run pr 1; LUNG_LANDER= run pr 1; [ "$(ncom 1)" = 2 ] && safe && ran_case || fail "a LUNG_LANDER that is not action did not observe"
jq '.statusCheckRollup=[]' "$T/pr.1.json" > "$T/pr.tmp"; mv "$T/pr.tmp" "$T/pr.1.json"
# observe never dispatches CI, even for a main with no run, and never touches the label of a refused PR: it only says what it would do
jq '.[0].headSha="0000000000000000000000000000000000000000"' "$T/runs.json" > "$T/r.tmp"; mv "$T/r.tmp" "$T/runs.json"
mkcert o-forged "$(git rev-parse origin/main)" "$(printf '2%.0s' $(seq 64))" PASS o1.txt; mkpr 2 o-forged "feat: o-forged" 2026-01-01T10:00:00Z
run pr 2; [ "$rc" = 0 ] && grep -q "REFUSED PR 2: Certificate-Diff-Hash" "$T/out" && [ "$(ncom 2)" = 1 ] && grep -q "decision=stop -->" <<<"$(lastcom 2)" && grep -q "would \*\*stop\*\*" <<<"$(lastcom 2)" && haslabel 2 && safe && ran_case || fail "observe did not turn a refusal into a stop decision only: rc=$rc $(cat "$T/out")"
ci failure success; mkpr 3 ob "feat: ob" 2026-01-01T10:00:00Z; n0=$(lands); run pr 3
[ "$rc" = 0 ] && grep -q "decision=stop" <<<"$(lastcom 3)" && grep -q "main is red" <<<"$(lastcom 3)" && [ "$(lands)" = "$n0" ] && haslabel 3 && safe && ran_case || fail "observe did not decide stop on a red main: $(cat "$T/out")"
ci success success; echo fail > "$T/land.mode"; mkpr 4 ob "feat: ob2" 2026-01-01T10:00:00Z; run pr 4
[ "$rc" = 0 ] && grep -q "decision=stop" <<<"$(lastcom 4)" && grep -q "Tier 1 fails" <<<"$(lastcom 4)" && haslabel 4 && safe && ran_case || fail "observe did not decide stop from the engine's stop: $(cat "$T/out")"
rm -f "$T/land.mode"; touch "$T/ghdown"; mkpr 5 ob "feat: ob3" 2026-01-01T10:00:00Z; run pr 5; rm -f "$T/ghdown"; [ "$(ncom 5)" = 0 ] && ran_case || fail "observe commented although gh was down"
mkpr 6 ob "feat: ob4" 2026-01-01T10:00:00Z ready "green draft"; run pr 6; [ "$(ncom 6)" = 0 ] && grep -q "a draft" "$T/out" && ran_case || fail "observe decided a draft"
# the engine prints no decision at all: nothing is commented
echo '#!/bin/sh' > "$T/land.none"; chmod +x "$T/land.none"; mkpr 7 ob "feat: ob5" 2026-01-01T10:00:00Z; LAND="$T/land.none" run pr 7; [ "$rc" = 0 ] && [ "$(ncom 7)" = 0 ] && grep -q "gave no decision" "$T/out" && ran_case || fail "an engine without a decision was commented: $(cat "$T/out")"
# drain: one decision per run, the OLDEST undecided first
rm -f "$T"/pr.*.json; ci success success; mkpr 61 ob "feat: a" 2026-01-02T10:00:00Z; mkpr 62 ob "feat: b" 2026-01-01T10:00:00Z; n0=$(lands)
run drain; [ "$(lands)" = $((n0 + 1)) ] && [ "$(ncom 62)" = 1 ] && [ "$(ncom 61)" = 0 ] && ran_case || fail "drain (observe) did not decide the oldest first: $(cat "$T/out")"
run drain; [ "$(lands)" = $((n0 + 2)) ] && [ "$(ncom 61)" = 1 ] && ran_case || fail "drain (observe) did not go on to the next: $(cat "$T/out")"
run drain; [ "$rc" = 0 ] && [ "$(lands)" = $((n0 + 2)) ] && grep -q "nothing decided or landed" "$T/out" && safe && ran_case || fail "drain (observe) re-decided: $(cat "$T/out")"
# plan: is there a decision to compute?
mkpr 63 ob "feat: c" 2026-01-03T10:00:00Z; : > "$T/gho"; run plan pr 63; grep -qx "work=yes" "$T/gho" && ran_case || fail "plan said no work for an undecided PR: $(cat "$T/out")"
run pr 63; : > "$T/gho"; run plan pr 63; grep -qx "work=no" "$T/gho" && ran_case || fail "plan said work for a decided PR"
: > "$T/gho"; run plan drain; grep -qx "work=no" "$T/gho" && ran_case || fail "plan drain said work although every PR is decided: $(cat "$T/out")"
# the agreement log: Action decision vs what the agent lander did (a merge); streak; flip notice at ACTION_FLIP_AFTER
rm -f "$T"/pr.*.json "$T/issue.90.json"; export ACTION_FLIP_AFTER=2
mkmerged() { mkpr "$1" ob "feat: m$1" 2026-01-01T10:00:00Z "" "closed"; [ -z "$2" ] || addcom "$1" "<!-- lung-action-decision head=$(jq -r .headRefOid "$T/pr.$1.json") main=x decision=$2 -->"; }
mkmerged 71 land; mkmerged 72 stop; mkmerged 73 ""
run plan drain; ic=$(jq '.comments|length' "$T/issue.90.json")
[ "$ic" = 2 ] && grep -q "result=agree" <<<"$(jq -r '.comments[0].body' "$T/issue.90.json")" && grep -q "pr=72 result=disagree" <<<"$(jq -r '.comments[1].body' "$T/issue.90.json")" && grep -q "streak: 0 consecutive" "$T/out" && ! grep -q "READY TO FLIP" "$T/out" && ran_case || fail "the agreement log is wrong (agree, disagree, an unobserved merge skipped): $(cat "$T/out") $(jq -c . "$T/issue.90.json")"
run plan drain; [ "$(jq '.comments|length' "$T/issue.90.json")" = 2 ] && ran_case || fail "a merge was logged twice"
mkmerged 74 land; mkmerged 75 land; run plan drain; [ "$(jq '.comments|length' "$T/issue.90.json")" = 4 ] && grep -q "streak: 2 consecutive" "$T/out" && grep -q "READY TO FLIP" "$T/out" && ran_case || fail "two agreements after a disagreement did not reach the flip: $(cat "$T/out")"
mkmerged 76 stop; run plan drain; grep -q "streak: 0 consecutive" "$T/out" && ! grep -q "READY TO FLIP" "$T/out" && ran_case || fail "a disagreement did not reset the streak: $(cat "$T/out")"
[ "$(jq -r .title "$T/issue.90.json")" = "Action lander agreement log" ] && ran_case || fail "the log issue has the wrong title"
unset ACTION_FLIP_AFTER
rm -f "$T"/pr.*.json "$T/issue.90.json" "$T/land.calls" "$T/gh.calls" "$T/comments" "$T/dispatch.log"
# ---- ACTIVE (LUNG_LANDER=action): everything below
export LUNG_LANDER=action; ci success success; mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z
# ---- skips: each a negative of the happy path below
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z ""; run pr 1; expect_stop "not ready" 0 "not labeled ready" 0
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z ready "green draft"; run pr 1; expect_stop "draft" 0 "a draft" 0
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z ready "green fork"; run pr 1; expect_stop "fork" 0 "from a fork" 0
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z ready "green closed"; run pr 1; expect_stop "closed" 0 "MERGED" 0
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z; HEAD_SHA=deadbeef run pr 1; expect_stop "superseded head" 0 "superseded by a newer push" 0
# ---- the happy path: the engine is called with the sha evaluated, non-interactively; CI of main is dispatched; the Certificate claim is not what lands it
d0=$(dispatches); run pr 1
[ "$rc" = 0 ] && [ "$(lands)" = 1 ] && grep -qx "1 NONINT=1 EXPECT=$(sha_of ok) SELECT=unset" "$T/land.calls" && [ "$(dispatches)" = $((d0 + 1)) ] && grep -qx "workflow run ci.yml --ref main" "$T/dispatch.log" && ran_case || fail "a ready PR was not landed as specified: rc=$rc $(cat "$T/out" "$T/land.calls")"
grep -q "diff_hash [0-9a-f]\{64\}" "$T/out" && ran_case || fail "the recomputed diff_hash is not reported: $(cat "$T/out")"
HEAD_SHA=$(sha_of ok) run pr 1; [ "$rc" = 0 ] && [ "$(lands)" = 2 ] && ran_case || fail "the head the event named was refused: $(cat "$T/out")"
# a dispatch that fails (3 tries) fails the run: the landing is not silently without a Tier 2
touch "$T/dispatchfail"; run pr 1; [ "$rc" = 1 ] && grep -q "could not dispatch" "$T/out" && ran_case || fail "a lost dispatch passed: rc=$rc $(cat "$T/out")"; rm -f "$T/dispatchfail"
# main's HEAD has no CI run (a lost dispatch, a GITHUB_TOKEN merge): any invocation dispatches one, even with nothing to land
ci success success; jq '.[0].headSha="0000000000000000000000000000000000000000"' "$T/runs.json" > "$T/r.tmp"; mv "$T/r.tmp" "$T/runs.json"
d0=$(dispatches); mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z ""; run pr 1; [ "$(dispatches)" = $((d0 + 1)) ] && grep -q "has no CI run: dispatching" "$T/out" && ran_case || fail "a main without CI was not given one: $(cat "$T/out")"
ci success success; d0=$(dispatches); run pr 1; [ "$(dispatches)" = "$d0" ] && ran_case || fail "dispatched CI although main's HEAD has a run"
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z
# ---- main red / frozen: scripts/red-check is the one definition (the real script, the real jq filter): a red Tier 1 / a Tier 2 freeze stop a normal PR, a fix/revert passes, gh down fails closed
n0=$(lands)
ci failure success; run pr 1; expect_stop "red main" 0 "main is red" "$n0"
mkpr 2 ok2 "fix(ci): repair main" 2026-01-01T10:00:00Z; run pr 2; [ "$rc" = 0 ] && [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "a fix(ci): PR did not land on a red main: $(cat "$T/out")"
mkpr 2 ok2 "revert: tier2 fails on abc" 2026-01-01T10:00:00Z; n0=$(lands); run pr 2; [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "a revert did not land on a red main"
ci success failure; n0=$(lands); run pr 1; expect_stop "frozen main" 0 "main is frozen" "$n0"
mkpr 2 ok2 "fix(tests): x" 2026-01-01T10:00:00Z; run pr 2; [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "a fix(tests): PR did not land under the freeze"
ci "" ""; n0=$(lands); run pr 1; [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "a Tier 1 still running blocked a landing (it may be the fix)"
# a green Tier 2 clears the freeze; a pull_request run is not main's; a dispatch run is
ci success failure; run pr 1; ci success success; n0=$(lands); run pr 1; [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "a green Tier 2 did not clear the freeze: $(cat "$T/out")"
jq -n --arg s "$(main)" '[{databaseId:51,headSha:$s,displayTitle:"pr run",event:"pull_request"},{databaseId:50,headSha:$s,displayTitle:"new",event:"workflow_dispatch"}]' > "$T/runs.json"
printf '{"jobs":[{"name":"tier1","conclusion":"failure"},{"name":"tier2","conclusion":"success"}]}' > "$T/run.51.json"; printf '{"jobs":[{"name":"tier1","conclusion":"success"},{"name":"tier2","conclusion":"success"}]}' > "$T/run.50.json"
n0=$(lands); run pr 1; [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "a pull_request run counted as main's: $(cat "$T/out")"
printf '{"jobs":[{"name":"tier1","conclusion":"failure"},{"name":"tier2","conclusion":"failure"}]}' > "$T/run.50.json"; n0=$(lands); run pr 1; expect_stop "a red DISPATCH run (the active Action's own merge triggers no push run)" 0 "main is red" "$n0"
ci success success; touch "$T/ghdown"; n0=$(lands); run pr 1; expect_stop "gh down" 0 "WAIT" "$n0"; rm -f "$T/ghdown"
RED_CHECK='echo cannot tell; exit 3' run pr 1; expect_stop "RED_CHECK unknown fails closed" 0 "main is unknown" "$(lands)"
RED_CHECK='echo broken; exit 1' run pr 1; expect_stop "RED_CHECK red" 0 "main is red: broken" "$(lands)"
RED_CHECK='exit 0' run pr 1; [ "$(lands)" -gt "$n0" ] && ran_case || fail "RED_CHECK ok did not land"
# ---- the Certificate-* trailers are claims
ci success success
mkcert c-forged "$base_sha" "$(printf '0%.0s' $(seq 64))" PASS c3.txt
mkcert c-fail "$base_sha" "" FAIL c4.txt
mkcert c-foreign "$(printf 'ab%.0s' $(seq 20))" "" PASS c5.txt
mkcert c-good "$base_sha" "" PASS c1.txt; mkpr 3 c-good "feat: c-good" 2026-01-01T10:00:00Z; n0=$(lands); run pr 3
[ "$rc" = 0 ] && [ "$(lands)" = $((n0 + 1)) ] && grep -q "Certificate-Status: PASS .*NOT trusted" "$T/out" && ran_case || fail "a claimed PASS was not re-verified and landed by the engine: $(cat "$T/out")"
mkpr 4 c-forged "feat: c-forged" 2026-01-01T10:00:00Z; n0=$(lands); run pr 4; expect_stop "forged diff hash" 1 "REFUSED PR 4: Certificate-Diff-Hash" "$n0"
! haslabel 4 && grep -q "^PR 4: .*REFUSED" "$T/comments" && ran_case || fail "a refused PR kept its ready label or got no comment"
mkpr 5 c-fail "feat: c-fail" 2026-01-01T10:00:00Z; run pr 5; expect_stop "claimed FAIL" 1 "claims Certificate-Status: FAIL" "$n0"
mkpr 6 c-foreign "feat: c-foreign" 2026-01-01T10:00:00Z; run pr 6; expect_stop "foreign base" 1 "is not an ancestor of the head" "$n0"
# a claim whose hash is RIGHT is accepted only after the recompute agrees (the same bytes as scripts/certify.py: sha256 of the full-index binary diff)
git checkout -q -b c-right origin/main; echo right > c6.txt; git add -A; git commit -q -m "feat: c-right"; hh=$(git diff --binary --no-ext-diff --no-renames --full-index origin/main HEAD | sha256sum | cut -d' ' -f1)
git commit -q --amend -m "feat: c-right" -m "$(printf 'Certificate-Base: %s\nCertificate-Status: PASS\nCertificate-Diff-Hash: %s' "$(git rev-parse origin/main)" "$hh")"; git push -q origin c-right; git checkout -q --detach origin/main
mkpr 7 c-right "feat: c-right" 2026-01-01T10:00:00Z; run pr 7; [ "$rc" = 0 ] && grep -q "diff_hash $hh" "$T/out" && ran_case || fail "the recomputed hash is not the certify.py one: $(cat "$T/out")"
# ---- the determinism lints run on the speculative combination
br lintbad; printf '#!/usr/bin/env bash\nx=$(ls /tmp)\n' > scripts/bad.sh; fin lintbad -m "feat: lintbad"
mkpr 8 lintbad "feat: lintbad" 2026-01-01T10:00:00Z; n0=$(lands); run pr 8; expect_stop "determinism lint" 1 "lint-determinism.sh fails" "$n0"
# ... and a textual conflict with main is the engine's to resolve or stop on, not a refusal here
br confl1; sed -i 2s/line2/mine/ code.txt; fin confl1 -m "feat: confl1"; br confl2; sed -i 2s/line2/theirs/ code.txt; fin confl2 -m "feat: confl2"
git checkout -q -b mvmain origin/confl2; git push -q origin mvmain:main; git checkout -q --detach origin/main; git push -q origin :mvmain 2>/dev/null || true; ci success success
mkpr 9 confl1 "feat: confl1" 2026-01-01T10:00:00Z; n0=$(lands); run pr 9; [ "$rc" = 0 ] && [ "$(lands)" = $((n0 + 1)) ] && grep -q "textual conflicts" "$T/out" && ran_case || fail "a conflicting PR was not handed to the engine: $(cat "$T/out")"
# ---- the protected set: judged by gate-diff-improving; a protected file no gate judges needs the owner's approval on THIS head
br specpr; echo "-- b" >> spec/a.lean; fin specpr -m "feat: specpr"; mkpr 10 specpr "feat: specpr" 2026-01-01T10:00:00Z; n0=$(lands)
run pr 10; expect_stop "spec change without approval" 0 "waits for an APPROVED review by the repository owner" "$n0"; haslabel 10 && ran_case || fail "a waiting PR lost its ready label"
approve 10 0000000000000000000000000000000000000000; run pr 10; expect_stop "approval of another head" 0 "waits for an APPROVED review" "$n0"
mkpr 10 specpr "feat: specpr" 2026-01-01T10:00:00Z; approve 10 "" MEMBER; run pr 10; expect_stop "approval by a non-owner" 0 "waits for an APPROVED review" "$n0"
mkpr 10 specpr "feat: specpr" 2026-01-01T10:00:00Z; approve 10; run pr 10; [ "$rc" = 0 ] && [ "$(lands)" = $((n0 + 1)) ] && grep -q "owner-approved on this head" "$T/out" && ran_case || fail "an owner-approved spec change was not landed: $(cat "$T/out")"
br gworse; sed -i -E 's/^handler_mass [0-9]+/handler_mass 999999999/' scripts/closure-baseline.txt; fin gworse -m "feat: gworse"
# one node better than whatever the baseline is: the test must not pin a number that every improvement moves
br gbetter; m0=$(sed -n 's/^mass //p' scripts/closure-baseline.txt); sed -i -E "s/^mass $m0\$/mass $((m0 - 1))/" scripts/closure-baseline.txt; fin gbetter -m "feat: gbetter"
git fetch -q origin; mkpr 11 gworse "feat: gworse" 2026-01-01T10:00:00Z; n0=$(lands); run pr 11
expect_stop "a gate that worsens" 1 "the gate-file diff is not purely improving" "$n0"; ! haslabel 11 && ran_case || fail "a worsening gate PR kept ready"
printf '#!/bin/sh\nexit 1\n' > "$T/rs-fail"; printf '#!/bin/sh\nexit 0\n' > "$T/rs-ok"; chmod +x "$T/rs-fail" "$T/rs-ok"
mkpr 12 gbetter "feat: gbetter" 2026-01-01T10:00:00Z; run pr 12; [ "$rc" = 0 ] && grep -q "gate-diff-improving: PASS" "$T/out" && grep -q "relabel-attack suite .* does not exist yet" "$T/out" && [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "an improving gate PR was not landed: $(cat "$T/out")"
mkpr 12 gbetter "feat: gbetter" 2026-01-01T10:00:00Z; n0=$(lands); RELABEL_SUITE="$T/rs-fail" run pr 12; expect_stop "relabel attack suite fails" 1 "relabel-attack fails" "$n0"
mkpr 12 gbetter "feat: gbetter" 2026-01-01T10:00:00Z; RELABEL_SUITE="$T/rs-ok" run pr 12; [ "$rc" = 0 ] && [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "a passing relabel-attack suite refused an improving gate PR: $(cat "$T/out")"
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z; n0=$(lands); RELABEL_SUITE="$T/rs-fail" run pr 1; [ "$(lands)" = $((n0 + 1)) ] && ran_case || fail "the relabel-attack suite judged a PR that touches no gate file"
# ---- the engine's own refusal: the PR's fault (ready off) vs a transient stop (ready kept)
echo fail > "$T/land.mode"; mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z; n0=$(lands); run pr 1; expect_stop "engine refuses" 1 "REFUSED PR 1: scripts/land stopped" "$((n0 + 1))"; ! haslabel 1 && ran_case || fail "an engine refusal kept ready"
echo transient > "$T/land.mode"; mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z; run pr 1; [ "$rc" = 0 ] && grep -q "WAIT PR 1: scripts/land stopped for a transient reason" "$T/out" && haslabel 1 && ran_case || fail "a transient engine stop was treated as a refusal: $(cat "$T/out")"
rm -f "$T/land.mode"
# ---- LUNG_SELECT reaches the engine only when scripts/select-tests.sh exists AND the variable is 1
mkpr 1 ok "feat: ok" 2026-01-01T10:00:00Z; touch "$T/select"
LUNG_SELECT=1 SELECT_TESTS="$T/select" run pr 1; grep -q "^1 .* SELECT=1$" "$T/land.calls" && ran_case || fail "LUNG_SELECT=1 with select-tests.sh did not reach the engine"
LUNG_SELECT=1 SELECT_TESTS="$T/none" run pr 1; [[ "$(tail -1 "$T/land.calls")" == *"SELECT=unset" ]] && ran_case || fail "LUNG_SELECT=1 without select-tests.sh reached the engine (Tier 1 must stay full)"
SELECT_TESTS="$T/select" run pr 1; [[ "$(tail -1 "$T/land.calls")" == *"SELECT=unset" ]] && ran_case || fail "select-tests.sh without LUNG_SELECT=1 reached the engine"
# ---- drain: the OLDEST ready PR whose tier1 is green; a refused one does not block the next
rm -f "$T"/pr.*.json; ci success success
br d1; echo d1 > d1.txt; fin d1 -m "feat: d1"; br d2; echo d2 > d2.txt; fin d2 -m "feat: d2"; br d3; echo d3 > d3.txt; fin d3 -m "feat: d3"; br d4; echo d4 > d4.txt; fin d4 -m "feat: d4"
mkpr 41 d1 "feat: d1" 2026-01-03T10:00:00Z; mkpr 42 d2 "feat: d2" 2026-01-01T10:00:00Z "ready" "nogreen"; mkpr 43 d3 "feat: d3" 2026-01-02T10:00:00Z; mkpr 44 d4 "feat: d4" 2026-01-01T09:00:00Z "" green
n0=$(lands); run drain; [ "$rc" = 0 ] && [ "$(lands)" = $((n0 + 1)) ] && [ "$(tail -1 "$T/land.calls" | cut -d' ' -f1)" = 43 ] && ran_case || fail "drain did not land the oldest ready green PR (43): rc=$rc $(cat "$T/out" "$T/land.calls")"
mkpr 43 d3 "feat: d3" 2026-01-02T10:00:00Z; jq '.labels=[]' "$T/pr.41.json" > "$T/pr.tmp"; mv "$T/pr.tmp" "$T/pr.41.json"; jq '.statusCheckRollup=[{"name":"lint","conclusion":"SUCCESS"}]' "$T/pr.43.json" > "$T/pr.tmp"; mv "$T/pr.tmp" "$T/pr.43.json"
n0=$(lands); run drain; [ "$rc" = 0 ] && [ "$(lands)" = "$n0" ] && grep -q "no open PR is ready with a green tier1" "$T/out" && ran_case || fail "drain landed a PR with no green tier1 check, or an unlabeled one: $(cat "$T/out")"
# the oldest is refused (forged claim): drain goes on to the next, and the run is red
mkcert d-forged "$base_sha" "$(printf '1%.0s' $(seq 64))" PASS d5.txt; mkpr 45 d-forged "feat: d-forged" 2026-01-01T08:00:00Z; mkpr 46 d4 "feat: d4" 2026-01-04T10:00:00Z
n0=$(lands); run drain; [ "$rc" = 1 ] && [ "$(lands)" = $((n0 + 1)) ] && [ "$(tail -1 "$T/land.calls" | cut -d' ' -f1)" = 46 ] && grep -q "REFUSED PR 45" "$T/out" && ran_case || fail "a refused oldest PR blocked the queue (or the run was green): rc=$rc $(cat "$T/out")"
ci failure success; mkpr 46 d4 "feat: d4" 2026-01-04T10:00:00Z; n0=$(lands); run drain; [ "$rc" = 0 ] && [ "$(lands)" = "$n0" ] && ran_case || fail "drain landed onto a red main: $(cat "$T/out")"
echo "action-lander: observe (default) decides and comments once per head+main and touches nothing; the agreement log and streak; active: lands a ready PR once (engine: LAND_NONINTERACTIVE=1, the evaluated sha) and dispatches CI; drains the oldest green; not-ready/draft/fork/superseded/red/frozen/gh-down/forged-or-foreign certificate/lint/worsening gate/unapproved owner file/relabel suite/engine stop all stop: ok"
# ---- the REAL engine: the same decisions end to end through scripts/land (main moves, squash by head match, CI dispatched), with a stand-in Tier 1
unset LAND; rm -f "$T"/pr.*.json "$T/land.calls"; cd "$T/work"; git fetch -q origin; git checkout -q --detach origin/main
br real1; echo r1 > r1.txt; fin real1 -m "feat: real1"; br real2; echo r2 > r2.txt; fin real2 -m "feat: real2"
export TIER1_CMD='echo "trust ledger: 23 entries (stub)"' REGEN_CMD=true GEN_CMD=true; ci success success
mkpr 51 real1 "feat: real1" 2026-01-01T10:00:00Z; mkpr 52 real2 "feat: real2" 2026-01-02T10:00:00Z; m0=$(main); d0=$(dispatches)
run drain; [ "$rc" = 0 ] && grep -q "^land: PR 51 sha" "$T/out" && [ "$(main)" != "$m0" ] && [ "$(git --git-dir="$T/remote.git" show main:r1.txt)" = r1 ] && [ "$(dispatches)" = $((d0 + 1)) ] && ran_case || fail "the real engine did not land the oldest PR through the Action path: rc=$rc $(cat "$T/out")"
ci success success; mkpr 52 real2 "feat: real2" 2026-01-02T10:00:00Z; export LUNG_LANDER=action
(cd "$T/work" && LAND_NONINTERACTIVE= "$root/scripts/land" 52) >"$T/out" 2>&1 && rc=0 || rc=$?; [ "$rc" = 1 ] && grep -q "LUNG_LANDER is action" "$T/out" && ran_case || fail "scripts/land ran interactively while the Action is the lander: rc=$rc $(cat "$T/out")"
echo "action-lander: the real scripts/land lands through the Action path and refuses an interactive run while the switch is action: ok"
# ---- OBSERVE with the REAL engine: the decision is scripts/land --dry-run's; main, the branch and the PR are untouched and no merge call is made (a negative for "no merge is reachable")
unset LUNG_LANDER; rm -f "$T"/pr.*.json "$T/gh.calls" "$T/land.calls" "$T/dispatch.log"; export TIER1_CMD='test ! -e BAD && echo "trust ledger: 23 entries (stub)"'
cd "$T/work"; git fetch -q origin; git checkout -q --detach origin/main
br real3; echo r3 > r3.txt; fin real3 -m "feat: real3"; br real4; touch BAD; fin real4 -m "feat: real4"
mkpr 53 real3 "feat: real3" 2026-01-01T10:00:00Z; mkpr 54 real4 "feat: real4" 2026-01-02T10:00:00Z; ci success success; m0=$(main); t3=$(sha_of real3); t4=$(sha_of real4)
run drain; [ "$rc" = 0 ] && grep -q "decision=land" <<<"$(lastcom 53)" && [ "$(main)" = "$m0" ] && [ "$(sha_of real3)" = "$t3" ] && safe && ran_case || fail "real engine, observe: decision/untouched: rc=$rc $(cat "$T/out")"
run drain; [ "$rc" = 0 ] && grep -q "decision=stop" <<<"$(lastcom 54)" && grep -q "Tier 1 fails" <<<"$(lastcom 54)" && [ "$(main)" = "$m0" ] && [ "$(sha_of real4)" = "$t4" ] && haslabel 54 && safe && ran_case || fail "real engine, observe: a failing Tier 1 must be a stop decision, label kept: rc=$rc $(cat "$T/out")"
! grep -qE '^(pr merge|pr edit|workflow run)' "$T/gh.calls" && ran_case || fail "observe called a mutating gh verb: $(cat "$T/gh.calls")"
ran_done test_action_lander
echo "action-lander: observe with the real engine: the land/stop decision is commented, main, the branch and the PR are untouched, no merge/edit/dispatch call: ok"
