#!/usr/bin/env bash
# Tier 1: scripts/validate_gate can fail, in each of its three checks, and PASS only when all three hold (scratch repo with a local origin, stub Tier 1 and stub judge: offline, no model).
# docs diff -> PASS (the line carries the head sha); spec/ diff -> FAIL naming the path, and neither Tier 1 nor the judge is even run; red Tier 1 -> FAIL, judge not run;
# a Tier 1 that hangs or is absent -> FAIL; judge FAIL / no verdict line / a non-final PASS -> FAIL; missing ref or base -> FAIL; Tier 1 sees a clean detached checkout of the judged sha.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); gate=$root/scripts/validate_gate
fail() { echo "tier1: validate_gate: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"; git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"
git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
mkdir -p docs spec scripts; echo d > docs/a.md; echo s > spec/s.lean; cp "$root/scripts/protected-paths.txt" scripts/
git add -A; git commit -qm base; git push -q origin HEAD:main; git fetch -q origin
# stubs: tier1 records what it saw (HEAD, cleanliness, branch) and fails when RED exists; the judge records its arguments and says $SAYS
cat > "$T/tier1.sh" <<STUB
echo "\$(git rev-parse HEAD) \$(git status --porcelain | wc -l) \$(git symbolic-ref -q HEAD || echo detached) \$PWD" >> $T/tier1.calls
# a clean clone has no hooks path, and the real tier1 (test_githook) fails without it
test "\$(git config --local core.hooksPath)" = scripts/githooks && test ! -e RED
STUB
cat > "$T/judge.sh" <<STUB
echo "\$LUNG_GATE_INNER \$*" >> $T/judge.calls
printf '%b\n' "\$SAYS"
STUB
chmod +x "$T/judge.sh"
export LUNG_GATE_TIER1="bash $T/tier1.sh" LUNG_GATE_JUDGE="$T/judge.sh" LUNG_GATE_TIER1_TIMEOUT=20 SAYS='looks right\nVERDICT: PASS'
branch() { git checkout -q -B "$1" origin/main; }   # a fresh branch off main
commit() { git add -A; git commit -qm "$1"; git rev-parse HEAD; }
run() { rm -f "$T/tier1.calls" "$T/judge.calls"; "$gate" "$T/work" "$1" "the done when" >"$T/out" 2>&1 && rc=0 || rc=$?; last=$(tail -n 1 "$T/out"); }
ncalls() { [ -e "$T/$1.calls" ] && wc -l < "$T/$1.calls" || echo 0; }
# 1. a docs diff passes all three; the verdict carries the head sha; tier1 saw a clean detached checkout of exactly that sha, in a copy (not the working tree)
branch docs; echo more >> docs/a.md; sha=$(commit docs); run docs
[ "$rc" = 0 ] && [ "$last" = "VERDICT: PASS $sha" ] && ran_case || fail "a docs diff did not pass: rc=$rc '$last'"
read -r t_sha t_dirty t_branch t_dir < "$T/tier1.calls"
[ "$t_sha" = "$sha" ] && [ "$t_dirty" = 0 ] && [ "$t_branch" = detached ] && [ "$t_dir" != "$T/work" ] && ran_case || fail "tier1 did not see a clean detached checkout of the sha ($(cat "$T/tier1.calls"))"
[ "$(cat "$T/judge.calls")" = "1 the done when $sha" ] && ran_case || fail "the judge was not called once, on the sha, as the inner judge: $(cat "$T/judge.calls")"
# the ref may be a sha too, and the current branch need not be the ref
git checkout -q main; run "$sha"; [ "$rc" = 0 ] && [ "$last" = "VERDICT: PASS $sha" ] && ran_case || fail "a sha ref did not pass: '$last'"
# 2. a protected diff fails, names the path, and runs neither tier1 nor the judge, even when everything else would pass
branch spec; echo x >> spec/s.lean; echo more >> docs/a.md; commit spec >/dev/null; run spec
[ "$rc" = 1 ] && [ "$last" = "VERDICT: FAIL: protected: spec/s.lean" ] && ran_case || fail "a spec/ diff did not fail naming the path: rc=$rc '$last'"
[ "$(ncalls tier1)" = 0 ] && [ "$(ncalls judge)" = 0 ] && ran_case || fail "a protected diff still ran tier1 or the judge"
branch agents; echo x >> AGENTS.md; commit agents >/dev/null; run agents; [ "$rc" = 1 ] && grep -q 'protected: AGENTS.md' "$T/out" && ran_case || fail "an AGENTS.md diff did not fail: '$last'"
branch gate; echo x >> scripts/protected-paths.txt; commit gate >/dev/null; run gate; [ "$rc" = 1 ] && grep -q 'protected: .*scripts/protected-paths.txt' "$T/out" && ran_case || fail "a change to the list did not fail: '$last'"
# 3. a red tier1 fails and the judge is not asked
branch red; touch RED; commit red >/dev/null; run red
[ "$rc" = 1 ] && [[ "$last" == "VERDICT: FAIL: tier1 failed"* ]] && [ "$(ncalls judge)" = 0 ] && ran_case || fail "a red tier1 did not fail closed: rc=$rc '$last' judge=$(ncalls judge)"
# a tier1 that hangs is killed by the timeout and fails; one that is not there fails
branch hang; echo h >> docs/a.md; commit hang >/dev/null
LUNG_GATE_TIER1="sleep 30" LUNG_GATE_TIER1_TIMEOUT=1 run hang; [ "$rc" = 1 ] && [[ "$last" == "VERDICT: FAIL: tier1 timed out"* ]] && [ "$(ncalls judge)" = 0 ] && ran_case || fail "a hung tier1 did not fail: '$last'"
LUNG_GATE_TIER1="$T/no-such-tier1" run hang; [ "$rc" = 1 ] && [[ "$last" == "VERDICT: FAIL: tier1"* ]] && ran_case || fail "a missing tier1 did not fail: '$last'"
# 4. the judge: a FAIL, no verdict line, a PASS that is not the last verdict, a failing judge process: all fail; PASS then trailing text after the line is fine
branch judged; echo j >> docs/a.md; sha=$(commit judged)
for says in 'nope\nVERDICT: FAIL: not met' 'no verdict here' 'VERDICT: PASS\nVERDICT: FAIL: changed my mind' 'VERDICT: PASS but not really'; do
  SAYS=$says run judged; [ "$rc" = 1 ] && [[ "$last" == "VERDICT: FAIL: judge: "* ]] && ran_case || fail "judge said '$says' and the gate gave rc=$rc '$last'"
done
LUNG_GATE_JUDGE="false" run judged; [ "$rc" = 1 ] && [[ "$last" == "VERDICT: FAIL: judge: "* ]] && ran_case || fail "a failing judge process did not fail: '$last'"
SAYS='VERDICT: FAIL: x\nVERDICT: PASS  ' run judged; [ "$rc" = 0 ] && [ "$last" = "VERDICT: PASS $sha" ] && ran_case || fail "the last verdict line PASS was refused: '$last'"
# 5. a missing ref, a missing repo and a missing base fail (never pass)
run no-such-branch; [ "$rc" = 1 ] && [[ "$last" == "VERDICT: FAIL: no such ref"* ]] && ran_case || fail "a missing ref did not fail: '$last'"
rc=0; "$gate" "$T/nowhere" main "x" >"$T/out" 2>&1 || rc=$?; [ "$rc" = 1 ] && [[ "$(tail -n 1 "$T/out")" == "VERDICT: FAIL"* ]] && ran_case || fail "a missing repo did not fail"
LUNG_GATE_BASE=origin/nope run judged; [ "$rc" = 1 ] && [[ "$last" == "VERDICT: FAIL: no base"* ]] && [ "$(ncalls tier1)" = 0 ] && ran_case || fail "a missing base did not fail: '$last'"
# 6. the callers run the gate first (a delivered ref or a task branch is never judged by the model alone)
grep -q 'exec scripts/validate_gate' "$root/scripts/validate_repo" && grep -q 'exec scripts/validate_gate' "$root/scripts/validate" && ran_case || fail "scripts/validate and scripts/validate_repo must call scripts/validate_gate first"
ran_done test_validate_gate
echo "validate_gate: protected / red tier1 / hung tier1 / judge FAIL / missing ref each fail, a clean green judged change passes with its sha: ok"
