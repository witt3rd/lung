#!/usr/bin/env bash
# Tier 1: scripts/deliver-pr can fail and can act. Local bare remote, recording gh shim (no network): without LUNG_PR_WRITE=1 nothing is pushed and gh is
# not called (the command is printed); with it exactly one branch is pushed, one `gh pr create --base main --head <branch>` is made with a body naming
# the Task-ID, the verdict line and the head sha, and `PR: <url>` is printed; main is untouched; main / a missing branch / a failing gh are refused.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
script=$(pwd)/scripts/deliver-pr
fail() { echo "tier1: deliver-pr: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
printf '#!/bin/sh\necho "$@" >> %s/gh.calls\n[ -z "$GH_FAIL" ] || exit 1\necho https://github.com/o/r/pull/7\n' "$T" > "$T/gh"; chmod +x "$T/gh"
export GH="$T/gh" GH_FAIL=
echo 1 > f; git add -A; git commit -qm base; git push -q origin HEAD:main
git checkout -q -b agent/t1; echo 2 > docs.md; git add -A; git commit -qm work; sha=$(git rev-parse HEAD); git checkout -q main
run() { "$script" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
remote_branches() { git ls-remote --heads origin 'agent/*' | wc -l; }
main_before=$(git ls-remote origin refs/heads/main)
export DELIVER_VERDICT="VERDICT: PASS $sha"
unset LUNG_PR_WRITE
run agent/t1 t1; [ "$rc" = 0 ] && [ "$(remote_branches)" = 0 ] && [ ! -e "$T/gh.calls" ] && ran_case || fail "off: pushed or called gh (rc=$rc): $(cat "$T/out")"
grep -q -- "gh pr create --base main --head agent/t1" "$T/out" && ran_case || fail "off: the command was not printed: $(cat "$T/out")"
export LUNG_PR_WRITE=1
run agent/t1 t1; [ "$rc" = 0 ] && ran_case || fail "on: failed (rc=$rc): $(cat "$T/out")"
grep -qx "PR: https://github.com/o/r/pull/7" "$T/out" && ran_case || fail "on: no 'PR: <url>' line: $(cat "$T/out")"
[ "$(remote_branches)" = 1 ] && [ "$(git ls-remote origin refs/heads/agent/t1 | cut -f1)" = "$sha" ] && ran_case || fail "on: the branch was not pushed once at the head sha"
[ "$(grep -c "^pr create" "$T/gh.calls")" = 1 ] && grep -q -- "pr create --base main --head agent/t1" "$T/gh.calls" && ran_case || fail "on: not exactly one create call: $(cat "$T/gh.calls")"
grep -q "specified share" "$T/gh.calls" && ran_case || fail "on: the body lacks the specified share: $(cat "$T/gh.calls")"
grep -q "^footprint: " "$T/gh.calls" && ran_case || fail "on: the body lacks the footprint line: $(cat "$T/gh.calls")"
grep -q "Task-ID: t1" "$T/gh.calls" && grep -q "VERDICT: PASS $sha" "$T/gh.calls" && grep -q "docs.md" "$T/gh.calls" && ran_case || fail "on: the body lacks Task-ID / verdict+sha / files: $(cat "$T/gh.calls")"
grep -q "^Agent-Run: ." "$T/gh.calls" && ! grep -qi "Agent-Run: none recorded" "$T/gh.calls" && ran_case || fail "on: no journal given, yet the body does not record the run (scripts/land refuses 'none recorded'): $(cat "$T/gh.calls")"
grep -q -- "--title work" "$T/gh.calls" && ran_case || fail "on: the title is not the commit subject (scripts/land needs a Conventional Commit title): $(cat "$T/gh.calls")"
[ "$(git ls-remote origin refs/heads/main)" = "$main_before" ] && ran_case || fail "main was touched"
rm "$T/gh.calls"; run main t1; [ "$rc" != 0 ] && [ ! -e "$T/gh.calls" ] && ran_case || fail "main was accepted as the branch"
run agent/nope t1; [ "$rc" != 0 ] && [ ! -e "$T/gh.calls" ] && ran_case || fail "a missing branch was accepted"
git push -q origin --delete agent/t1; GH_FAIL=1 run agent/t1 t1; [ "$rc" != 0 ] && ran_case || fail "a failing gh was reported as success"
ran_done test_deliver_pr
echo "deliver-pr: off: command printed, nothing pushed; on: one branch, one create call (Task-ID, verdict+sha, files), PR: <url>, main untouched; main / missing branch / failing gh refused: ok"
