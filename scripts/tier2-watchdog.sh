#!/usr/bin/env bash
# The post-merge watchdog (trunk-based development 3.5: revert first, debug second). CI runs it only when Tier 2 FAILED on a push to main (.github/workflows/ci.yml).
#   scripts/tier2-watchdog.sh <sha> [run-url]     <sha> is the commit whose Tier 2 failed (the pushed merge commit, not necessarily main's tip)
# Reverts THAT commit (scripts/tier2-revert.sh, TIER2_CMD=false: it is already known to fail), lands the revert PR (squash, --match-head-commit) when the token allows,
# and opens an issue "fix: <sha12>" so an agent fixes it in a worktree. A revert that conflicts with later commits, a commit that is itself a revert (reverting it
# would re-apply the change), or a merge the token is refused leave the issue (and the PR, if any) for a person; the exit status is then 1 and the job is red.
# Idempotent: a re-run opens no second revert and no second issue. REMOTE, BASE, GH are overridable for the self-test.
set -euo pipefail
remote=${REMOTE:-origin}; base=${BASE:-main}; gh=${GH:-gh}; here=$(cd "$(dirname "$0")" && pwd)
top=$(git rev-parse --show-toplevel)
full=$(git -C "$top" rev-parse --verify --quiet "${1:?usage: tier2-watchdog.sh <sha> [run-url]}^{commit}") || { echo "tier2-watchdog: no such commit $1" >&2; exit 2; }
run_url=${2:-}; short=${full:0:12}; branch=revert/tier2-$short; subject=$(git -C "$top" log -1 --format=%s "$full"); rc=0
case $subject in
  [Rr]evert*) note="the failing commit is itself a revert: not reverted again (that would re-apply the change). A person decides."; rc=1;;
  *) if out=$(cd "$top" && TIER2_CMD=false "$here/tier2-revert.sh" "$full" 2>&1); then
       pr=$(cd "$top" && "$gh" pr list --head "$branch" --state open --json number --jq '.[0].number // empty')
       if [ -z "$pr" ]; then note="reverted already on $base (see git log)"
       else rsha=$(git -C "$top" ls-remote --heads "$remote" "refs/heads/$branch" | cut -f1)
         if (cd "$top" && "$gh" pr merge "$pr" --squash --match-head-commit "$rsha" --subject "revert: tier2 fails on $short ($subject)" --body "This reverts commit $full."); then note="reverted: PR #$pr merged"
         else note="revert PR #$pr is open but the merge was refused (token or checks): land it with scripts/land $pr"; rc=1; fi; fi
     else echo "$out" >&2; note="the revert could not be made (conflicts with later commits on $base?): a person must revert $short"; rc=1; fi;;
esac
echo "tier2-watchdog: $short: $note"
titles=$(cd "$top" && "$gh" issue list --state all --search "fix: $short in:title" --json title --jq '.[].title')
if ! grep -qxF "fix: $short" <<<"$titles"; then
  (cd "$top" && "$gh" issue create --title "fix: $short" --body "Tier 2 failed on main at $full ($subject).${run_url:+ Run: $run_url}

Watchdog: $note

Fix the cause in a worktree (reproduce with scripts/tier2.sh on that commit) and re-land with scripts/land. Revert first, debug second.")
fi
exit "$rc"
