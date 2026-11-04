#!/usr/bin/env bash
# Tier 2 on a commit of main; if (and only if) it fails, open a revert PR. AGENTS.md says a Tier 2 failure on main means revert, then fix in a worktree;
# .config/wt.toml only runs tier2 and reports. This is the step in between. The CI `watchdog` job runs it (via scripts/tier2-watchdog.sh) when Tier 2 fails on a push to main.
#   scripts/tier2-revert.sh --halted | --clear    exit 1 if halted (prints the sha) / delete the halt ref
#   scripts/tier2-revert.sh [--dry-run] <sha>      exit 0: tier2 passed, or the commit is already reverted or its revert branch already pushed: no PR; 0 also after opening the PR / in a dry run;
#                                                  exit 1: tier2 failed and the revert could not be proposed (conflict, push or gh failed); 2: bad input; 3: halted, not judged
# Never pushes to main: the revert goes to its own branch revert/tier2-<sha> (non-forced) and a PR targets main. --dry-run runs tier2 and prepares the
# revert in the scratch worktree but pushes nothing and calls no gh. Tier 2 and the PR command are overridable for the self-test:
# Tier 2 is NOT a gate for the next merge (scripts/land does not look at the halt); the CI watchdog (scripts/tier2-watchdog.sh) runs this with TIER2_CMD=false for the
# commit whose Tier 2 failed. Halting is therefore opt-in: with TIER2_HALT=1 a failure also HALTS merging: it pushes the ref $remote/halt/tier2 (the failing sha). Whatever merges to main must check `scripts/tier2-revert.sh --halted`
# (exit 1 = halted: do not merge) so a second merge cannot pile onto a broken main. Clear it, once the revert PR (or a fix) has landed and main is green:
# `scripts/tier2-revert.sh --clear`. Runs are serial (a lock in the git dir; a later run waits), each judges one merge commit, and while halted a later
# commit is not judged (exit 3: its failure would only be the broken commit underneath it). Only --dry-run ignores the halt.
#   TIER2_CMD (default: mise exec -- scripts/tier2.sh, run in the scratch worktree)  GH (default: gh)  REMOTE (default: origin)  BASE (default: main)
set -euo pipefail
remote=${REMOTE:-origin}; base=${BASE:-main}; gh=${GH:-gh}; tier2=${TIER2_CMD:-mise exec -- scripts/tier2.sh}; halt=refs/heads/halt/tier2
top=$(git rev-parse --show-toplevel)
halted_by() { git -C "$top" ls-remote --heads "$remote" "$halt" | cut -f1; }
case "${1:-}" in
  --halted) h=$(halted_by); [ -z "$h" ] || { echo "tier2-revert: HALTED by ${h:0:12}: merging stops until $remote/halt/tier2 is cleared (scripts/tier2-revert.sh --clear)"; exit 1; }; exit 0;;
  --clear) git -C "$top" push -q "$remote" ":$halt" 2>/dev/null || true; echo "tier2-revert: halt cleared"; exit 0;;
esac
dry=0; [ "${1:-}" = "--dry-run" ] && { dry=1; shift; }
sha=${1:?usage: tier2-revert.sh [--halted | --clear | [--dry-run] <sha>]}
exec 9>"$(git -C "$top" rev-parse --git-common-dir)/tier2-revert.lock"; flock 9     # one run at a time: overlapping runs hide which merge broke main
git -C "$top" fetch -q "$remote" "$base"
full=$(git -C "$top" rev-parse --verify --quiet "$sha^{commit}") || { echo "tier2-revert: no such commit $sha" >&2; exit 2; }
git -C "$top" merge-base --is-ancestor "$full" "$remote/$base" || { echo "tier2-revert: $full is not on $remote/$base" >&2; exit 2; }
short=${full:0:12}; branch=revert/tier2-$short
h=$(halted_by); if [ "$dry" = 0 ] && [ -n "$h" ] && [ "$h" != "$full" ]; then echo "tier2-revert: halted by ${h:0:12}: $short is not judged until the halt is cleared" >&2; exit 3; fi
if [ -n "$(git -C "$top" log -1 --format=%H --grep="This reverts commit $full" "$remote/$base")" ]; then echo "tier2-revert: $short is already reverted on $base"; exit 0; fi
if git -C "$top" ls-remote --exit-code --heads "$remote" "$branch" >/dev/null 2>&1; then echo "tier2-revert: $branch already exists on $remote: a revert of $short is already proposed"; exit 0; fi
T=$(mktemp -d); made=0
cleanup() { for w in check revert; do git -C "$top" worktree remove --force "$T/$w" 2>/dev/null || true; done; [ "$made" = 1 ] && git -C "$top" branch -D "$branch" >/dev/null 2>&1; rm -rf "$T"; }
trap cleanup EXIT     # the local revert branch is only a vehicle: the remote branch (non-dry run) is what the PR uses
git -C "$top" worktree add -q --detach "$T/check" "$full"
[ -d "$top/.lake" ] && cp -a --reflink=auto "$top/.lake" "$T/check/.lake"     # a warm build cache, as `wt step copy-ignored` does
if (cd "$T/check" && bash -c "$tier2"); then echo "tier2-revert: tier2 passes on $short: nothing to revert"; exit 0; fi
echo "tier2-revert: tier2 FAILS on $short"
[ "$dry" = 1 ] || [ "${TIER2_HALT:-}" != 1 ] || git -C "$top" push -q "$remote" "$full:$halt" || { echo "tier2-revert: could not write the halt ref" >&2; exit 1; }
git -C "$top" worktree add -q -b "$branch" "$T/revert" "$remote/$base"; made=1
parents=$(git -C "$top" rev-list --parents -n1 "$full" | wc -w); mflag=(); [ "$parents" -gt 2 ] && mflag=(-m 1)
if ! git -C "$T/revert" revert --no-edit "${mflag[@]}" "$full" >/dev/null 2>&1; then
  git -C "$T/revert" revert --abort 2>/dev/null || true; echo "tier2-revert: the revert of $short conflicts with later commits on $base: a person must revert it" >&2; exit 1
fi
title="revert: tier2 fails on $short ($(git -C "$top" log -1 --format=%s "$full"))"
body="Tier 2 (scripts/tier2.sh) fails on main at $full. This reverts it (git revert), opened by scripts/tier2-revert.sh; fix the cause in a worktree and re-land. Touching the protected set (scripts/protected-paths.txt) still waits for the owner."
if [ "$dry" = 1 ]; then echo "tier2-revert: dry run: would push $branch ($(git -C "$T/revert" rev-parse --short HEAD)) to $remote and open a PR against $base: $title"; exit 0; fi
git -C "$T/revert" push -q "$remote" "$branch:refs/heads/$branch" || { echo "tier2-revert: push of $branch failed (does it already exist?)" >&2; exit 1; }
(cd "$T/revert" && "$gh" pr create --base "$base" --head "$branch" --title "$title" --body "$body") || { echo "tier2-revert: pushed $branch but the PR was not opened" >&2; exit 1; }
