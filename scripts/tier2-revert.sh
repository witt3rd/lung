#!/usr/bin/env bash
# Tier 2 on a commit of main; if (and only if) it is STILL the cause, open a revert PR. AGENTS.md says a Tier 2 failure on main means revert, then fix in a worktree;
# .config/wt.toml only runs tier2 and reports. This is the step in between. The CI `watchdog` job runs it (via scripts/tier2-watchdog.sh) when Tier 2 fails on a push to main.
#   scripts/tier2-revert.sh [--dry-run] [--failed] [--step S] [--good G] <sha>
#   scripts/tier2-revert.sh --halted | --clear     exit 1 if halted (prints the sha) / delete the halt ref
#   scripts/tier2-revert.sh --frozen               exit 1 if main is FROZEN (prints why); markers that no longer apply are cleared first
#   scripts/tier2-revert.sh --freeze <sha> | --thaw [<green-sha>]   set a freeze marker / clear the markers a green commit covers (all, without a sha)
# Exit: 0 tier2 passes on <sha>, or the culprit is already reverted or its revert branch is already pushed (no PR), or the PR was opened / a dry run;
#       1 the step fails and the revert could not be proposed (conflict, push or gh failed); 2 bad input; 3 halted, not judged; 7 the culprit is itself a revert or carries `Watchdog-Skip:`: never reverted; 6 Tier 2 cannot be re-run here (no toolchain): not judged, nothing reverted;
#       4 NOT the cause any more: the failing step passes on main's tip (fixed by a later commit): nothing is reverted (stdout: `fixed-by <tip sha>`).
# Decision, in order: (1) the step that failed (--step, default the whole of Tier 2) is run on <sha> unless --failed says it is already known to fail there;
# (2) it is run on main's tip (a scratch worktree of origin/main): passes => exit 4, no revert; (3) it fails there, so the first bad commit is found: with --good
# <last green main> the first-parent commits in (good, sha] are bisected with the step, otherwise <sha> is the candidate; (4) THAT commit (stdout:
# `culprit <sha>`; the commit that broke main, not main's tip and not a later victim) is reverted on revert/tier2-<sha12> and a PR is opened.
# Never pushes to main: the revert goes to its own branch (non-forced) and a PR targets main. --dry-run runs the checks and prepares the revert in the scratch
# worktree but pushes nothing and calls no gh. Idempotent: a culprit already reverted on main or whose revert branch exists on the remote is reused, never proposed twice.
# FREEZE: a failing step that is still the cause freezes landing: the file <git-common-dir>/lung-tier2-freeze (the marker scripts/land already honours; one sha per line, written here) and, for CI, an open issue
# labelled `tier2-freeze` titled `fix: <sha12>` (made by scripts/tier2-watchdog.sh: a runner's file is invisible to a lander). scripts/land (red_check) refuses every PR that is not
# the fix (or the revert) while `--frozen` fails. A marker is cleared by itself when a commit reverting its sha is on main, or when the latest completed push run on
# main is green and contains the sha (the fix landed and Tier 2 passed); `--thaw <green-sha>` is the same for a named green commit (the CI thaw job), `--thaw` alone clears all.
# Halting is separate and opt-in: with TIER2_HALT=1 a failure also pushes the ref $remote/halt/tier2; whatever merges may check `--halted` (exit 1 = halted), `--clear` deletes it.
# Runs are serial (a lock in the git dir; a later run waits), each judges one merge commit, and while halted a later commit is not judged (exit 3). Only --dry-run ignores the halt.
#   TIER2_PREFLIGHT (default: mise exec -- lean --version; only checked when TIER2_CMD is unset)  TIER2_CMD (default: mise exec -- scripts/tier2.sh, with TIER2_STEP set to the step: it runs `--only $TIER2_STEP` when set; run in a scratch worktree)  GH (default: gh)  REMOTE (default: origin)  BASE (default: main)
export LC_ALL=C   # collation and order are the locale's unless pinned (scripts/lint-determinism.sh)
set -euo pipefail
remote=${REMOTE:-origin}; base=${BASE:-main}; gh=${GH:-gh}; halt=refs/heads/halt/tier2
tier2=${TIER2_CMD:-'mise exec -- scripts/tier2.sh ${TIER2_STEP:+--only "$TIER2_STEP"}'}
top=$(git rev-parse --show-toplevel)
common=$(git -C "$top" rev-parse --path-format=absolute --git-common-dir); freezefile=$common/lung-tier2-freeze; label=tier2-freeze
halted_by() { git -C "$top" ls-remote --heads "$remote" "$halt" | cut -f1; }
gh_() { (cd "$top" && "$gh" "$@"); }

# --- freeze markers: "<src>\t<sha>" lines; src is `file` or an issue number
markers() {
  [ ! -s "$freezefile" ] || sed 's/[[:space:]]//g; /^$/d; s/^/file\t/' "$freezefile"
  gh_ issue list --label "$label" --state open --json number,title --jq '.[]|[.number,(.title|sub("^fix: ";""))]|@tsv'
}
# covered <sha> <green>: the sha is reverted on base, or contained in the green commit (empty green: no)
covered() {
  local f; f=$(git -C "$top" rev-parse --verify --quiet "$1^{commit}") || return 1
  [ -z "$(git -C "$top" log -1 --format=%H --grep="This reverts commit $f" "$remote/$base")" ] || return 0
  [ -n "${2:-}" ] && git -C "$top" merge-base --is-ancestor "$f" "$2"
}
drop_marker() {  # <src> <sha> <why>
  if [ "$1" = file ]; then grep -v "^${2:0:12}" "$freezefile" > "$freezefile.n" || true; if [ -s "$freezefile.n" ]; then mv "$freezefile.n" "$freezefile"; else rm -f "$freezefile" "$freezefile.n"; fi
  else gh_ issue edit "$1" --remove-label "$label" >/dev/null 2>&1 || true
    gh_ issue comment "$1" --body "Freeze lifted: $3. (The issue stays open until the cause is fixed and re-landed.)" >/dev/null 2>&1 || true; fi
}
sweep() {  # <green|""> <mode>; prints the still-frozen markers; mode all: also clear what is not covered
  local src sha list
  list=$(markers) || { echo "tier2-revert: cannot read the freeze markers (gh issue list failed): treating main as frozen" >&2; return 2; }
  while IFS=$'\t' read -r src sha; do
    [ -n "$src" ] || continue
    if [ "$2" = all ] || covered "$sha" "$1"; then drop_marker "$src" "$sha" "${sha:0:12} is reverted on $base or Tier 2 is green on it"; else printf '%s\t%s\n' "$src" "${sha:0:12}"; fi
  done <<<"$list"
  return 0
}
case "${1:-}" in
  --halted) h=$(halted_by); [ -z "$h" ] || { echo "tier2-revert: HALTED by ${h:0:12}: merging stops until $remote/halt/tier2 is cleared (scripts/tier2-revert.sh --clear)"; exit 1; }; exit 0;;
  --clear) git -C "$top" push -q "$remote" ":$halt" 2>/dev/null || true; echo "tier2-revert: halt cleared"; exit 0;;
  --freeze) f=$(git -C "$top" rev-parse --verify --quiet "${2:?usage: --freeze <sha>}^{commit}") || { echo "tier2-revert: no such commit $2" >&2; exit 2; }
    grep -q "^$f" "$freezefile" 2>/dev/null || echo "$f" >> "$freezefile"; echo "tier2-revert: FROZEN by ${f:0:12}"; exit 0;;
  --thaw) git -C "$top" fetch -q "$remote" "$base" 2>/dev/null || true
    if [ -n "${2:-}" ]; then g=$(git -C "$top" rev-parse --verify --quiet "$2^{commit}") || { echo "tier2-revert: no such commit $2" >&2; exit 2; }; sweep "$g" some >/dev/null || true
    else sweep "" all >/dev/null || true; fi
    echo "tier2-revert: thawed"; exit 0;;
  --frozen)
    git -C "$top" fetch -q "$remote" "$base" 2>/dev/null || true
    green=$(gh_ run list --branch "$base" --event push --status completed --limit 1 --json conclusion,headSha --jq '.[0]|select(.!=null and .conclusion=="success")|.headSha' 2>/dev/null) || green=
    rc=0; left=$(sweep "$green" some) || rc=$?
    [ "$rc" = 0 ] || { echo "tier2-revert: FROZEN: the markers could not be read"; exit 1; }
    [ -z "$left" ] || { echo "tier2-revert: FROZEN by $(cut -f2 <<<"$left" | sort -u | paste -sd' ') (Tier 2 failed on $base): only the fix or the revert lands until a commit reverting it is on $base or Tier 2 is green there (scripts/tier2-revert.sh --thaw clears by hand)"; exit 1; }
    exit 0;;
esac

dry=0; failed=0; step=; good=
while :; do case "${1:-}" in
  --dry-run) dry=1; shift;; --failed) failed=1; shift;; --step) step=${2:-}; shift 2;; --good) good=${2:-}; shift 2;; *) break;;
esac; done
sha=${1:?usage: tier2-revert.sh [--halted | --clear | --frozen | --freeze <sha> | --thaw [<sha>] | [--dry-run] [--failed] [--step S] [--good G] <sha>]}
exec 9>"$common/tier2-revert.lock"; flock 9     # one run at a time: overlapping runs hide which merge broke main
git -C "$top" fetch -q "$remote" "$base"
full=$(git -C "$top" rev-parse --verify --quiet "$sha^{commit}") || { echo "tier2-revert: no such commit $sha" >&2; exit 2; }
git -C "$top" merge-base --is-ancestor "$full" "$remote/$base" || { echo "tier2-revert: $full is not on $remote/$base" >&2; exit 2; }
tip=$(git -C "$top" rev-parse "$remote/$base")
short=${full:0:12}; branch=revert/tier2-$short
h=$(halted_by); if [ "$dry" = 0 ] && [ -n "$h" ] && [ "$h" != "$full" ]; then echo "tier2-revert: halted by ${h:0:12}: $short is not judged until the halt is cleared" >&2; exit 3; fi
proposed() {  # <full>: already handled? (reverted on base, or its revert branch is on the remote)
  local c=$1 b=revert/tier2-${1:0:12}
  if [ -n "$(git -C "$top" log -1 --format=%H --grep="This reverts commit $c" "$remote/$base")" ]; then echo "tier2-revert: ${c:0:12} is already reverted on $base"; return 0; fi
  if git -C "$top" ls-remote --exit-code --heads "$remote" "$b" >/dev/null 2>&1; then echo "tier2-revert: $b already exists on $remote: a revert of ${c:0:12} is already proposed"; return 0; fi
  return 1
}
if proposed "$full"; then echo "culprit $full"; exit 0; fi
T=$(mktemp -d); made=0; culprit=$full
cleanup() { for w in check revert; do git -C "$top" worktree remove --force "$T/$w" 2>/dev/null || true; done; [ "$made" = 1 ] && git -C "$top" branch -D "revert/tier2-${culprit:0:12}" >/dev/null 2>&1; rm -rf "$T"; }
trap cleanup EXIT     # the local revert branch is only a vehicle: the remote branch (non-dry run) is what the PR uses
# cannot re-run Tier 2 here (no toolchain: a runner that only checked out the repo): NOT judged, never reverted blind (exit 6)
if [ -z "${TIER2_CMD:-}" ] && ! (cd "$top" && bash -c "${TIER2_PREFLIGHT:-mise exec -- lean --version}") >/dev/null 2>&1; then echo "tier2-revert: cannot re-run Tier 2 here (no Lean toolchain): $short is not judged, nothing is reverted" >&2; exit 6; fi
git -C "$top" worktree add -q --detach "$T/check" "$tip"
[ -d "$top/.lake" ] && cp -a --reflink=auto "$top/.lake" "$T/check/.lake"     # a warm build cache, as `wt step copy-ignored` does
# bad <commit>: does the failing step fail there? (one scratch worktree, moved between commits; the build cache stays)
bad() {
  git -C "$T/check" checkout -q --detach "$1" && git -C "$T/check" reset -q --hard && git -C "$T/check" clean -fdq
  if (cd "$T/check" && TIER2_STEP=$step bash -c "$tier2") >&2; then return 1; else return 0; fi
}
if [ "$failed" = 0 ]; then
  if ! bad "$full"; then echo "tier2-revert: tier2${step:+ ($step)} passes on $short: nothing to revert"; exit 0; fi
  echo "tier2-revert: tier2${step:+ ($step)} FAILS on $short"
fi
if [ "$tip" != "$full" ]; then
  if ! bad "$tip"; then echo "tier2-revert: tier2${step:+ ($step)} passes on $base's tip ${tip:0:12}: $short is not the cause at HEAD (fixed by a later commit): nothing to revert"; echo "fixed-by $tip"; exit 4; fi
  echo "tier2-revert: tier2${step:+ ($step)} still FAILS on $base's tip ${tip:0:12}"
fi
# the first bad commit: bisect (good, full] along the first parent; the step is assumed to fail from the culprit on
cands=("$full")
if [ -n "$good" ]; then
  gfull=$(git -C "$top" rev-parse --verify --quiet "$good^{commit}") || gfull=
  if [ -n "$gfull" ] && [ "$gfull" != "$full" ] && git -C "$top" merge-base --is-ancestor "$gfull" "$full"; then mapfile -t cands < <(git -C "$top" rev-list --first-parent --reverse "$gfull..$full"); fi
fi
lo=0; hi=$(( ${#cands[@]} - 1 ))
while [ "$lo" -lt "$hi" ]; do mid=$(( (lo + hi) / 2 )); if bad "${cands[$mid]}"; then hi=$mid; else lo=$(( mid + 1 )); fi; done
culprit=${cands[$lo]}; cshort=${culprit:0:12}; branch=revert/tier2-$cshort
if [ "$culprit" != "$full" ]; then echo "tier2-revert: bisected ${#cands[@]} commits: the first bad commit is $cshort, not $short"; fi
echo "culprit $culprit"
# never revert a commit that is itself a revert (that would re-apply the change) or that carries a `Watchdog-Skip:` trailer in its message (exit 7: a person decides)
cmsg=$(git -C "$top" log -1 --format=%B "$culprit")
if [[ "$cmsg" =~ ^[Rr]evert ]] || [[ "$cmsg" =~ (^|$'\n')Watchdog-Skip: ]]; then
  echo "tier2-revert: $cshort is itself a revert or carries Watchdog-Skip: not reverted: a person decides" >&2; exit 7
fi
[ "$dry" = 1 ] || [ "${TIER2_HALT:-}" != 1 ] || git -C "$top" push -q "$remote" "$culprit:$halt" || { echo "tier2-revert: could not write the halt ref" >&2; exit 1; }
[ "$dry" = 1 ] || { grep -q "^$culprit" "$freezefile" 2>/dev/null || echo "$culprit" >> "$freezefile"; echo "tier2-revert: FROZEN: only the fix or the revert of $cshort lands now"; }
if [ "$culprit" != "$full" ] && proposed "$culprit"; then exit 0; fi
git -C "$top" worktree add -q -b "$branch" "$T/revert" "$remote/$base"; made=1
parents=$(git -C "$top" rev-list --parents -n1 "$culprit" | wc -w); mflag=(); [ "$parents" -gt 2 ] && mflag=(-m 1)
if ! git -C "$T/revert" revert --no-edit "${mflag[@]}" "$culprit" >/dev/null 2>&1; then
  git -C "$T/revert" revert --abort 2>/dev/null || true; echo "tier2-revert: the revert of $cshort conflicts with later commits on $base: a person must revert it" >&2; exit 1
fi
title="revert: tier2 fails on $cshort ($(git -C "$top" log -1 --format=%s "$culprit"))"
body="Tier 2 (scripts/tier2.sh${step:+, step $step}) fails on main at $full${tip:+ (and on the tip of $base, ${tip:0:12})}; the first bad commit is $culprit. This reverts it (git revert), opened by scripts/tier2-revert.sh; fix the cause in a worktree and re-land. Touching the protected set (scripts/protected-paths.txt) still waits for the owner."
if [ "$dry" = 1 ]; then echo "tier2-revert: dry run: would push $branch ($(git -C "$T/revert" rev-parse --short HEAD)) to $remote and open a PR against $base: $title"; exit 0; fi
git -C "$T/revert" push -q "$remote" "$branch:refs/heads/$branch" || { echo "tier2-revert: push of $branch failed (does it already exist?)" >&2; exit 1; }
(cd "$T/revert" && "$gh" pr create --base "$base" --head "$branch" --title "$title" --body "$body") || { echo "tier2-revert: pushed $branch but the PR was not opened" >&2; exit 1; }
