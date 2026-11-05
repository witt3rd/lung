#!/usr/bin/env bash
# Tier 1: scripts/git-hermetic.sh. (1) the CI failure, reproduced: pushing HEAD of a SHALLOW clone to a local bare repo is refused; git_snapshot_repo works from the same
# shallow clone and carries the same tree. (2) hermetic: against a hostile ambient config (default branch trunk, signing on, a hooksPath whose hook fails, an
# enclosing GIT_DIR), a scratch repo still gets branch main, a commit, and no hook runs; with and without any ambient identity. (3) the lint's negative self-test lives in
# scripts/lint-git-hermetic.sh.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
here=$(pwd)
fail() { echo "tier1: git-hermetic: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
# --- (1) a shallow source: two commits, cloned with --depth 1 (what actions/checkout does by default) ---
. "$here/scripts/git-hermetic.sh"
(git init -q "$T/full" && git -C "$T/full" commit -q --allow-empty -m one && echo x > "$T/full/f" && git -C "$T/full" add f && git -C "$T/full" commit -q -m two
 git clone -q --depth 1 "file://$T/full" "$T/shallow"
 [ "$(git -C "$T/shallow" rev-parse --is-shallow-repository)" = true ] && ran_case || fail "the fixture is not shallow"
 git init -q --bare "$T/old.git"
 if out=$(git -C "$T/shallow" push "$T/old.git" HEAD:refs/heads/main 2>&1); then fail "a push from a shallow clone worked: the regression is not reproduced (git changed? then drop git_snapshot_repo)"; fi
 grep -q 'shallow update not allowed' <<<"$out" && ran_case || fail "the shallow push failed for another reason: $out"
 (cd "$T/shallow" && git_snapshot_repo HEAD "$T/snap.git") && ran_case || fail "git_snapshot_repo failed from a shallow clone"
 [ "$(git -C "$T/snap.git" rev-parse 'main^{tree}')" = "$(git -C "$T/shallow" rev-parse 'HEAD^{tree}')" ] && ran_case || fail "the snapshot's tree is not HEAD's"
 [ "$(git -C "$T/snap.git" rev-list --count main)" = 1 ] && ran_case || fail "the snapshot is not one root commit"
 git clone -q "$T/snap.git" "$T/c" && [ "$(git -C "$T/c" branch --show-current)" = main ] && ran_case || fail "a clone of the snapshot is not on main"
) || exit 1
# --- (2) hostile ambient config, then a clean one with no identity at all ---
mkdir -p "$T/home/hooks"
printf '#!/bin/sh\necho hook ran > "%s/hook.ran"; exit 1\n' "$T" > "$T/home/hooks/pre-commit"; chmod +x "$T/home/hooks/pre-commit"
printf '[init]\n\tdefaultBranch = trunk\n[commit]\n\tgpgsign = true\n[core]\n\thooksPath = %s/home/hooks\n[user]\n\tuseConfigOnly = true\n' "$T" > "$T/home/.gitconfig"
probe='. scripts/git-hermetic.sh; r=$TMP/r; git init -q "$r" && git -C "$r" commit -q --allow-empty -m x && [ "$(git -C "$r" branch --show-current)" = main ] && git clone -q "$r" "$r.clone" && git -C "$r.clone" commit -q --allow-empty -m y'   # git-hermetic-ok: the probe sources it itself, in a child shell with a hostile environment
for ambient in hostile bare; do
  mkdir -p "$T/$ambient.tmp"
  if [ "$ambient" = hostile ]; then h=$T/home; else h=$T/bare-home; mkdir -p "$h"; fi
  env -i PATH="$PATH" HOME="$h" TMP="$T/$ambient.tmp" GIT_DIR=/nonexistent GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0="$T/home/hooks" \
    bash -c "$probe" && ran_case || fail "a scratch repo could not be made and committed in under the $ambient ambient config"
done
[ ! -e "$T/hook.ran" ] && ran_case || fail "an ambient hook ran in a scratch repo"
ran_done test_git_hermetic
echo "git-hermetic: ok"
