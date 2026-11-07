#!/usr/bin/env bash
# Tier 1: scripts/verify-committed: a fast check that reads HEAD (a LAND_GATES_CMD) sees UNCOMMITTED edits (changed, new and deleted files), writes nothing into the repository (read-only .git), cleans up, and keeps its exit.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
fail() { echo "tier1: verify-committed: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'chmod -R u+w "$T" 2>/dev/null; rm -rf "$T"' EXIT; export TMPDIR=$T/tmp; mkdir -p "$TMPDIR"
R=$T/r; git init -q -b main "$R"; printf 'one\n' > "$R/a.txt"; printf 'gone\n' > "$R/b.txt"; printf 'node_modules/\n' > "$R/.gitignore"; mkdir -p "$R/node_modules"; echo ignored > "$R/node_modules/i"
git -C "$R" add -A; git -C "$R" commit -qm base; base=$(git -C "$R" rev-parse HEAD)
V=$(pwd)/scripts/verify-committed
# the check reads HEAD: what it classifies is merge-base..HEAD
check='echo "changed: $(git diff --name-only $LAND_BASE_REF HEAD | tr "\n" " ")"; echo "top=$LAND_TOP"; [ -e node_modules ] && echo has-nm || echo no-nm; test "$(git rev-parse HEAD)" != "$LAND_BASE_REF"'
out=$(cd "$R" && "$V" "$base" "$check") || fail "the check did not pass on an empty change: $out"
[[ $out == *"changed: "$'\n'* ]] && ran_case || fail "an empty change was not empty: $out"
printf 'two\n' > "$R/a.txt"; printf 'new\n' > "$R/c.txt"; rm "$R/b.txt"; mkdir -p "$R/d"; printf 'deep\n' > "$R/d/e.txt"
out=$(cd "$R" && "$V" "$base" "$check") || fail "the check failed on an edited tree: $out"
[[ $out == *"changed: a.txt b.txt c.txt d/e.txt "* ]] && [[ $out == *"top=$R"* ]] && ran_case || fail "the check did not see the uncommitted edits: $out"
[[ $out == *no-nm* ]] && ran_case || fail "an ignored directory was copied: $out"
# nothing written into the repository: its .git read-only changes nothing; the scratch is gone
chmod -R a-w "$R/.git"; (cd "$R" && "$V" "$base" true) || fail "a read-only .git broke it"; chmod -R u+w "$R/.git"
[ "$(git -C "$R" status --porcelain | wc -l)" = 4 ] && [ "$(git -C "$R" rev-parse HEAD)" = "$base" ] && ran_case || fail "the repository was changed"
[ -z "$(ls "$TMPDIR")" ] && ran_case || fail "the scratch clone was left: $(ls "$TMPDIR")"
rc=0; (cd "$R" && "$V" "$base" 'exit 7') >/dev/null 2>&1 || rc=$?; [ "$rc" = 7 ] && ran_case || fail "the check's exit was lost ($rc)"
ran_done test_verify_committed
echo "tier1: verify-committed: a HEAD-reading check judges the uncommitted tree, writes nothing, cleans up: ok"
