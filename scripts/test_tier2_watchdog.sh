#!/usr/bin/env bash
# Tier 1: scripts/tier2-watchdog.sh reverts the commit whose Tier 2 failed (not main's tip), merges the revert PR with --match-head-commit, opens ONE issue
# "fix: <sha12>", writes no halt ref, and is idempotent. A revert that conflicts, a commit that is itself a revert, and a refused merge leave the issue and exit 1
# (local bare remote, gh shim; no CI).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
wd=$(pwd)/scripts/tier2-watchdog.sh; rv=$(pwd)/scripts/tier2-revert.sh
fail() { echo "tier1: tier2-watchdog: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/remote.git"
git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
cat > "$T/gh" <<SH
#!/bin/bash
echo "\$@" >> $T/gh.calls
g() { git --git-dir=$T/remote.git "\$@"; }
case "\$1 \$2" in
  "pr create") echo https://example.test/pull/7;;
  "pr list") b=; for a in "\$@"; do [ "\$p" = --head ] && b=\$a; p=\$a; done; g rev-parse -q --verify "refs/heads/\$b" >/dev/null && echo 7 || true;;
  "pr merge") [ -z "\${REFUSE:-}" ] || { echo "merge refused" >&2; exit 1; }; for a in "\$@"; do [ "\$p" = --match-head-commit ] && sha=\$a; p=\$a; done
     g merge-base --is-ancestor main "\$sha" || { echo "not up to date" >&2; exit 1; }; g update-ref refs/heads/main "\$sha";;
  "issue list") cat $T/issues 2>/dev/null || true;;
  "issue create") t=; for a in "\$@"; do [ "\$p" = --title ] && t=\$a; p=\$a; done; echo "\$t" >> $T/issues;;
esac
SH
chmod +x "$T/gh"; export GH="$T/gh"; unset TIER2_HALT TIER2_CMD
commit() { git add -A; git commit -qm "$1"; git rev-parse HEAD; }
echo 1 > f; c1=$(commit good); echo bad > BAD; c2=$(commit "feat: bad change"); echo 2 > g; c3=$(commit "feat: later"); git push -q origin HEAD:main
run() { "$wd" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
mainfile() { git --git-dir="$T/remote.git" cat-file -e "main:$1" 2>/dev/null; }
issues() { [ -e "$T/issues" ] && wc -l < "$T/issues" || echo 0; }
# the failing commit c2 is not main's tip (c3 is later): c2 is reverted, c3 survives, one issue, no halt
run "$c2" https://example.test/run/1; [ "$rc" = 0 ] && grep -q "PR #7 merged" "$T/out" || fail "revert not landed: rc=$rc $(cat "$T/out")"
! mainfile BAD && mainfile g && mainfile f || fail "main is not c2 reverted with c3 kept"
grep -qxF "fix: ${c2:0:12}" "$T/issues" && [ "$(issues)" = 1 ] || fail "no issue named fix: <sha>"
grep -q -- "--match-head-commit" "$T/gh.calls" || fail "the merge did not pin the head"
"$rv" --halted >/dev/null || fail "the watchdog halted merging (Tier 2 is not a gate)"
# a re-run: no second issue, no second revert PR
n=$(grep -c 'pr create' "$T/gh.calls"); run "$c2"; [ "$rc" = 0 ] && [ "$(issues)" = 1 ] && [ "$(grep -c 'pr create' "$T/gh.calls")" = "$n" ] || fail "a re-run was not idempotent: $(cat "$T/out")"
# a commit that is itself a revert is not reverted again; the issue is opened, exit 1
git fetch -q origin; git checkout -q --detach origin/main; echo 3 > h; c4=$(commit "revert: tier2 fails on abc"); git push -q origin HEAD:main
run "$c4"; [ "$rc" = 1 ] && grep -q "itself a revert" "$T/out" && grep -qxF "fix: ${c4:0:12}" "$T/issues" && mainfile h || fail "a revert was reverted again: $(cat "$T/out")"
# a revert that conflicts with later work: issue, exit 1, nothing merged
echo 4 > BAD2; c5=$(commit "feat: bad2"); echo changed > BAD2; c6=$(commit "feat: edit bad2"); git push -q origin HEAD:main
n=$(grep -c 'pr merge' "$T/gh.calls"); run "$c5"; [ "$rc" = 1 ] && grep -q "could not be made" "$T/out" && grep -qxF "fix: ${c5:0:12}" "$T/issues" && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ] || fail "a conflicting revert: $(cat "$T/out")"
# a refused merge (the token may not push to main): the revert PR stays open, the issue says how to land it, exit 1
echo 5 > BAD3; c7=$(commit "feat: bad3"); git push -q origin HEAD:main
REFUSE=1 run "$c7"; [ "$rc" = 1 ] && grep -q "scripts/land 7" "$T/out" && mainfile BAD3 && grep -qxF "fix: ${c7:0:12}" "$T/issues" || fail "a refused merge: $(cat "$T/out")"
run deadbeef; [ "$rc" = 2 ] || fail "an unknown sha was accepted"
echo "tier2-watchdog: the failing commit (not the tip) is reverted and the revert PR merged pinned to its head; one issue 'fix: <sha>'; no halt; re-run idempotent; a revert, a conflict and a refused merge leave the issue and exit 1: ok"
