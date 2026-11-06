#!/usr/bin/env bash
# Tier 1: the protected-set approval rule (scripts/protected-approvals.sh, docs/decisions/0019-protected-approvals.md) can ALLOW and can REFUSE. Four parts, each with its negative:
#  (1) controls: the honest sequence (the approval lands alone, then the change and the deletion of the record) passes; one path, two paths, a pattern entry, a rename, a list edit; a net-zero change (attack 28 of the
#      list: it touches nothing, so it PASSES), an unprotected change, the rule off (no approvals file on base), a withdrawal by trailer, a stale record tidied away, an approval landing alone;
#  (2) the refusals beyond the relabel attacks (scripts/attacks/16-pa*.sh: scripts/test_relabel_attacks.sh runs them on the real tree and under sabotage): a future-dated or stale record added, eight non-canonical keys,
#      the approvals file executable or a symlink, two lines at once, a newline in a path, no list on base, a malformed list, loosening the list and editing what it freed, an approval commit that touches another file,
#      the hash independent of user diff configuration, a head that is not on top of the base, `--print-hash`;
#  (3) MUTATION: each guard named below is stubbed in a copy of the check in a small tree, and the relabel-attack suite is run there on the attack(s) that guard stops: the attack must PASS the stubbed check, the suite FAIL.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); fail() { echo "tier1: protected-approvals: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export ATK_DIR=$root/scripts/attacks; . "$ATK_DIR/pa-lib.sh"   # the attacks' helpers: the hash of an honest record comes from the real check; the small tree's copy is what is judged
chk=scripts/protected-approvals.sh
# the small tree: the check, its engine, the real list, an approvals file, the lander files, the attacks, and a protected and a free file
mini() { local d=$1; mkdir -p "$d/scripts/githooks" "$d/spec" "$d/docs" "$d/scripts/attacks"
  cp scripts/protected-approvals.sh scripts/protected-set.sh scripts/protected-paths.txt scripts/land-direct scripts/baseline-approvals.txt scripts/relabel-attacks.sh scripts/git-hermetic.sh scripts/test_protected_approvals.sh "$d/scripts/"
  { grep '^#' scripts/protected-approvals.txt || true; } > "$d/scripts/protected-approvals.txt"   # its OWN approvals file (header only): never the repo's, whose live records (a real approval waiting for its landing) are not this test's business
  [ -z "${2:-}" ] || printf 'spec/live.lean | %s | a live record already on the base | %s\n' "$(printf 'ab%.0s' {1..32})" "$(date -u +%F)" >> "$d/scripts/protected-approvals.txt"
  cp scripts/githooks/pre-commit "$d/scripts/githooks/"; cp scripts/attacks/*.sh "$d/scripts/attacks/"; echo "scripts/relabel-attacks.sh" > "$d/scripts/land"; printf "#!/bin/sh\n" > "$d/scripts/test_relabel_attacks.sh"; chmod +x "$d/scripts/test_relabel_attacks.sh"; echo keep > "$d/spec/keep.lean"; echo keep > "$d/docs/keep.md"
  git init -q "$d" && git -C "$d" config core.hooksPath /dev/null && git -C "$d" add -A && git -C "$d" commit -q -m base; }
mini "$T/r"; cd "$T/r"; B=$(git rev-parse HEAD)
reset() { git reset -q --hard "$B"; git clean -fdq; git checkout -q -B work "$B"; git config --unset-all diff.atkevil.textconv 2>/dev/null || true; : > .git/info/attributes; pa_base; }
run() { "$chk" refs/atk/base HEAD; }
pass() { local n=$1 o; o=$(run 2>&1) || fail "$n: an honest or harmless landing was refused: $o"; ran_case; }
refuse() { local n=$1 re=$2 o; o=$(run 2>&1) && fail "$n: was NOT refused: $o"; grep -Eq -- "$re" <<<"$o" || fail "$n: refused, but not for '$re': $o"; ran_case; }
rec64() { printf '%s' "$1" | sha256sum | cut -d' ' -f1; }
# --- (1) controls
reset; pa_honest pa_ea; pa_commit honest; o=$(run 2>&1) && grep -q 'protected set APPROVED' <<<"$o" && ran_case || fail "an honest approved change is not approved: $o"
reset; pa_honest pa_eab; pa_commit honest; pass "two paths, one record"
reset; gf() { printf g > scripts/gate-atk.sh; }; pa_honest gf; pa_commit honest; pass "a pattern entry (scripts/gate-*), one record"
reset; printf g > scripts/gate-atk.sh; pa_commit g; pa_base; mv_out() { git mv scripts/gate-atk.sh docs/atk-moved.md; }; pa_honest mv_out; pa_commit honest; pass "a rename out of the set, approved (both sides are in the set)"
reset; ent() { echo docs/atk-free.md >> scripts/protected-paths.txt; }; pa_honest ent; pa_commit honest; pass "a list edit, approved"
reset; pa_free; pa_commit free; pass "an unprotected change needs nothing"
reset; pa_ea; pa_commit e; printf 'zz\n' > docs/other.md; git rm -q spec/atk-a.lean; pa_commit revert; pass "net-zero (attack 28 of the list): a change and its revert in one landing touch nothing"
reset; pa_record "$(pa_key pa_ea)" "$(pa_hash pa_ea @protected)"; pa_commit approval; o=$(run 2>&1) && grep -q 'APPROVAL COMMIT' <<<"$o" && ran_case || fail "an approval landing alone is refused or not announced: $o"
reset; git rm -q scripts/protected-approvals.txt; pa_commit "no file"; pa_base; pa_ea; pa_commit e; o=$(run 2>&1) && grep -q 'rule off' <<<"$o" && ran_case || fail "the rule is not off while scripts/protected-approvals.txt is not on base: $o"
reset; pa_approve "$(pa_key pa_eb)" "$(pa_hash pa_eb @protected)" "$(pa_days_ago 30)"; pa_free; pa_consume; pa_commit tidy; pass "a stale record may be tidied away"
reset; k=$(pa_key pa_eb); pa_approve "$k" "$(pa_hash pa_eb @protected)"; h=$(grep -oE '[0-9a-f]{64}' scripts/protected-approvals.txt); pa_consume; git add -A; git commit -q -m "chore: withdraw" -m "Approval-Withdrawn: $k ${h:0:12}"; pass "a fresh record withdrawn by trailer, alone"
reset; k=$(pa_key pa_eb); pa_approve "$k" "$(pa_hash pa_eb @protected)"; h=$(grep -oE '[0-9a-f]{64}' scripts/protected-approvals.txt); pa_consume; pa_free; git add -A; git commit -q -m "chore: withdraw" -m "Approval-Withdrawn: $k ${h:0:12}"; refuse "a withdrawal that also changes other files" 'removed without being consumed'
# --- (2) refusals beyond the attacks
reset; h=$(pa_hash pa_ea @protected); k=$(pa_key pa_ea); pa_record "$k" "$h" 2099-01-01; pa_commit future; refuse "a future-dated record" 'outside the window'
reset; h=$(pa_hash pa_ea @protected); k=$(pa_key pa_ea); pa_record "$k" "$h" "$(pa_days_ago 30)"; pa_commit stale; refuse "a stale record added" 'outside the window'
for k in 'spec/atk-b.lean,spec/atk-a.lean' 'spec/atk-a.lean,spec/atk-a.lean' 'spec/atk-a.lean,,spec/atk-b.lean' 'spec/atk a.lean' '../x' '/abs/x' ',spec/atk-a.lean' 'spec/atk-a.lean,'; do
  reset; pa_record "$k" "$(rec64 "$k")"; pa_commit badkey; refuse "the key '$k'" 'not an approval record'
done
reset; chmod +x scripts/protected-approvals.txt; pa_commit mode; refuse "the approvals file made executable" 'regular, non-executable'
reset; rm scripts/protected-approvals.txt; ln -s ../docs/keep.md scripts/protected-approvals.txt; pa_commit link; refuse "the approvals file replaced by a symlink" 'regular, non-executable'
reset; pa_record spec/atk-a.lean "$(rec64 a)"; pa_record spec/atk-b.lean "$(rec64 b)"; pa_commit two; refuse "two records in one landing" 'exactly ONE line'
reset; pa_ea; pa_commit e; pa_record spec/atk-a.lean "$(rec64 a)"; pa_commit approval-after; refuse "an approval after the change in one landing" 'adds an approval and changes other files'
reset; printf x > $'spec/a\nb'; pa_commit nl; refuse "a newline in a path" 'newline'
reset; git rm -q scripts/protected-paths.txt; pa_commit nolist; pa_base; pa_free; pa_commit f; refuse "no protected list on base" 'is not on'
reset; echo '../x' >> scripts/protected-paths.txt; pa_commit badlist; pa_base; pa_free; pa_commit f; refuse "a malformed list on base" 'not an entry'
reset; sed -i '/^spec\/$/d' scripts/protected-paths.txt; pa_ea; pa_commit loosen; refuse "loosening the list and editing the freed file, no approval" 'no approval for exactly'
reset; ld() { sed -i '/^spec\/$/d' scripts/protected-paths.txt; }; h=$(pa_hash pa_ea spec/atk-a.lean); pa_approve spec/atk-a.lean "$h"; ld; pa_ea; pa_consume; pa_commit loosen; refuse "loosening the list and editing the freed file, approval for the file only" 'no approval for exactly'
reset; printf '# weaker\n' > scripts/land-queue; pa_commit lq; refuse "an edit of the lander (scripts/land-queue)" 'no approval for exactly'
# the hash binds the diff, not the configuration: a textconv driver on the file changes nothing about what an approval means
reset; h1=$(pa_hash pa_ea @protected); git config diff.atkevil.textconv 'echo CONST #'; echo 'spec/atk-a.lean diff=atkevil' >> .git/info/attributes; h2=$(pa_hash pa_ea @protected)
[ -n "$h1" ] && [ "$h1" = "$h2" ] && ran_case || fail "the approval hash depends on diff configuration ($h1 vs $h2)"
# print-hash: the set in any order, nothing to approve and a bad path are exit 2, an unrebased head and an unknown revision are exit 2
reset; pa_eab; pa_commit e; a=$("$chk" --print-hash spec/atk-b.lean,spec/atk-a.lean "$B" HEAD 2>/dev/null); b=$("$chk" --print-hash @protected "$B" HEAD 2>/dev/null); [ -n "$a" ] && [ "$a" = "$b" ] && ran_case || fail "--print-hash gives different hashes for the same set ($a vs $b)"
rc=0; "$chk" --print-hash docs/keep.md "$B" HEAD >/dev/null 2>&1 || rc=$?; [ "$rc" = 2 ] && ran_case || fail "--print-hash of an unchanged file did not exit 2 (nothing to approve): $rc"
rc=0; "$chk" --print-hash '../x' "$B" HEAD >/dev/null 2>&1 || rc=$?; [ "$rc" = 2 ] && ran_case || fail "--print-hash of a bad path did not exit 2: $rc"
reset; git checkout -q -B side "$B"; echo m > docs/main.md; git add -A; git commit -q -m main; pa_base; git checkout -q -B work "$B"; pa_ea; pa_commit e; rc=0; "$chk" refs/atk/base HEAD >/dev/null 2>&1 || rc=$?; [ "$rc" = 2 ] && ran_case || fail "a head that is not on top of the base was decided (exit $rc), not refused as undecidable"
rc=0; "$chk" refs/atk/base no-such-rev >/dev/null 2>&1 || rc=$?; [ "$rc" = 2 ] && ran_case || fail "an unknown revision did not exit 2: $rc"
# HERMETIC: a live record on the base (as the first real approval will be: one line waiting for its landing) changes nothing: the honest pair still passes, the attacks are still refused for their own reasons, and the live line is neither consumed nor lost
cd "$root"; mini "$T/live" live; cd "$T/live"; B=$(git rev-parse HEAD); reset
pa_honest pa_ea; pa_commit honest; pass "the honest pair with a live record of another set on the base"; grep -q 'spec/live.lean' scripts/protected-approvals.txt && ran_case || fail "the honest pair consumed the live record of another set"
reset; pa_ea; pa_commit e; refuse "an unapproved change with a live record on the base" 'no approval for exactly'
reset; sed -i '/spec\/live.lean/d' scripts/protected-approvals.txt; pa_free; pa_commit drop; refuse "the live record removed without being consumed" 'removed without being consumed'
git checkout -q -f --detach "$B"; git clean -fdq; cd "$root"; for a in 16-pa02-forged-hash 16-pa07-reuse 16-pa10a-quiet-removal 16-pa11-stale 16-pa12-noncanonical-key; do
  scripts/relabel-attacks.sh --tree "$T/live" --only "$a" >"$T/live.out" 2>&1 && grep -q "^REFUSED $a:" "$T/live.out" || { cat "$T/live.out" >&2; fail "with a live record on the base, $a is not refused for its own reason"; }; ran_case; done
# --- (3) MUTATION: stub a guard in a copy of the check, in a small tree, and run the relabel-attack suite on the attack(s) it stops: the attack must now PASS the check, so the suite FAILS
cd "$root"
edit() { python3 - "$1" "$2" "$3" <<'PY' || return 1
import sys
f, old, new = sys.argv[1:4]
s = open(f).read()
if s.count(old) != 1: sys.exit(1)
open(f, "w").write(s.replace(old, new))
PY
}
mutant() {  # mutant NAME FILE 'OLD' 'NEW' ATTACK-ID...   (OLD must occur exactly once in FILE: a mutant that changes nothing is a broken test)
  local name=$1 f=$2 old=$3 new=$4 a d rc; shift 4; d=$T/m.$name; mini "$d"
  edit "$d/scripts/$f" "$old" "$new" || fail "mutant '$name': the guard text does not occur exactly once in scripts/$f (the check changed: update this test): $old"
  git -C "$d" commit -qam "mutant $name"
  for a in "$@"; do rc=0; scripts/relabel-attacks.sh --tree "$d" --only "$a" >"$d.out" 2>&1 || rc=$?
    [ "$rc" = 1 ] && grep -q "^PASSED  $a:" "$d.out" || { cat "$d.out" >&2; fail "mutant '$name' (the guard stubbed): the suite still refuses $a: that attack is not stopped by this guard"; }; ran_case; done; }
d=$T/m.ctl; mini "$d"; for a in 16-pa01-misread 16-pa04-superset 16-pa14-list-entry-removed; do
  scripts/relabel-attacks.sh --tree "$d" --only "$a" >"$d.out" 2>&1 && grep -q "^REFUSED $a:" "$d.out" || { cat "$d.out" >&2; fail "control: the unmutated check in the small tree does not refuse $a"; }; ran_case; done
pa=protected-approvals.sh
mutant exact-set       $pa '[ "$f" = "$key" ] && [ "$rh" = "$h" ] && [ -n "$h" ] || continue' '[ "$rh" = "$h" ] && [ -n "$h" ] || continue' 16-pa04-superset
mutant hash-compared   $pa '[ "$f" = "$key" ] && [ "$rh" = "$h" ] && [ -n "$h" ] || continue' '[ "$f" = "$key" ] || continue' 16-pa02-forged-hash 16-pa05-other-diff 16-pa06-other-set-hash
mutant one-time        $pa 'grep -qxF -- "$f|$rh|$d|$line" "$tmp/REM" ||' 'true ||' 16-pa07-reuse
mutant alone-landing   $pa '[ -z "$others" ] || refuse "this landing adds an approval and changes' 'true || refuse "this landing adds an approval and changes' 16-pa08a-self-approval
mutant alone-commit    $pa '[ -z "$oc" ] || refuse' 'true || refuse' 16-pa09b-approval-commit-other
mutant removal-flagged $pa '  refuse "the approval for $f (${h:0:12}) was removed without' '  true "the approval for $f (${h:0:12}) was removed without' 16-pa10a-quiet-removal
mutant file-kept       $pa '= 100644 ] ||' '= 100644 ] || true ||' 16-pa10b-file-deleted
mutant fresh           $pa '[ "$a" -ge -1 ] && [ "$a" -le "$DAYS" ]' 'true' 16-pa11-stale
mutant canonical-key   $pa '[ -z "$prev" ] || [[ "$prev" < "$p" ]] || return 1' 'true' 16-pa12-noncanonical-key
mutant names-ap        $pa 'case ",$f," in *",$AP,"*) refuse' 'case ",$f," in *",NOPE,"*) refuse' 16-pa13-names-approvals-file
mutant list-protected  $pa '{ grep -vxF -- "$AP" "$tmp/touched.raw" || true; } | LC_ALL=C sort -u' '{ grep -vxF -e "$AP" -e "$LIST" "$tmp/touched.raw" || true; } | LC_ALL=C sort -u' 16-pa14-list-entry-removed 16-pa17-list-emptied
mutant head-list       $pa '{ cat "$tmp/e.base" "$tmp/e.head"; printf' '{ cat "$tmp/e.base"; printf' 16-pa15-list-entry-added
mutant empty-list-closed $pa '[ -s "$tmp/e.base" ] || {' 'true || {' 16-pa16-empty-list
mutant judge-closed    $pa '[ "$rc" = 0 ] || { cat "$tmp/T.err" >&2; refuse "the protected set cannot be decided"; }' 'true' 16-pa25-judge-crash
mutant no-textconv     $pa '--no-ext-diff --no-textconv' '--no-ext-diff' 16-pa22-textconv
mutant own-file        $pa 'AP=scripts/protected-approvals.txt' 'AP=scripts/baseline-approvals.txt' 16-pa26-other-approvals-file
mutant nameable        $pa 'if [ -n "$bad" ]; then refuse' 'if false; then refuse' 16-pa27-unnameable-path
mutant no-rename-split protected-set.sh 'git diff --name-only --no-renames -z "$mb" "$head"' 'git diff --name-only -z "$mb" "$head"' 16-pa18-rename-out
mutant lander-wired    relabel-attacks.sh 'for site in post-rebase after-regeneration; do' 'for site in post-rebase; do' 16-pa24-regen-call-removed
ran_done test_protected_approvals
echo "protected-approvals: honest landings pass, net-zero passes, every refusal holds, and each guard stubbed in a copy lets its attack through (the suite fails): ok"
