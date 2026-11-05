#!/usr/bin/env bash
# Tier 1: scripts/baseline-monotone.py can fail. In a scratch repo with a local bare origin (main) and scratch copies of every ratchet baseline:
#  a hand-raised baseline FAILS (handler_mass 999999, a cgate alloc, a fbip fresh, ledger open, a new key, a new handler line, a fallen floor/proved/reuse, a deleted file,
#  an uncommitted edit); the same rise with its approval line ONLY in the PR FAILS (approval-before-use); with the approval already on main (exactly that file,
#  key, from, to, reason, date) it PASSES; an approval for another value does not; improvements pass; a shallow clone with no origin/main fetches the base and still
#  fails; no base at all fails closed (exit 2). And a hand-edited LOWER cgate baseline passes this gate (it is an improvement) but fails cgate.py itself.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); gate=$root/scripts/baseline-monotone.py
fail() { echo "tier1: baseline-monotone: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q --bare -b main "$T/o.git"; git clone -q "$T/o.git" "$T/w" 2>/dev/null; cd "$T/w"
git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null; mkdir scripts
printf '# c\nLung.CopilotNet 6\nmass 2602\nhandler_mass 124318\nhandler_mass_target 124318\nspecified_share 42943 169863\n' > scripts/closure-baseline.txt
printf '# g\nalloc_target 323\nLungSpec/Agent funcs=16 alloc=62 apply=1 panic=0 reuse=20 rc=297\nLungSpec/Chief funcs=18 alloc=90 apply=1 panic=0 reuse=25 rc=147\n' > scripts/cgate-baseline.txt
printf '# f\nfn_a fresh=1 reuse=2 wasted=1\nfn_b fresh=24 reuse=6 wasted=0\n' > scripts/fbip-baseline.txt
printf '# l\nproved 32\nopen 8\ntotal 74\n' > scripts/ledger-baseline.txt
printf '# h\nLung.Jnl journal lung-check(scripts/tier1.sh)\n' > scripts/closure-handlers.txt; printf '# r\nLung.Runtime\n' > scripts/closure-refined.txt
printf '# p\nlibA aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1111111111111111111111111111111111111111111111111111111111111111 LibA LibA/,lean-toolchain\n' > scripts/pinned-libs.lock
git add -A; git commit -qm base; git push -q origin HEAD:main; git fetch -q origin
cp "$gate" "$T/gate.py"
run() { python3 "$T/gate.py" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
pr() { git checkout -q -B pr origin/main; }          # a PR branch off main; edits go in the working tree
want() { run; [ "$rc" = "$1" ] && ran_case || fail "$2: expected exit $1, got $rc: $(cat "$T/out")"; }
bad() { want 1 "$1"; grep -q "${2:-no approval}" "$T/out" && ran_case || fail "$1: the reason is not named: $(cat "$T/out")"; git checkout -q -f pr; git reset -q --hard origin/main; git clean -fdq; }
good() { want 0 "$1"; git reset -q --hard origin/main; git clean -fdq; }
want 0 "an unchanged tree"
# 1. hand-raised baselines fail (committed or not)
pr; sed -i 's/^handler_mass 124318/handler_mass 999999/; s/^handler_mass_target 124318/handler_mass_target 999999/' scripts/closure-baseline.txt; bad "handler_mass 999999 (uncommitted)" "handler_mass: 124318 -> 999999"
sed -i 's/^handler_mass 124318/handler_mass 999999/' scripts/closure-baseline.txt; git commit -qam raise; want 1 "the same, committed"; git reset -q --hard origin/main
sed -i 's/alloc=62/alloc=63/' scripts/cgate-baseline.txt; bad "a cgate alloc rise" "LungSpec/Agent alloc: 62 -> 63"
sed -i 's/^alloc_target 323/alloc_target 324/' scripts/cgate-baseline.txt; bad "a raised alloc_target" "alloc_target: 323 -> 324"
sed -i 's/fresh=24/fresh=25/' scripts/fbip-baseline.txt; bad "a fbip fresh rise"
sed -i 's/reuse=6/reuse=5/' scripts/fbip-baseline.txt; bad "a fbip reuse fall"
sed -i 's/^open 8/open 9/' scripts/ledger-baseline.txt; bad "a ledger open rise"
sed -i 's/^proved 32/proved 31/' scripts/ledger-baseline.txt; bad "a ledger proved fall"
sed -i 's/^specified_share 42943 169863/specified_share 42943 169864/' scripts/closure-baseline.txt; bad "a fallen specified share floor" "specified_share: 42943/169863 -> 42943/169864"
echo 'Lung.NewModule 1' >> scripts/closure-baseline.txt; bad "a new key" "Lung.NewModule: - -> 1"
echo 'Lung.Fleet journal lung-check(scripts/tier1.sh)' >> scripts/closure-handlers.txt; bad "a new handler line"
echo 'Lung.Fleet' >> scripts/closure-refined.txt; bad "a new refined line"
git rm -q scripts/ledger-baseline.txt; bad "a deleted baseline" "deleted"
# 1b. the pinned-library lock (decision 0015): a new library, a changed rev or hash, a hand-edited path set is a rise that needs its approval on the base; a deleted lock fails
pl='libB bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 2222222222222222222222222222222222222222222222222222222222222222 LibB LibB/,lean-toolchain'
echo "$pl" >> scripts/pinned-libs.lock; bad "a new pinned library line" "pinned-libs.lock: libB"
sed -i 's/^libA a/libA c/' scripts/pinned-libs.lock; bad "a changed pinned rev" "pinned-libs.lock: libA c"
sed -i 's/^\(libA .* LibA\/\),lean-toolchain/\1/' scripts/pinned-libs.lock; bad "a narrowed pinned spec path set" "pinned-libs.lock: libA"
git rm -q scripts/pinned-libs.lock; bad "a deleted pinned lock" "deleted"
# 2. approval-before-use
approve() { printf '# approvals\n%s\n' "$1" > scripts/baseline-approvals.txt; }
line='closure-baseline.txt | handler_mass | 124318 | 999999 | re-base to the honest measure | 2026-11-04'
sed -i 's/^handler_mass 124318/handler_mass 999999/' scripts/closure-baseline.txt; approve "$line"; bad "a rise approved only in the PR (handler_mass)"
sed -i 's/^handler_mass 124318/handler_mass 999999/' scripts/closure-baseline.txt; approve "$line"; git add -A; git commit -qm "rise and approve itself"; want 1 "self-approval committed"; git reset -q --hard origin/main
echo "$pl" >> scripts/pinned-libs.lock; printf '# approvals\n%s\npinned-libs.lock | %s | + | + | adopt libB | 2026-11-05\n' "$line" "$(echo "$pl" | tr -s ' ')" > scripts/baseline-approvals.txt
bad "a pinned library line approved only in the PR (the lock and its approval in one change)"
echo "$pl" >> scripts/pinned-libs.lock; printf '# approvals\n%s\npinned-libs.lock | %s | + | + | adopt libB | 2026-11-05\n' "$line" "$(echo "$pl" | tr -s ' ')" > scripts/baseline-approvals.txt; git add -A; git commit -qm "lock and approval in one commit"; want 1 "a pin that approves itself, committed"; git reset -q --hard origin/main
approve "$line"; git add -A; git commit -qm "approval only"; git push -q origin HEAD:main; git fetch -q origin   # the approval lands on main first
pr; sed -i 's/^handler_mass 124318/handler_mass 999999/' scripts/closure-baseline.txt; good "an approved rise (approval at the merge-base)"
sed -i 's/^handler_mass 124318/handler_mass 1000000/' scripts/closure-baseline.txt; bad "a rise past the approved value" "124318 -> 1000000"
sed -i 's/^handler_mass 124318/handler_mass 999999/; s/^handler_mass_target 124318/handler_mass_target 999999/' scripts/closure-baseline.txt; bad "the approval covers one key, not the target" "handler_mass_target: 124318 -> 999999"
sed -i 's/^handler_mass 124318/handler_mass 999999/' scripts/closure-baseline.txt; sed -i 's/^\(.*\)handler_mass 999999/\1handler_mass 999999/' scripts/closure-baseline.txt; sed -i 's/ | 2026-11-04//' scripts/baseline-approvals.txt
git commit -qam "edit approval"; want 0 "a PR that edits the approval file does not lose the base's approval"; git reset -q --hard origin/main
pr; echo "$pl" >> scripts/pinned-libs.lock; bad "a pinned library line without an approval on the base" "pinned-libs.lock: libB"
printf '# approvals\n%s\npinned-libs.lock | %s | + | + | adopt libB | 2026-11-05\n' "$line" "$(echo "$pl" | tr -s ' ')" > scripts/baseline-approvals.txt; git add -A; git commit -qm "approve the pin"; git push -q origin HEAD:main; git fetch -q origin   # the pin's approval lands on main first
pr; echo "$pl" >> scripts/pinned-libs.lock; good "a pinned library line approved on the base"
echo "libB bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 3333333333333333333333333333333333333333333333333333333333333333 LibB LibB/,lean-toolchain" >> scripts/pinned-libs.lock; bad "a pin approved for another hash" "pinned-libs.lock: libB"
# 3. improvements pass
pr; sed -i 's/^handler_mass 124318/handler_mass 100000/; s/^handler_mass_target 124318/handler_mass_target 100000/; s/^mass 2602/mass 2000/; s/^specified_share 42943 169863/specified_share 50000 169863/' scripts/closure-baseline.txt
sed -i 's/alloc=62/alloc=40/; s/^alloc_target 323/alloc_target 300/' scripts/cgate-baseline.txt; sed -i 's/fresh=24/fresh=2/; s/reuse=6/reuse=9/' scripts/fbip-baseline.txt
sed -i 's/^proved 32/proved 40/; s/^open 8/open 2/' scripts/ledger-baseline.txt; : > scripts/closure-refined.txt; sed -i '/Lung.CopilotNet/d' scripts/closure-baseline.txt
good "improvements"
# 4. the base is not on hand: a shallow single-branch clone has no origin/main; the gate fetches it, and still judges
git checkout -q -B pr origin/main; sed -i 's/^handler_mass 124318/handler_mass 5000000/' scripts/closure-baseline.txt; git commit -qam "pr raise"; git push -q origin pr
git clone -q --depth 1 --single-branch --branch pr "file://$T/o.git" "$T/s" 2>/dev/null; [ ! -e "$T/s/.git/refs/remotes/origin/main" ] && ran_case || fail "the shallow clone has origin/main (the test is vacuous)"
( cd "$T/s" && python3 "$T/gate.py" ) >"$T/out" 2>&1 && rc=0 || rc=$?; [ "$rc" = 1 ] && grep -q "handler_mass: 124318 -> 5000000" "$T/out" && ran_case || fail "a shallow clone did not fetch the base and fail the rise: rc=$rc $(cat "$T/out")"
git -C "$T/w" checkout -q -B pr origin/main; git -C "$T/w" reset -q --hard origin/main; git push -q origin :pr
# 5. no base: fails closed
git remote remove origin; run; [ "$rc" = 2 ] && grep -q "fails closed" "$T/out" && ran_case || fail "no origin/main did not fail closed: rc=$rc $(cat "$T/out")"
# 6. a LOWER baseline passes this gate (an improvement) and fails the measuring gate (the real cgate against the real build)
cd "$root"; cg=$T/cg.txt; sed '0,/^LungSpec\/Agent /s/alloc=[0-9]*/alloc=0/' scripts/cgate-baseline.txt > "$cg"
python3 scripts/cgate.py --baseline "$cg" >/dev/null 2>&1 && fail "cgate accepts a baseline below the measured value"
ran_done test_baseline_monotone
echo "tier1: baseline-monotone: ok"
