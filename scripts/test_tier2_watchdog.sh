#!/usr/bin/env bash
# Tier 1: scripts/tier2-watchdog.sh (local bare remote, gh shim holding fake issues/labels/runs; a stand-in Tier 2 that "fails when BAD exists"; no CI).
#  - the failing step is parsed from the run's log and is the one re-run;
#  - a failure that a LATER commit already fixed (the step passes on main's tip) is NOT reverted: no PR, no merge, the `fix: <sha>` issue is closed "fixed by <tip>";
#  - a failure that still fails at HEAD reverts the failing commit (not main's tip), merges the revert pinned to its head, opens ONE issue `fix: <sha12>`; a re-run is idempotent;
#  - several commits since the last green main: the FIRST BAD one is bisected and reverted, not the commit whose run failed;
#  - the freeze: the issue carries the label tier2-freeze (landing is frozen while it is open), lifted by --thaw <green sha> (the label goes, the issue stays open);
#  - a commit that is itself a revert, a conflicting revert and a refused merge leave the issue and exit 1; no halt ref is ever written.
export LC_ALL=C   # collation and order are the locale's unless pinned (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
wd=$(pwd)/scripts/tier2-watchdog.sh; rv=$(pwd)/scripts/tier2-revert.sh
fail() { echo "tier1: tier2-watchdog: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cat > "$T/gh" <<'SH'
#!/bin/bash
# fake gh: issues in $SD/issues (num<TAB>title<TAB>state<TAB>labels), comments in $SD/comments, runs from $SD/runlog (the failed log), $SD/green (last green shas), $SD/latest (latest completed green run)
echo "$@" >> $SD/gh.calls
g() { git --git-dir=$RGD "$@"; }
flag() { local want=$1; shift; local p=; for a in "$@"; do [ "$p" = "$want" ] && { echo "$a"; return; }; p=$a; done; }
case "$1 $2" in
  "pr create") echo https://example.test/pull/7;;
  "pr list") g rev-parse -q --verify "refs/heads/$(flag --head "$@")" >/dev/null && echo 7 || true;;
  "pr merge") [ -z "${REFUSE:-}" ] || { echo "merge refused" >&2; exit 1; }; sha=$(flag --match-head-commit "$@")
     g merge-base --is-ancestor main "$sha" || { echo "not up to date" >&2; exit 1; }; g update-ref refs/heads/main "$sha";;
  "run view") cat $SD/runlog 2>/dev/null || true;;
  "run list") case "$*" in *"--status success"*) cat $SD/green 2>/dev/null || true;; *"--status completed"*) cat $SD/latest 2>/dev/null || true;; esac;;
  "label create") ;;
  "issue list") touch $SD/issues
     if [ -n "$(flag --label "$@")" ]; then awk -F'\t' '$3=="OPEN" && $4 ~ /tier2-freeze/ {t=$2; sub(/^fix: /,"",t); print $1 "\t" t}' $SD/issues
     elif [ "$(flag --state "$@")" = open ]; then t=$(flag --search "$@"); t=${t% in:title}; awk -F'\t' -v t="$t" '$3=="OPEN" && $2==t {print $1}' $SD/issues
     else awk -F'\t' '{print $1 "\t" $2 "\t" $3}' $SD/issues; fi;;
  "issue create") t=$(flag --title "$@"); n=$(( $(wc -l < $SD/issues 2>/dev/null || echo 0) + 1 )); printf '%s\t%s\tOPEN\t%s\n' "$n" "$t" "$(flag --label "$@")" >> $SD/issues;;
  "issue edit") n=$3; if [ -n "$(flag --remove-label "$@")" ]; then awk -F'\t' -v OFS='\t' -v n=$n '$1==n {$4=""} {print}' $SD/issues > $SD/i.n; else awk -F'\t' -v OFS='\t' -v n=$n -v l="$(flag --add-label "$@")" '$1==n {$4=l} {print}' $SD/issues > $SD/i.n; fi; mv $SD/i.n $SD/issues;;
  "issue close") n=$3; awk -F'\t' -v OFS='\t' -v n=$n '$1==n {$3="CLOSED"} {print}' $SD/issues > $SD/i.n; mv $SD/i.n $SD/issues; echo "close $n: $(flag --comment "$@")" >> $SD/comments;;
  "issue comment") echo "comment $3: $(flag --body "$@")" >> $SD/comments;;
esac
SH
chmod +x "$T/gh"; export GH="$T/gh" SD="$T"; unset TIER2_HALT
export TIER2_CMD='echo "step=${TIER2_STEP:-}" >> '"$T"'/steps.log; test ! -e BAD'
commit() { git add -A; git commit -qm "$1"; git rev-parse HEAD; }
mk() {  # fresh remote + clone, fake gh state reset
  cd "$T"; rm -rf "$T/remote.git" "$T/work" "$T"/{issues,comments,steps.log,gh.calls,green,latest,runlog}; export RGD=$T/remote.git
  git init -q --bare -b main "$T/remote.git"; git clone -q "$T/remote.git" "$T/work" 2>/dev/null; cd "$T/work"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
  echo "tier2: FAILED step=e2e" > "$T/runlog"
}
run() { "$wd" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }
mainfile() { git --git-dir="$T/remote.git" cat-file -e "main:$1" 2>/dev/null; }
issues() { [ -s "$T/issues" ] && wc -l < "$T/issues" || echo 0; }
state() { awk -F'\t' -v t="$1" '$2==t {print $3 ":" $4}' "$T/issues"; }
frozen() { ! (cd "$T/work" && "$rv" --frozen >/dev/null 2>&1); }     # true when landing is frozen
nocalls() { ! grep -q "$1" "$T/gh.calls" 2>/dev/null; }

# ---- 1. the failing commit c2 is not main's tip (c3 is later) and the step still fails at HEAD: c2 is reverted, c3 survives, one issue, no halt
mk; echo 1 > f; c1=$(commit good); echo bad > BAD; c2=$(commit "feat: bad change"); echo 2 > g; c3=$(commit "feat: later"); git push -q origin HEAD:main
run "$c2" https://example.test/o/r/actions/runs/123; [ "$rc" = 0 ] && grep -q "PR #7 merged" "$T/out" && ran_case || fail "revert not landed: rc=$rc $(cat "$T/out")"
! mainfile BAD && mainfile g && mainfile f && ran_case || fail "main is not c2 reverted with c3 kept"
grep -q "run view 123" "$T/gh.calls" && ran_case || fail "the step was not read from the run's log"
[ "$(sort -u "$T/steps.log")" = "step=e2e" ] && ran_case || fail "the parsed step is not the one re-run: $(sort -u "$T/steps.log")"
[ "$(issues)" = 1 ] && [ "$(state "fix: ${c2:0:12}")" = "OPEN:tier2-freeze" ] && ran_case || fail "no issue 'fix: <sha>' with the freeze label: $(cat "$T/issues")"
grep -q -- "--match-head-commit" "$T/gh.calls" && ran_case || fail "the merge did not pin the head"
"$rv" --halted >/dev/null && ran_case || fail "the watchdog halted merging (Tier 2 is not a gate)"
# the revert is on main: the freeze lifts by itself (label gone), the issue stays open (the cause is still to be fixed and re-landed)
if frozen; then fail "main is still frozen after the revert landed"; fi; [ "$(state "fix: ${c2:0:12}")" = "OPEN:" ] && ran_case || fail "the freeze label stayed or the issue closed: $(cat "$T/issues")"
# a re-run: no second issue, no second revert PR
n=$(grep -c 'pr create' "$T/gh.calls"); run "$c2"; [ "$rc" = 0 ] && [ "$(issues)" = 1 ] && [ "$(grep -c 'pr create' "$T/gh.calls")" = "$n" ] && ran_case || fail "a re-run was not idempotent: $(cat "$T/out")"
# a commit that is itself a revert is not reverted again; the issue is opened, exit 1
git fetch -q origin; git checkout -q --detach origin/main; echo 3 > h; c4=$(commit "revert: tier2 fails on abc"); git push -q origin HEAD:main
run "$c4"; [ "$rc" = 1 ] && grep -q "itself a revert" "$T/out" && [ -n "$(state "fix: ${c4:0:12}")" ] && mainfile h && ran_case || fail "a revert was reverted again: $(cat "$T/out")"
# a revert that conflicts with later work: issue, exit 1, nothing merged
echo 4 > BAD2; c5=$(commit "feat: bad2"); echo changed > BAD2; c6=$(commit "feat: edit bad2"); git push -q origin HEAD:main
export TIER2_CMD='test ! -e BAD2'
n=$(grep -c 'pr merge' "$T/gh.calls"); run "$c5"; [ "$rc" = 1 ] && grep -q "could not be made" "$T/out" && [ -n "$(state "fix: ${c5:0:12}")" ] && [ "$(grep -c 'pr merge' "$T/gh.calls")" = "$n" ] && ran_case || fail "a conflicting revert: $(cat "$T/out")"
# a refused merge (the token may not push to main): the revert PR stays open, the issue says how to land it, exit 1, and landing stays FROZEN
export TIER2_CMD='test ! -e BAD3'; echo 5 > BAD3; c7=$(commit "feat: bad3"); git push -q origin HEAD:main
REFUSE=1 run "$c7"; [ "$rc" = 1 ] && grep -q "gh pr merge 7 --squash" "$T/out" && mainfile BAD3 && [ "$(state "fix: ${c7:0:12}")" = "OPEN:tier2-freeze" ] && ran_case || fail "a refused merge: $(cat "$T/out")"
frozen && ran_case || fail "a refused revert did not leave landing frozen"
# Tier 2 is green on a commit containing it (the CI thaw job): the label goes, the issue stays open
"$wd" --thaw "$(git --git-dir="$T/remote.git" rev-parse main)" >/dev/null; frozen && fail "--thaw <green main> did not lift the freeze"; [ "$(state "fix: ${c7:0:12}")" = "OPEN:" ] && ran_case || fail "thaw: $(cat "$T/issues")"
run deadbeef; [ "$rc" = 2 ] && ran_case || fail "an unknown sha was accepted"

# ---- 2. HEAD is already fixed: b broke main, f (later) repaired it. Tier 2 failed on b, but b is not the cause at HEAD: NO revert, the issue is closed "fixed by <f>"
mk; export TIER2_CMD='echo "step=${TIER2_STEP:-}" >> '"$T"'/steps.log; test ! -e BAD'
echo 1 > f; g0=$(commit good); echo bad > BAD; b=$(commit "feat: bad change"); git rm -q BAD; f=$(commit "fix: repair it"); git push -q origin HEAD:main
printf '1\tfix: %s\tOPEN\ttier2-freeze\n' "${b:0:12}" > "$T/issues"
run "$b" https://example.test/o/r/actions/runs/9; [ "$rc" = 0 ] && grep -q "not the cause at HEAD" "$T/out" && grep -q "fixed by ${f:0:12}" "$T/out" && ran_case || fail "a failure already fixed at HEAD was not recognised (rc=$rc): $(cat "$T/out")"
nocalls 'pr create' && nocalls 'pr merge' && [ "$(git --git-dir="$T/remote.git" for-each-ref 'refs/heads/revert/*' | wc -l)" = 0 ] && ran_case || fail "a failure already fixed at HEAD was reverted: $(cat "$T/gh.calls")"
[ "$(git --git-dir="$T/remote.git" rev-parse main)" = "$f" ] && ran_case || fail "main moved"
[ "$(state "fix: ${b:0:12}")" = "CLOSED:" ] && grep -q "^close 1: fixed by $f" "$T/comments" && ran_case || fail "the stale issue was not closed with 'fixed by <sha>': $(cat "$T/issues") $(cat "$T/comments" 2>/dev/null)"
[ "$(issues)" = 1 ] && ran_case || fail "a second issue was opened for a failure that is fixed"
[ "$(sort -u "$T/steps.log")" = "step=e2e" ] && ran_case || fail "the failing step was not the one re-run on HEAD: $(sort -u "$T/steps.log")"
frozen && fail "a failure already fixed left landing frozen"
# the same, with no issue yet: still no revert and no issue is created
rm -f "$T/issues" "$T/gh.calls"; run "$b"; [ "$rc" = 0 ] && [ "$(issues)" = 0 ] && nocalls 'pr create' && ran_case || fail "no-issue case: $(cat "$T/out")"

# ---- 3. two commits since the last green main: the failing commit y is only a victim; the FIRST BAD commit x is bisected and reverted (not y, not the tip)
mk; echo 1 > f; g0=$(commit good); echo m > m; m1=$(commit "feat: innocent"); echo bad > BAD; x=$(commit "feat: the culprit"); echo 2 > g; y=$(commit "feat: victim"); echo 3 > h; tip=$(commit "feat: tip"); git push -q origin HEAD:main
echo "$g0" > "$T/green"; : > "$T/steps.log"
run "$y" https://example.test/o/r/actions/runs/5; [ "$rc" = 0 ] && grep -q "PR #7 merged" "$T/out" && ran_case || fail "the culprit was not bisected and reverted: rc=$rc $(cat "$T/out")"
grep -q -- "--head revert/tier2-${x:0:12}" "$T/gh.calls" && nocalls "revert/tier2-${y:0:12}" && nocalls "revert/tier2-${m1:0:12}" && ran_case || fail "the wrong commit was reverted: $(cat "$T/gh.calls")"
! mainfile BAD && mainfile m && mainfile g && mainfile h && ran_case || fail "main is not the culprit reverted with the other commits kept"
[ "$(issues)" = 1 ] && [ -n "$(state "fix: ${x:0:12}")" ] && ran_case || fail "the issue is not for the culprit: $(cat "$T/issues")"
# ---- 4. a runner with no toolchain cannot judge: nothing is reverted blind (the old workflow's watchdog job has no mise), the issue says so, exit 1
mk; echo 1 > f; g0=$(commit good); echo bad > BAD; b=$(commit "feat: bad change"); git push -q origin HEAD:main
run_nocmd() { env -u TIER2_CMD TIER2_PREFLIGHT=false "$wd" "$@" >"$T/out" 2>&1 && rc=0 || rc=$?; }; run_nocmd "$b"
[ "$rc" = 1 ] && grep -q "cannot be re-run" "$T/out" && nocalls 'pr create' && nocalls 'pr merge' && [ -n "$(state "fix: ${b:0:12}")" ] && ran_case || fail "a runner without a toolchain reverted or stayed silent (rc=$rc): $(cat "$T/out")"
# ---- 5. INFRA failures are never reverted (the log says the runner/network/auth failed, not the commit): an issue, no freeze, no revert, even though the step "fails" at HEAD
for pat in "fatal: shallow update not allowed" "git@github.com: Permission denied (publickey)." "remote: Internal Server Error" "The requested URL returned error: 502" "HTTP/2 503"; do
  mk; echo 1 > f; g0=$(commit good); echo bad > BAD; b=$(commit "feat: bad change"); git push -q origin HEAD:main; printf 'tier2: FAILED step=tier1\n%s\n' "$pat" > "$T/runlog"
  run "$b" https://example.test/o/r/actions/runs/77; [ "$rc" = 1 ] && grep -q "INFRA failure" "$T/out" && nocalls 'pr create' && nocalls 'pr merge' && [ "$(state "fix: ${b:0:12}")" = "OPEN:" ] && mainfile BAD && ran_case || fail "an infra failure ($pat) was reverted or frozen (rc=$rc): $(cat "$T/out")"
  frozen && fail "an infra failure froze landing"
  [ ! -s "$T/steps.log" ] && ran_case || fail "an infra failure re-ran Tier 2 steps"
done
# a genuine failure log with none of those patterns is still reverted (the classifier is not a blanket)
mk; echo 1 > f; g0=$(commit good); echo bad > BAD; b=$(commit "feat: bad change"); git push -q origin HEAD:main; printf 'tier2: FAILED step=e2e\nFAIL: expected 3 got 4\n' > "$T/runlog"
run "$b" https://example.test/o/r/actions/runs/78; [ "$rc" = 0 ] && grep -q "PR #7 merged" "$T/out" && ran_case || fail "a genuine failure was not reverted: $(cat "$T/out")"
# ---- 6. Watchdog-Skip: in the failing commit's message: never reverted (issue, no freeze, exit 1); the same for the first bad commit found by bisecting
mk; echo 1 > f; g0=$(commit good); echo bad > BAD; git add -A; git commit -qm "feat: bad but kept" -m "Watchdog-Skip: owner approved, the red is expected"; b=$(git rev-parse HEAD); git push -q origin HEAD:main
run "$b"; [ "$rc" = 1 ] && grep -q "Watchdog-Skip" "$T/out" && nocalls 'pr create' && nocalls 'pr merge' && mainfile BAD && [ "$(state "fix: ${b:0:12}")" = "OPEN:" ] && ran_case || fail "a Watchdog-Skip commit was reverted (rc=$rc): $(cat "$T/out")"
[ ! -s "$T/steps.log" ] && ran_case || fail "Watchdog-Skip re-ran Tier 2"
mk; echo 1 > f; g0=$(commit good); echo bad > BAD; git add -A; git commit -qm "feat: the skipped culprit" -m "Watchdog-Skip: expected"; x=$(git rev-parse HEAD); echo 2 > g; y=$(commit "feat: victim"); git push -q origin HEAD:main; echo "$g0" > "$T/green"
run "$y"; [ "$rc" = 1 ] && grep -q "Watchdog-Skip" "$T/out" && nocalls 'pr create' && nocalls 'pr merge' && mainfile BAD && [ "$(state "fix: ${x:0:12}")" = "OPEN:" ] && ! frozen && ran_case || fail "a skipped first-bad commit was reverted (rc=$rc): $(cat "$T/out")"
# a revert is the first bad commit of a bisect: not reverted either
mk; echo 1 > f; g0=$(commit good); echo bad > BAD; x=$(commit "Revert \"feat: earlier\""); echo 2 > g; y=$(commit "feat: victim"); git push -q origin HEAD:main; echo "$g0" > "$T/green"
run "$y"; [ "$rc" = 1 ] && nocalls 'pr create' && nocalls 'pr merge' && mainfile BAD && ran_case || fail "a revert found by bisecting was reverted (rc=$rc): $(cat "$T/out")"
ran_done test_tier2_watchdog
echo "tier2-watchdog: the step is parsed from the run log and re-run; a failure fixed at HEAD is not reverted (issue closed 'fixed by'); a failure still at HEAD: the first bad commit (bisected) is reverted, the revert merged pinned to its head, one issue 'fix: <sha>' with the freeze label (lifted by the revert on main or --thaw; the issue stays open); a re-run is idempotent; a revert, a conflict, a refused merge, an INFRA failure (log patterns) and a Watchdog-Skip commit leave the issue and exit 1 without reverting; no halt: ok"
