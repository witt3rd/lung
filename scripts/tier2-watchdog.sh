#!/usr/bin/env bash
# The post-merge watchdog (trunk-based development 3.5: revert first, debug second). CI runs it only when Tier 2 FAILED on a push to main (.github/workflows/ci.yml).
#   scripts/tier2-watchdog.sh <sha> [run-url]     <sha> is the commit whose Tier 2 failed (the pushed merge commit, not necessarily main's tip)
#   scripts/tier2-watchdog.sh --thaw <sha>        Tier 2 is green on <sha> (the CI thaw job): lift the freeze markers it covers (the label; the `fix:` issue stays open until the cause is fixed)
# It reverts only a commit that is STILL the cause (decision in scripts/tier2-revert.sh): the Tier 2 step that failed is parsed from the run's log
# (`tier2: FAILED step=<name>`, printed by scripts/tier2.sh) and re-run on main's tip. If it passes there a later commit fixed it: NO revert, the issue `fix: <sha12>`
# is closed with "fixed by <tip>". If it still fails, the first bad commit between the last green main and <sha> is bisected with that step and THAT commit is reverted
# (TIER2_CMD, the stand-in for the self-test, is run by tier2-revert.sh), the revert PR is landed (squash, --match-head-commit) when the token allows, and an issue
# "fix: <culprit12>" labelled `tier2-freeze` is opened so an agent fixes it in a worktree; the label (and a file in the git dir where it runs) FREEZES landing
# (scripts/land refuses every PR but the fix) until the revert or the fix has landed and Tier 2 is green (the thaw job). A revert that conflicts with later commits,
# a commit that is itself a revert (reverting it would re-apply the change), or a merge the token is refused leave the issue (and the PR, if any) for a person; exit 1.
# Idempotent: a re-run opens no second revert PR and no second issue (an existing open revert branch or issue is reused). REMOTE, BASE, GH are overridable for the self-test.
set -euo pipefail
remote=${REMOTE:-origin}; base=${BASE:-main}; gh=${GH:-gh}; here=$(cd "$(dirname "$0")" && pwd); label=tier2-freeze
top=$(git rev-parse --show-toplevel)
g() { (cd "$top" && "$gh" "$@"); }
if [ "${1:-}" = --thaw ]; then (cd "$top" && "$here/tier2-revert.sh" --thaw "${2:?usage: tier2-watchdog.sh --thaw <sha>}"); exit 0; fi
full=$(git -C "$top" rev-parse --verify --quiet "${1:?usage: tier2-watchdog.sh <sha> [run-url]}^{commit}") || { echo "tier2-watchdog: no such commit $1" >&2; exit 2; }
run_url=${2:-}; short=${full:0:12}; subject=$(git -C "$top" log -1 --format=%s "$full"); rc=0; culprit=$full; fixed=
# the failing step, from the run's log; the last green main, from the runs list: both are optional (without them: the whole of Tier 2, no bisect)
step=; good=
run_id=${run_url##*/runs/}; run_id=${run_id%%[!0-9]*}
if [ -n "$run_id" ]; then step=$(g run view "$run_id" --log-failed 2>/dev/null | grep -o 'tier2: FAILED step=[a-z0-9-]*' | tail -1 | sed 's/.*=//' || true); fi
case $step in setup|done) step=;; esac
git -C "$top" fetch -q "$remote" "$base" 2>/dev/null || true
for c in $(g run list --branch "$base" --event push --status success --limit 30 --json headSha --jq '.[].headSha' 2>/dev/null || true); do
  if [ "$c" != "$full" ] && git -C "$top" merge-base --is-ancestor "$c" "$full" 2>/dev/null; then good=$c; break; fi
done
args=(--failed); [ -z "$step" ] || args+=(--step "$step"); [ -z "$good" ] || args+=(--good "$good")
# INFRA failures (runner setup, shallow fetch, network, auth, a 5xx from a service) say nothing about the commit: never reverted, the issue says so. Classified by log patterns.
infra_re='shallow update|Permission denied \(publickey\)|Internal Server Error|Bad Gateway|Service Unavailable|Gateway Time-?out|HTTP/[0-9.]+ 50[0-9]|error: 50[0-9]|status (code )?50[0-9]|RPC failed|early EOF|Could not resolve host|Temporary failure in name resolution|Connection (reset|timed out|refused)|TLS handshake timeout|No space left on device|runner has received a shutdown signal|lost communication with the server|E: (Unable to|Failed to fetch)|fatal: unable to access|fatal: could not read|Unable to (download|locate)|rate limit exceeded'
infra=; if [ -n "$run_id" ]; then flog=$(g run view "$run_id" --log-failed 2>/dev/null || true); infra=$(grep -Em1 "$infra_re" <<<"$flog" || true); fi
cmsg=$(git -C "$top" log -1 --format=%B "$full"); note=; nofreeze=
if [ -n "$infra" ]; then note="INFRA failure, not the commit (log: ${infra:0:160}): not reverted, no freeze. Re-run the job."; rc=1; nofreeze=1
elif grep -qE '^Watchdog-Skip:' <<<"$cmsg"; then note="the failing commit carries Watchdog-Skip: not reverted. A person decides."; rc=1; nofreeze=1
elif [[ "$subject" =~ ^[Rr]evert ]]; then note="the failing commit is itself a revert: not reverted again (that would re-apply the change). A person decides."; rc=1; fi
case $note in
  ?*) :;;
  *) out=$(cd "$top" && "$here/tier2-revert.sh" "${args[@]}" "$full" 2>&1) && rrc=0 || rrc=$?
     c=$(sed -n 's/^culprit //p' <<<"$out" | tail -1); [ -z "$c" ] || culprit=$c
     if [ "$rrc" = 4 ]; then fixed=$(sed -n 's/^fixed-by //p' <<<"$out" | tail -1); note="not the cause at HEAD: the failing step${step:+ ($step)} passes on $base's tip ${fixed:0:12}: fixed by ${fixed:0:12}; not reverted"
     elif [ "$rrc" = 0 ]; then
       branch=revert/tier2-${culprit:0:12}
       pr=$(g pr list --head "$branch" --state open --json number --jq '.[0].number // empty')
       if [ -z "$pr" ]; then note="reverted already on $base (see git log)"
       else rsha=$(git -C "$top" ls-remote --heads "$remote" "refs/heads/$branch" | cut -f1)
         if g pr merge "$pr" --squash --match-head-commit "$rsha" --subject "revert: tier2 fails on ${culprit:0:12} ($(git -C "$top" log -1 --format=%s "$culprit"))" --body "This reverts commit $culprit."; then note="reverted: PR #$pr merged"
         else note="revert PR #$pr is open but the merge was refused (token or checks): land it with scripts/land $pr"; rc=1; fi; fi
     elif [ "$rrc" = 7 ]; then echo "$out" >&2; note="the first bad commit ${culprit:0:12} is itself a revert or carries Watchdog-Skip: not reverted. A person decides."; rc=1; nofreeze=1
     elif [ "$rrc" = 6 ]; then echo "$out" >&2; note="Tier 2 cannot be re-run on this runner (no Lean toolchain: the watchdog job needs mise and the cache, see ci.yml): not judged, NOT reverted. A person decides"; rc=1; nofreeze=1
     else echo "$out" >&2; note="the revert could not be made (conflicts with later commits on $base?): a person must revert ${culprit:0:12}"; rc=1; fi;;
esac
echo "tier2-watchdog: $short: $note"
cshort=${culprit:0:12}
if [ -n "$fixed" ]; then
  # fixed by a later commit: close the open issue, with the evidence; nothing is frozen or reverted
  n=$(g issue list --state open --search "fix: $short in:title" --json number,title --jq ".[]|select(.title==\"fix: $short\")|.number" | sed -n 1p || true)
  if [ -n "$n" ]; then g issue edit "$n" --remove-label "$label" >/dev/null 2>&1 || true; g issue close "$n" --comment "fixed by $fixed: Tier 2${step:+ step $step} failed on $full but passes on $base's tip, so it is not reverted.${run_url:+ Run: $run_url}"; fi
  exit 0
fi
[ -n "$nofreeze" ] || g label create "$label" --color B60205 --description "landing is frozen: Tier 2 failed on main; only the fix or the revert lands" --force >/dev/null 2>&1 || true
titles=$(g issue list --state all --search "fix: $cshort in:title" --json number,title,state --jq '.[]|[.number,.title,.state]|@tsv')
if row=$(awk -F'\t' -v t="fix: $cshort" '$2==t {print; exit}' <<<"$titles") && [ -n "$row" ]; then
  n=${row%%	*}; case $row in *OPEN) [ -n "$nofreeze" ] || g issue edit "$n" --add-label "$label" >/dev/null 2>&1 || true;; esac     # an existing issue is reused: no second one
else
  lbl=(); [ -n "$nofreeze" ] || lbl=(--label "$label")
  g issue create "${lbl[@]}" --title "fix: $cshort" --body "Tier 2${step:+ (step $step)} failed on main at $full ($subject).${run_url:+ Run: $run_url}
$( [ "$culprit" = "$full" ] || echo "First bad commit, by bisecting: $culprit." )
Watchdog: $note

$( [ -n "$nofreeze" ] && echo "Landing is NOT frozen for this one (infra / skipped / not judged)." || echo "Landing is frozen (label $label) until the revert or the fix has landed and Tier 2 is green on main; only the fix or the revert lands meanwhile." )
Fix the cause in a worktree (reproduce with scripts/tier2.sh${step:+ --only $step} on that commit) and re-land with scripts/land. Revert first, debug second."
fi
exit "$rc"
