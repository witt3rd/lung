#!/usr/bin/env bash
# The protected-set approval rule (ported from vbm-land's lib/approvals.sh, branch fm/protected-approvals; replace by the vendored lander (vbm-land) after 2026-12-02: docs/decisions/0019-protected-approvals.md).
# Telling a worker "do not land protected changes" does not hold: one misread message lands one. This check makes it structural. A landing whose NET diff (base..head, no rename detection) touches a path of the
# protected set is refused unless the BASE branch already holds a one-time record in scripts/protected-approvals.txt (NOT scripts/baseline-approvals.txt, which keeps its own format):
#     FILE-SET | sha256 of the exact net diff over exactly that set | reason | YYYY-MM-DD
# FILE-SET = the touched protected paths, plain repository paths, sorted (C locale), unique, comma-joined; the hash is `--print-hash` below (fixed diff flags, `index` lines dropped).
#   scripts/protected-approvals.sh <base> [<head>]            exit 0: nothing to refuse (or the rule is off: no scripts/protected-approvals.txt on <base>); 1: refused (reasons on stderr); 2: cannot decide
#   scripts/protected-approvals.sh --touched <base> [<head>]  the protected paths the change touches, one per line (exit 1 when the list cannot be read)
#   scripts/protected-approvals.sh --print-hash FILE-SET|@protected <base> [<head>]   the hash on stdout, the record to write on stderr (@protected: the protected paths this change touches)
# THE RULES: (1) the set is protected-paths.txt on <base> UNITED with the one in <head> (a change cannot narrow the list that judges it), plus the lander's own files (EXTRA below); entries are read by
#   scripts/protected-set.sh. An empty, unreadable or malformed list on <base> FAILS CLOSED. (2) The exact set and the exact hash: a record for a subset, a superset, another diff or another set key approves nothing.
#   (3) Records are read from <base>, never from the change. (4) A record lands ALONE: one line added, none removed, no other file changed, in its own commit too, announced to the judge BEFORE the change.
#   (5) One-time: the landing that uses a record deletes it; a record removed otherwise is refused (withdraw: `Approval-Withdrawn: FILE-SET <12+ hex of the hash>` trailer, alone; a stale one may be tidied away).
#   (6) 7 days: a stale or future-dated (more than a day ahead) record approves nothing. (7) A malformed or non-canonical record (unsorted, duplicate, empty part, space, `..`, absolute) is refused when added,
#   as is one that names the approvals file. (8) The approvals file is judged by these rules, not by the set: on <base> it must stay a regular, non-executable file (deleting it would switch the rule off).
#   (9) A path no record can name (a newline in it, not a plain path) in a protected change is refused. A net-zero change touches nothing and needs nothing. Opt-in by presence: the landing that ADDS the file turns the rule on.
# HONEST LIMIT (docs/decisions/0019-protected-approvals.md): this stops the MISREAD (one landing, no line on base). An agent that writes a record and lands it ITSELF, then lands the change, is stopped only by
# the announcement to main and the interim rule that approval lines land only by main after its 'land'. A revert of a protected change needs the approval too (a red main: LAND_FIX_FOR_RED=1 lets both through).
export LC_ALL=C
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
LIST=scripts/protected-paths.txt; AP=scripts/protected-approvals.txt; DAYS=7
EXTRA="scripts/protected-paths.txt scripts/protected-approvals.sh scripts/land-direct scripts/land-queue scripts/action-lander scripts/relabel-attacks.sh scripts/attacks/"
usage() { echo "usage: protected-approvals.sh [--touched | --print-hash FILE-SET|@protected] <base> [<head>]" >&2; exit 2; }
mode=check; pset=
case ${1:-} in --touched) mode=touched; shift;; --print-hash) mode=hash; pset=${2:-}; [ -n "$pset" ] || usage; shift 2;; -*) usage;; esac
[ $# -ge 1 ] && [ $# -le 2 ] || usage
base=$(git rev-parse --verify -q "$1^{commit}") || { echo "protected-approvals: no such revision: $1" >&2; exit 2; }
head=$(git rev-parse --verify -q "${2:-HEAD}^{commit}") || { echo "protected-approvals: no such revision: ${2:-HEAD}" >&2; exit 2; }
[ "$mode" != hash ] || base=$(git merge-base "$base" "$head")   # the author's tree is not rebased yet: its merge base is what the lander will diff against
git merge-base --is-ancestor "$base" "$head" || { echo "protected-approvals: $head is not on top of $base (rebase first): cannot decide" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/protected-approvals.XXXXXX"); trap 'rm -rf "$tmp"' EXIT
refused=0; refuse() { echo "protected-approvals: $*" >&2; refused=1; }
re_key='^[A-Za-z0-9_@+.-][A-Za-z0-9_./@+.-]*$'
valid_path() { [[ "$1" =~ $re_key ]] && [[ "/$1/" != *"/.git/"* && "/$1/" != *"/./"* && "/$1/" != *"/../"* && "$1" != */ && "$1" != *//* ]]; }
valid_key() { local k=$1 p prev= kp=(); [[ "$k" != *, && "$k" != ,* ]] || return 1; IFS=, read -ra kp <<<"$k"; [ ${#kp[@]} -gt 0 ] || return 1
  for p in "${kp[@]}"; do valid_path "$p" || return 1; [ -z "$prev" ] || [[ "$prev" < "$p" ]] || return 1; prev=$p; done; }
fresh() { local t a; t=$(date -u -d "$1 00:00:00" +%s 2>/dev/null) || return 1; a=$(( ( $(date -u +%s) - t ) / 86400 )); [ "$a" -ge -1 ] && [ "$a" -le "$DAYS" ]; }
# canon BASE HEAD PATH...: the canonical diff (fixed flags, no user or repository configuration, no textconv or external driver, literal pathspecs, `index` lines dropped)
canon() { git --literal-pathspecs -c core.quotepath=off -c diff.noprefix=false -c diff.mnemonicPrefix=false -c diff.renames=false -c diff.algorithm=myers -c diff.indentHeuristic=true -c diff.context=0 \
    -c diff.interHunkContext=0 -c core.abbrev=40 -c color.diff=false diff --no-ext-diff --no-textconv --no-color --no-renames --text -U0 --inter-hunk-context=0 --src-prefix=a/ --dst-prefix=b/ "$1" "$2" -- "${@:3}" \
    | sed -E '/^index [0-9a-f]+\.\.[0-9a-f]+( [0-7]+)?$/d'; }
hash_of() { local c; c=$(canon "$@"; echo x); c=${c%x}; [ -n "$c" ] || return 1; printf '%s' "$c" | sha256sum | cut -d' ' -f1; }
# records: an approvals file on stdin; each valid record as `SET|HASH|DATE|line`, every other non-blank non-comment line on fd 3
re_rec='^([A-Za-z0-9_@+.-][A-Za-z0-9_./@+,.-]*) \| ([0-9a-f]{64}) \| ([^|]|[^|][^|]*[^|]) \| ([0-9]{4}-[0-9]{2}-[0-9]{2})$'
records() { local line f h d
  while IFS= read -r line || [ -n "$line" ]; do line=${line%$'\r'}; [[ "$line" =~ ^[[:space:]]*(#.*)?$ ]] && continue
    if [[ "$line" =~ $re_rec ]]; then f=${BASH_REMATCH[1]}; h=${BASH_REMATCH[2]}; d=${BASH_REMATCH[4]}
      if valid_key "$f" && date -u -d "$d" +%s >/dev/null 2>&1; then printf '%s|%s|%s|%s\n' "$f" "$h" "$d" "$line"; continue; fi; fi
    printf '%s\n' "$line" >&3
  done; }
# entries: a protected-paths list on stdin; each valid entry on stdout (a leading `?` dropped), every other non-blank non-comment line on fd 3
entries() { local line
  while IFS= read -r line || [ -n "$line" ]; do line=${line%$'\r'}; [[ "$line" =~ ^[[:space:]]*(#.*)?$ ]] && continue
    line=${line%%#*}; line=${line//[[:space:]]/}; line=${line#\?}
    if [[ "$line" =~ ^[A-Za-z0-9_@+.*-][A-Za-z0-9_./@+.*-]*$ && "/$line/" != *"/../"* && "$line" != *//* ]]; then printf '%s\n' "$line"; else printf '%s\n' "$line" >&3; fi
  done; }
# touched: the protected paths of the net diff base..head (minus the approvals file) on stdout; returns 1 with the reason on stderr when the set cannot be decided (fails closed)
touched() {
  local rc=0 n z
  git cat-file -e "$base:$LIST" 2>/dev/null || { echo "protected-approvals: $LIST is not on $base: an unreadable list protects nothing, so nothing lands (fail closed)" >&2; return 1; }
  git show "$base:$LIST" | entries >"$tmp/e.base" 3>"$tmp/e.junk"
  [ ! -s "$tmp/e.junk" ] || { echo "protected-approvals: $LIST on $base has a line that is not an entry ($(sed -n 1p "$tmp/e.junk")): nothing lands (fail closed)" >&2; return 1; }
  [ -s "$tmp/e.base" ] || { echo "protected-approvals: $LIST on $base has no entries: an empty list protects nothing, so nothing lands (fail closed)" >&2; return 1; }
  { git show "$head:$LIST" 2>/dev/null || true; } | entries >"$tmp/e.head" 3>/dev/null
  { cat "$tmp/e.base" "$tmp/e.head"; printf '%s\n' $EXTRA; } >"$tmp/list"   # base UNITED head UNITED the lander's own files
  git diff --name-only -z --no-renames "$base" "$head" >"$tmp/changed.z"
  n=$(tr -cd '\0' <"$tmp/changed.z" | wc -c); z=$(tr '\0' '\n' <"$tmp/changed.z" | wc -l)
  [ "$n" = "$z" ] || { echo "protected-approvals: a path with a newline is in the net diff: no approval can name it (fail closed)" >&2; return 1; }
  PROTECTED_PATHS_FILE=$tmp/list "$here/protected-set.sh" "$base" "$head" >"$tmp/touched.raw" 2>/dev/null || rc=$?
  [ "$rc" = 0 ] || [ "$rc" = 1 ] || { echo "protected-approvals: the protected-set judge could not decide (exit $rc): fail closed" >&2; return 1; }
  { grep -vxF -- "$AP" "$tmp/touched.raw" || true; } | LC_ALL=C sort -u
}
if [ "$mode" = touched ]; then touched; exit; fi
if [ "$mode" = hash ]; then
  if [ "$pset" = @protected ]; then touched >"$tmp/T"; pset=$(paste -sd, "$tmp/T"); fi
  [ -n "$pset" ] || { echo "protected-approvals: no protected path differs between $base and $head: nothing to approve" >&2; exit 2; }
  IFS=, read -ra ps <<<"$pset"; for p in "${ps[@]}"; do valid_path "$p" || { echo "protected-approvals: '$p' is not a plain repository path" >&2; exit 2; }; done
  key=$(printf '%s\n' "${ps[@]}" | sort -u | paste -sd,); IFS=, read -ra ps <<<"$key"
  h=$(hash_of "$base" "$head" "${ps[@]}") || { echo "protected-approvals: $key does not differ between $base and $head: nothing to approve" >&2; exit 2; }
  echo "$h"; echo "protected-approvals: the record (reason and date yours; it lands ALONE, one line, announced to main BEFORE the change): $key | $h | <reason> | $(date -u +%F)" >&2; exit 0
fi
# ---- the check
git cat-file -e "$base:$AP" 2>/dev/null || { echo "protected-approvals: rule off ($AP is not on $base)"; exit 0; }
[ "$(git ls-tree "$head" -- "$AP" | cut -d' ' -f1)" = 100644 ] || refuse "$AP is deleted or is not a regular, non-executable file in the change: refused (that would switch the rule off)"
git show "$base:$AP" | records >"$tmp/B" 3>"$tmp/JB"
{ git show "$head:$AP" 2>/dev/null || true; } | records >"$tmp/H" 3>"$tmp/JH"
git diff --name-only -z --no-renames "$base" "$head" | tr '\0' '\n' >"$tmp/changed"
others=$({ grep -vxF -- "$AP" "$tmp/changed" || true; } | paste -sd' ')
{ grep -vxFf "$tmp/B" "$tmp/H" || true; } >"$tmp/ADD"; { grep -vxFf "$tmp/H" "$tmp/B" || true; } >"$tmp/REM"
while IFS= read -r line; do [ -n "$line" ] || continue; refuse "$AP: a line that is not an approval record ('FILE-SET | sha256 | reason | YYYY-MM-DD', canonical set): $line"; done < <(grep -vxFf "$tmp/JB" "$tmp/JH" || true)
# per commit: a commit that adds a record changes nothing else and adds exactly one line (announced to the judge before the change)
for c in $(git rev-list "$base..$head"); do
  [ -n "$(git diff -U0 --no-renames "$c^" "$c" -- "$AP" 2>/dev/null | sed -n 's/^+\([^+].*\)$/\1/p' | grep -vE '^[[:space:]]*(#.*)?$' || true)" ] || continue
  echo "protected-approvals: APPROVAL COMMIT ${c:0:12}: announce to main before landing the change (the diff hash and the FULL change)"
  oc=$(git diff-tree --no-commit-id --name-only -r --no-renames "$c" | grep -vxF -- "$AP" || true); ns=$(git diff --numstat --no-renames "$c^" "$c" -- "$AP" | cut -f1,2)
  [ -z "$oc" ] || refuse "commit ${c:0:12} adds an approval and changes other files ($(echo $oc)): an approval commit changes no other file"
  [ "$ns" = "1"$'\t'"0" ] || refuse "commit ${c:0:12} changes $AP by $(tr '\t' '/' <<<"$ns") lines added/removed: an approval commit adds exactly ONE line and removes none"
done
# added records: alone (one line, no other file), inside the window, not naming the approvals file
if [ -s "$tmp/ADD" ]; then
  ns=$(git diff --numstat --no-renames "$base" "$head" -- "$AP" | cut -f1,2)
  [ "$ns" = "1"$'\t'"0" ] || refuse "this landing adds an approval but changes $AP by $(tr '\t' '/' <<<"$ns") lines added/removed: an approval landing adds exactly ONE line and removes none"
  [ -z "$others" ] || refuse "this landing adds an approval and changes other files ($others): an approval lands ALONE (the same landing as the change it approves is a self-approval)"
  while IFS='|' read -r f h d line; do
    case ",$f," in *",$AP,"*) refuse "an approval may not name the approvals file: $line";; esac
    fresh "$d" || refuse "an approval dated $d is outside the window (at most $DAYS days old, not future-dated): $line"
  done <"$tmp/ADD"
fi
# the protected set the net diff touches needs a record for exactly that set and diff, which this landing consumes
rc=0; "$here/protected-approvals.sh" --touched "$base" "$head" >"$tmp/T" 2>"$tmp/T.err" || rc=$?   # its own process: under set -e, so any unexpected failure refuses
[ "$rc" = 0 ] || { cat "$tmp/T.err" >&2; refuse "the protected set cannot be decided"; }
mapfile -t T <"$tmp/T"; : >"$tmp/USED"
if [ "$refused" = 0 ] && [ ${#T[@]} -gt 0 ]; then
  bad=; for p in "${T[@]}"; do valid_path "$p" || bad="$bad $p"; done
  if [ -n "$bad" ]; then refuse "protected path(s) no approval can name (not a plain repository path):$bad"
  else
    key=$(printf '%s\n' "${T[@]}" | sort -u | paste -sd,); h=$(hash_of "$base" "$head" "${T[@]}" || true); hit=0
    while IFS='|' read -r f rh d line; do
      [ "$f" = "$key" ] && [ "$rh" = "$h" ] && [ -n "$h" ] || continue
      if fresh "$d"; then hit=1; echo "$f|$rh|$d|$line" >>"$tmp/USED"
        grep -qxF -- "$f|$rh|$d|$line" "$tmp/REM" || refuse "the approval for $f (${rh:0:12}) is consumed by this landing and its line is still in $AP: delete it in this landing (one-time)"
      else refuse "the approval for $f (${rh:0:12}, dated $d) is stale (older than $DAYS days): it approves nothing; a new approval commit comes first"; fi
    done <"$tmp/B"
    [ "$hit" = 1 ] || refuse "this landing touches the protected set ($key) and no approval for exactly that set and exactly this diff is on $base: refused. The record 'FILE-SET | sha256 | reason | YYYY-MM-DD' (FILE-SET = the touched paths, sorted, comma-joined) lands ALONE, announced to main BEFORE the change, and is removed by the landing that uses it. Set: $key. Hash: ${h:-none} (scripts/protected-approvals.sh --print-hash @protected)."
    [ "$hit" = 0 ] || echo "protected-approvals: protected set APPROVED: $key (${h:0:12}); the approval is consumed by this landing"
  fi
else [ "$refused" = 1 ] || [ ${#T[@]} -gt 0 ] || echo "protected-approvals: protected set: none touched"; fi
# a record removed without being consumed: refused (a stale one may be tidied away; a trailer withdraws a fresh one, alone)
withdrawn() { local tf th; while read -r tf th; do [ "$tf" = "$1" ] && [[ "$2" == "$th"* ]] && return 0; done <<<"$wd"; return 1; }
wd=$(git log --format=%B "$base..$head" | tr -d '\r' | sed -nE 's/^Approval-Withdrawn: +([^ ]+) +([0-9a-f]{12,64}) *$/\1 \2/p')
while IFS='|' read -r f h d line; do
  [ -n "$f" ] || continue; grep -qxF -- "$f|$h|$d|$line" "$tmp/USED" && continue; fresh "$d" || continue
  if withdrawn "$f" "$h" && [ -z "$others" ]; then echo "protected-approvals: APPROVAL WITHDRAWN: announce to main: $f (${h:0:12})"; continue; fi
  refuse "the approval for $f (${h:0:12}) was removed without being consumed (or withdrawn by trailer, alone): FLAGGED"
done <"$tmp/REM"
[ "$refused" = 0 ] || { echo "protected-approvals: REFUSED" >&2; exit 1; }
echo "protected-approvals: ok"
