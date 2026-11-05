#!/usr/bin/env bash
# Tier 1: scripts/weekly-line, the weekly one-liner of the standing queue (items taken / landed / failed, model calls, the share of main's commits lung's own crews made).
# A synthetic chief dir (runs.log + queue.journal), call log and scratch repo with a fixed clock; the line is compared byte for byte, and a wrong reading must change it
# (a commit by a firstmate worker is not lung's own; a run outside the window is not counted; a held item with restarts left is open, not failed).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
fail() { echo "tier1: weekly-line: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/chief"
rec() { printf '{"k":"rec","kind":"item","j":"{\\"issue\\":%s,\\"stage\\":\\"%s\\",\\"restarts\\":%s}","c":"x"}\n' "$1" "$2" "$3" >> "$T/chief/queue.journal"; }
rec 1 active 0; rec 1 retired 0      # landed (the last record wins)
rec 2 held 2                         # failed: held, the steward's restarts spent
rec 3 failed 0                       # failed
rec 4 held 0                         # open: waiting for the principal
rec 5 retired 0                      # landed, but its run is outside the window
cat > "$T/chief/runs.log" <<'LOG'
2026-10-01T00:00:00Z run issue=5 agent=ok verdict=PASS pr=- merged=yes calls=10
2026-11-02T10:00:00Z run issue=1,2 agent=ok verdict=PASS,- pr=-,- merged=yes,no calls=40
2026-11-03T10:00:00Z run issue=- agent=ok verdict=- pr=- merged=- calls=5
2026-11-04T10:00:00Z run issue=3,4,2 agent=ok verdict=-,-,- pr=-,-,- merged=no,no,no calls=20
LOG
# calls: two inside the window (ms stamps of 2026-11-03T00:00:00Z and 2026-11-04T00:00:00Z), one outside, one junk line
printf '%s\n%s\n%s\njunk\n' 1793664000000 1793750400000 1700000000000 > "$T/calls.log"
git init -q "$T/repo"
commit() { git -C "$T/repo" commit -q --allow-empty --date="$1" -m "$2

Task-ID: t
Agent-Run: $3"; }
export GIT_COMMITTER_DATE
GIT_COMMITTER_DATE=2026-11-02T12:00:00Z commit 2026-11-02T12:00:00Z "docs: by a crew" "/home/dt/.lung/journals/task-1-t1.journal"
GIT_COMMITTER_DATE=2026-11-03T12:00:00Z commit 2026-11-03T12:00:00Z "feat: by a firstmate worker" "fm/lung-lane-s"
GIT_COMMITTER_DATE=2026-11-03T13:00:00Z commit 2026-11-03T13:00:00Z "chore: regenerate generated files after rebase onto main" "land-direct"
GIT_COMMITTER_DATE=2026-11-04T12:00:00Z commit 2026-11-04T12:00:00Z "fix: by a crew" "/x/task-4-t2.journal"
GIT_COMMITTER_DATE=2026-10-01T12:00:00Z commit 2026-10-01T12:00:00Z "feat: before the window" "/x/task-9-t1.journal"
shas=$(git -C "$T/repo" log main --format='%h %s' --abbrev=12 | awk '$2=="docs:"||$2=="fix:"{print $1}' | LC_ALL=C sort | paste -sd,)   # the crew commits' shas, 12 hex, sorted
[ "$(tr ',' '\n' <<<"$shas" | wc -l)" = 2 ] && ran_case || fail "the test's own list of crew shas is not two: $shas"
got=$(python3 scripts/weekly-line --days 7 --now 2026-11-05T00:00:00Z --chief-dir "$T/chief" --calls-log "$T/calls.log" --repo "$T/repo" --ref main)
want="week 2026-10-29..2026-11-05: items taken 4 / landed 1 / failed 2 (open 1); model calls 2; lung's own commits 2 of 3 on main (66.7%); landed by lung: $shas"
[ "$got" = "$want" ] && ran_case || fail "wanted: $want
got:    $got"
# an empty week is a line, not a crash
got=$(python3 scripts/weekly-line --days 7 --now 2027-01-01T00:00:00Z --chief-dir "$T/none" --calls-log "$T/none" --repo "$T/repo" --ref main)
[ "$got" = "week 2026-12-25..2027-01-01: items taken 0 / landed 0 / failed 0 (open 0); model calls 0; lung's own commits 0 of 0 on main (n/a); landed by lung: none" ] && ran_case || fail "an empty week: $got"
ran_done test_weekly_line
echo "tier1: weekly-line: items, calls and lung's share of main read from the records, byte for byte: ok"
