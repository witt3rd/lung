#!/usr/bin/env bash
# Tier 1: pool/redmain-send, the Spire watchdog's sender: ONE pool item per red commit, the evidence as full text, `needs` the host label, an id that is the commit (a re-run is "already sent", never a second item).
# The interim git queue on a local remote (no database, no key).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
fail() { echo "tier1: redmain-send: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export LUNG_HOME=$T/home LUNG_HOST=h_et LUNG_Q=$(pwd)/pool/lung-q-git LUNG_QUEUE_REMOTE=$T/queue.git LUNG_QUEUE_BRANCH=q
git init -q --bare "$T/queue.git"; pool/lung-q-git open pool >/dev/null
sha=0123456789abcdef0123456789abcdef01234567
printf 'ok 1 - fine\nnot ok 2 - the door admits $(touch %s/pwned) `x` "q" \\n\n' "$T" > "$T/log"
id=$(pool/redmain-send "$sha" "server/a.test.ts,server/b.test.ts" "$T/log") && [ "$id" = "redmain-$sha" ] && ran_case || fail "the id is not redmain-<commit>: $id"
item=$(pool/lung-q-git snapshot pool | jq -c --arg i "redmain-$sha" 'select(.body.id==$i) | .body')
[ "$(jq -r '[.project, .priority, (.needs|join(",")), .keys[0], .files] | @tsv' <<<"$item")" = "$(printf 'spire-venue\t9\tspire\trepo:spire-venue:main\tdiscover')" ] && ran_case || fail "the item's fields: $item"
jq -r .intent <<<"$item" | grep -qF "red at commit $sha" && jq -r .intent <<<"$item" | grep -qF 'server/b.test.ts' && ran_case || fail "the brief lacks the commit or a failing test"
jq -r .intent <<<"$item" | grep -qF 'not ok 2 - the door admits $(touch '"$T"'/pwned) `x` "q" \n' && [ ! -e "$T/pwned" ] && ran_case || fail "the log text was not carried verbatim (or was executed)"
[ "$(jq -r .intent <<<"$item" | grep -c '@[A-Z]*@')" = 0 ] && jq -e '.done_when | test("fast checks")' <<<"$item" >/dev/null && ran_case || fail "a placeholder is left in the brief, or no done-when"
# a second run for the same commit posts nothing
out=$(pool/redmain-send "$sha" "server/a.test.ts" - <<<"other log") && [[ $out == *"already sent"* ]] && [ "$(pool/lung-q-git snapshot pool | jq -r 'select(.body.id|startswith("redmain-")) | .body.id' | wc -l)" = 1 ] && ran_case || fail "a re-run for the same red commit posted a second item: $out"
# the log tail is bounded; stdin works as the log
head -c 60000 /dev/zero | tr '\0' 'z' | pool/redmain-send fedcba9 "t" - >/dev/null
[ "$(pool/lung-q-git snapshot pool | jq -r 'select(.body.id=="redmain-fedcba9") | .body.intent' | tr -cd z | wc -c)" = 20000 ] && ran_case || fail "the log tail is not the last 20000 bytes"
if pool/redmain-send "main" t "$T/log" 2>/dev/null; then fail "a ref name was accepted as the commit"; fi
ran_case
ran_done test_redmain_send
echo "tier1: redmain-send: one item per red commit, evidence verbatim and bounded, a re-run posts nothing: ok"
