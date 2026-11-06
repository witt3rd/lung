#!/usr/bin/env bash
# Tier 1: AGENTS.md and docs/worker-brief.md agree with the tooling they name. Every scripts/ or docs/ path either file mentions must exist (a line marked
# "(coming)" may name one that does not exist yet); each gate, script and rule the practice rests on must be mentioned (AGENTS.md all of them, the brief its
# subset); the check can fail (negative self-test: a reference to a missing script, a missing required mention and a "(coming)" mark are each judged right).
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
fail() { echo "tier1: agents-md: $*" >&2; exit 1; }

# refs FILE: the scripts/ and docs/ paths named on lines not marked (coming), one per line, sorted. A glob or a <placeholder> is not a path.
refs() { grep -v '(coming)' "$1" | grep -oE '(scripts|docs)/[A-Za-z0-9_./*<>-]+' | grep -vE '[*<>]' | sed 's/[./]*$//' | sort -u || true; }
# missing FILE: the referenced paths that do not exist
missing() { local r; for r in $(refs "$1"); do [ -e "$r" ] || echo "$r"; done; }
# lacks FILE NEEDLE...: the needles (fixed strings) FILE does not contain
lacks() { local f=$1 n; shift; for n in "$@"; do grep -qiF -- "$n" "$f" || echo "$n"; done; }

common=(scripts/wt scripts/land-direct scripts/tier1.sh scripts/lint-determinism.sh scripts/tier2-watchdog.sh scripts/regen-baselines.sh scripts/ClosureGate.lean
        scripts/certify.py "specified share" "Task-ID:" "Agent-Run:" "Base-Certificate" "LC_ALL=C" "(coming)" "pkill -f" "sorry" "150 lines" "45 min"
        "OFF" "never merge" "wt merge" "force-push" "--hold" "freeze" "A boundary never decides" "spec PR lands first" "deciding-code detector" "--write")
agents_only=(scripts/tier2.sh scripts/tier2-revert.sh scripts/protected-set.sh scripts/gate-diff-improving.sh scripts/baseline-monotone.py scripts/baseline-approvals.txt
        scripts/generated-paths.txt docs/worktrees.md docs/worker-brief.md "Topology A" "Feature-Flag:" "expand-and-contract" "Conventional Commits" "zero human")

# 1. The real files.
for f in AGENTS.md docs/worker-brief.md; do
  [ -f "$f" ] && ran_case || fail "$f is missing"
  m=$(missing "$f"); [ -z "$m" ] && ran_case || fail "$f references a path that does not exist (mark the line (coming) if it lands later): $(echo $m)"
done
# the brief is imperative and shorter; its own wording for the two places it differs ("spec first", the lander)
brief=(scripts/wt scripts/land-direct scripts/tier1.sh scripts/lint-determinism.sh scripts/tier2-watchdog.sh scripts/regen-baselines.sh scripts/ClosureGate.lean scripts/certify.py
       "specified share" "Task-ID:" "Agent-Run:" "Base-Certificate" "LC_ALL=C" "(coming)" "pkill -f" "sorry" "150 lines" "45 minutes" "OFF" "never merge" "wt merge"
       "force-push" "--hold" "frozen" "A boundary never decides" "spec PR lands before" "deciding-code detector" "--write")
l=$(lacks AGENTS.md "${common[@]}" "${agents_only[@]}"); [ -z "$l" ] && ran_case || fail "AGENTS.md does not mention: $(echo $l)"
l=$(lacks docs/worker-brief.md "${brief[@]}"); [ -z "$l" ] && ran_case || fail "docs/worker-brief.md does not mention: $(echo $l)"
# every script the brief names is one AGENTS.md names too (no second, drifting list)
d=$(comm -13 <({ refs AGENTS.md; grep '(coming)' AGENTS.md | grep -oE 'scripts/[A-Za-z0-9_.-]+'; } | sort -u) <(refs docs/worker-brief.md) | grep -v '^docs/worker-brief' || true)
[ -z "$d" ] && ran_case || fail "docs/worker-brief.md names what AGENTS.md does not: $(echo $d)"

# 2. The check can fail.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
printf 'Land with scripts/land-direct and scripts/no-such-script.sh.\n' > "$T/bad.md"
[ "$(missing "$T/bad.md")" = scripts/no-such-script.sh ] && ran_case || fail "a reference to a missing script is not caught"
printf 'Land with scripts/no-such-script.sh (coming).\nSee docs/nothing-here.md.\nAnd scripts/test_*.sh, scripts/<name>, scripts/land-direct.\n' > "$T/mixed.md"
[ "$(missing "$T/mixed.md")" = docs/nothing-here.md ] && ran_case || fail "a (coming) line, a glob or a placeholder is judged wrong: $(missing "$T/mixed.md")"
printf 'only scripts/land-direct is mentioned\n' > "$T/short.md"
[ "$(lacks "$T/short.md" scripts/land-direct scripts/wt)" = scripts/wt ] && ran_case || fail "a missing required mention is not caught"
ran_done test_agents_md
echo "tier1: agents-md: ok"
