#!/usr/bin/env bash
# Offline test (mock model): the agent's system text carries the AGENTS.md files stacked along the path tree, outermost first
# (nested ones below the workspace are NOT preloaded), and the skills found along the same path with the closest winning a
# name collision, listed by name, description and jail location only (progressive disclosure).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/root/proj/sub" "$T/root/.agents/skills/alpha" "$T/root/.agents/skills/beta" "$T/root/proj/.agents/skills/alpha" "$T/root/proj/.claude/skills/gamma"
echo "OUTER-RULE" > "$T/root/AGENTS.md"; echo "INNER-RULE" > "$T/root/proj/AGENTS.md"; echo "NESTED-RULE" > "$T/root/proj/sub/AGENTS.md"
printf -- '---\nname: alpha\ndescription: outer alpha\n---\nbody\n' > "$T/root/.agents/skills/alpha/SKILL.md"
printf -- '---\nname: alpha\ndescription: inner alpha wins\n---\nbody\n' > "$T/root/proj/.agents/skills/alpha/SKILL.md"
printf -- '---\nname: beta\ndescription: >-\n  folded beta\n  description\n---\nbody\n' > "$T/root/.agents/skills/beta/SKILL.md"
printf -- '---\nname: gamma\ndescription: "quoted gamma"\n---\nbody\n' > "$T/root/proj/.claude/skills/gamma/SKILL.md"
MOCK_LOG=/dev/null mock_serve '{"replies": ["ok"]}'
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j" LUNG_CALLS_PER_HOUR=1000 \
  LUNG_PYTHON=1 LUNG_WORKDIR="$T/root/proj" LUNG_PY_STATE="$T/state" timeout 60 .lake/build/bin/lung-agent "Hi." > "$T/out" 2>&1 || true
sys=$(python3 -c "
import json,sys
for l in open('$T/j'):
    d=json.loads(l)
    if d.get('k')=='put' and d['h']==0: print(d['t']); break")
check() { grep -q -- "$1" <<<"$sys" && ran_case || { echo "tier1: instructions: missing '$1'" >&2; printf '%s\n' "$sys" | sed -n 1,60p >&2; exit 1; }; }
check "OUTER-RULE"; check "INNER-RULE"; check "inner alpha wins"; check "folded beta description"; check "quoted gamma"
check "/tmp/skills/alpha/SKILL.md"   # hermetic-ok: the jail's own /tmp/skills mount (a path inside bwrap), not the host's
grep -q "NESTED-RULE" <<<"$sys" && { echo "tier1: a nested AGENTS.md was preloaded" >&2; exit 1; }
grep -q "outer alpha" <<<"$sys" && { echo "tier1: the outer alpha was not overridden" >&2; exit 1; }
# order: outer before inner
o=$(grep -n "OUTER-RULE" <<<"$sys" | sed -n 1p | cut -d: -f1); i=$(grep -n "INNER-RULE" <<<"$sys" | sed -n 1p | cut -d: -f1)
[ "$o" -lt "$i" ] && ran_case || { echo "tier1: AGENTS.md files are not outermost first" >&2; exit 1; }
ran_done test_instructions
echo "instructions: AGENTS.md stacked outermost first, nested not preloaded, skills discovered along the path (closest wins): ok"
