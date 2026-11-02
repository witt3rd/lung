#!/usr/bin/env bash
# Offline test (mock model): the agent's system text carries the AGENTS.md files stacked along the path tree, outermost first
# (nested ones below the workspace are NOT preloaded), and the skills found along the same path with the closest winning a
# name collision, listed by name, description and jail location only (progressive disclosure).
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/root/proj/sub" "$T/root/.agents/skills/alpha" "$T/root/.agents/skills/beta" "$T/root/proj/.agents/skills/alpha" "$T/root/proj/.claude/skills/gamma"
echo "OUTER-RULE" > "$T/root/AGENTS.md"; echo "INNER-RULE" > "$T/root/proj/AGENTS.md"; echo "NESTED-RULE" > "$T/root/proj/sub/AGENTS.md"
printf -- '---\nname: alpha\ndescription: outer alpha\n---\nbody\n' > "$T/root/.agents/skills/alpha/SKILL.md"
printf -- '---\nname: alpha\ndescription: inner alpha wins\n---\nbody\n' > "$T/root/proj/.agents/skills/alpha/SKILL.md"
printf -- '---\nname: beta\ndescription: >-\n  folded beta\n  description\n---\nbody\n' > "$T/root/.agents/skills/beta/SKILL.md"
printf -- '---\nname: gamma\ndescription: "quoted gamma"\n---\nbody\n' > "$T/root/proj/.claude/skills/gamma/SKILL.md"
port=$((23000 + RANDOM % 1000))
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" '{"replies": ["ok"]}' & srv=$!
sleep 1
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j" LUNG_CALLS_PER_HOUR=1000 \
  LUNG_PYTHON=1 LUNG_WORKDIR="$T/root/proj" LUNG_PY_STATE="$T/state" timeout 60 .lake/build/bin/lung-agent "Hi." > "$T/out" 2>&1 || true
sys=$(python3 -c "
import json,sys
for l in open('$T/j'):
    d=json.loads(l)
    if d.get('k')=='put' and d['h']==0: print(d['t']); break")
check() { printf '%s' "$sys" | grep -q -- "$1" || { echo "tier1: instructions: missing '$1'" >&2; printf '%s\n' "$sys" | head -60 >&2; exit 1; }; }
check "OUTER-RULE"; check "INNER-RULE"; check "inner alpha wins"; check "folded beta description"; check "quoted gamma"
check "/tmp/skills/alpha/SKILL.md"
printf '%s' "$sys" | grep -q "NESTED-RULE" && { echo "tier1: a nested AGENTS.md was preloaded" >&2; exit 1; }
printf '%s' "$sys" | grep -q "outer alpha" && { echo "tier1: the outer alpha was not overridden" >&2; exit 1; }
# order: outer before inner
o=$(printf '%s' "$sys" | grep -n "OUTER-RULE" | head -1 | cut -d: -f1); i=$(printf '%s' "$sys" | grep -n "INNER-RULE" | head -1 | cut -d: -f1)
[ "$o" -lt "$i" ] || { echo "tier1: AGENTS.md files are not outermost first" >&2; exit 1; }
echo "instructions: AGENTS.md stacked outermost first, nested not preloaded, skills discovered along the path (closest wins): ok"
