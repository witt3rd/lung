#!/usr/bin/env bash
# The footprint gate, process half (Tier 2; ~10 s: it parks real processes): what one idle agent and one tool-using agent cost in resident memory.
# The pure and allocation numbers (m1-m5) are in scripts/fgate.sh (Tier 1). Same rules: the baseline (scripts/footprint-slow-baseline.txt) is the last
# measurement and may only fall; the budget (the owner-adopted yardstick) is a ceiling for the number and for its baseline.
#   scripts/fgate-slow.sh [--selftest] [--update] [--baseline PATH] [--from FILE]
#   m6  PSS-anon of a parked `lung-agent` (waiting in a model call; mock model), kB: the MIN of 3 processes (the PSS the process itself owns:
#       the shared 53 MB of binary text is not an agent's cost)                                           budget 14.5 MB   tolerance 15% (observed 12.0-14.1 MB)
#   m7  extra PSS of one tool-using agent, kB: the bwrap and python guest processes under an agent mid-strike   budget 16 MB   tolerance 15%
set -euo pipefail
cd "$(dirname "$0")/.."
#       key                budget(kB)  tolerance%
KEYS="  m6_idle_pss_anon_kb  14848      15
        m7_tool_pss_kb       16384      15"
mode=gate; base=scripts/footprint-slow-baseline.txt; from=
while [ $# -gt 0 ]; do
  case $1 in --selftest) mode=selftest;; --update) mode=update;; --baseline) base=$2; shift;; --from) from=$2; shift;;
    *) echo "usage: fgate-slow.sh [--selftest|--update] [--baseline PATH] [--from FILE]" >&2; exit 2;; esac; shift
done
die() { echo "fgate-slow: $*" >&2; exit 1; }
T=$(mktemp -d); pids=()
cleanup() { for p in "${pids[@]}"; do kill "$p" 2>/dev/null || true; done; rm -rf "$T"; }   # only processes this script started
trap cleanup EXIT

if [ -n "$from" ]; then cp "$from" "$T/m"; else
  lake build lung-agent >/dev/null 2>&1 || die "build failed"
  source scripts/mock-serve.sh
  agent=.lake/build/bin/lung-agent
  # start AGENT_ARGS in the background against a mock that holds every reply for 20 s; sets $ap (the agent's pid) and $srv
  park() {
    MOCK_LOG=/dev/null mock_serve "$1"; pids+=("$srv")
    # env -i: the agent reads dozens of LUNG_* knobs (profile, role, limits, ...): an ambient one is an input of the number (PATH is kept: the python tool and bwrap are found on it)
    env -i PATH="$PATH" LC_ALL=C HOME="$T/hm" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000000 \
      LUNG_JOURNAL="$T/j.$RANDOM" LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/py.$RANDOM" "$agent" go >/dev/null 2>&1 & ap=$!; pids+=("$ap")
  }
  field() { awk -v f="$2:" '$1 == f {print $2}' "/proc/$1/smaps_rollup"; }
  stop() { kill "$ap" "$srv" 2>/dev/null || true; wait "$ap" "$srv" 2>/dev/null || true; }
  best=
  for _ in 1 2 3; do
    park '{"delay_ms":20000,"replies":["pong"]}'; sleep ${PARK_SLEEP:-1.5}
    v=$(field "$ap" Pss_Anon); [ -n "$v" ] || die "no smaps_rollup for the parked agent"
    [ -z "$best" ] || [ "$v" -lt "$best" ] && best=$v; stop
  done
  echo "m6_idle_pss_anon_kb $best" > "$T/m"
  # m7: an agent mid-strike (python in bwrap sleeping): the PSS of everything below it
  park '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"import time; time.sleep(20)"}}]},"done"]}'
  sum=0; for _ in $(seq 40); do
    sleep 0.25; kids=$(pstree -pT "$ap" 2>/dev/null | grep -o '([0-9]*)' | tr -d '()' | grep -vx "$ap" || true)
    sum=0; for c in $kids; do v=$(field "$c" Pss 2>/dev/null || true); sum=$((sum + ${v:-0})); done
    [ "$sum" -gt 1000 ] && break
  done
  stop
  [ "$sum" -gt 1000 ] || die "no python guest appeared under the agent (is bwrap usable here?)"
  echo "m7_tool_pss_kb $sum" >> "$T/m"
fi
val() { awk -v k="$2" '$1 == k {print $2}' "$1"; }
evaluate() {
  local meas=$1 bl=$2 bad=0 k budget tol m b
  while read -r k budget tol; do
    [ -n "$k" ] || continue; m=$(val "$meas" "$k"); b=$(val "$bl" "$k")
    [ -n "$m" ] || { echo "fgate-slow: $k: not measured" >&2; bad=1; continue; }
    [ -n "$b" ] || { echo "fgate-slow: $k: no baseline in $bl (create it with --update)" >&2; bad=1; continue; }
    [ "$m" -le "$budget" ] || { echo "fgate-slow: $k $m kB is over the budget $budget kB" >&2; bad=1; }
    [ "$b" -le "$budget" ] || { echo "fgate-slow: $k: the baseline $b kB is over the budget $budget kB (a baseline may only fall)" >&2; bad=1; }
    if awk -v m="$m" -v b="$b" -v t="$tol" 'BEGIN{exit !(m > b * (1 + t / 100))}'; then echo "fgate-slow: $k rose: $m kB > baseline $b kB (tolerance ${tol}%)" >&2; bad=1; fi
  done <<<"$KEYS"
  return $bad
}
echo "footprint slow: m6 idle agent $(val "$T/m" m6_idle_pss_anon_kb) kB PSS-anon (min of 3; budget 14848), m7 tool-using agent +$(val "$T/m" m7_tool_pss_kb) kB PSS (budget 16384)"
if [ "$mode" = update ]; then
  if [ -f "$base" ]; then evaluate "$T/m" "$base" 2>/dev/null || die "a number rose (or is over budget): refusing to write; --update only lowers the baseline"; fi
  { echo "# idle and per-tool-agent resident memory (scripts/fgate-slow.sh), kB; may only FALL; written only by 'scripts/fgate-slow.sh --update', which never raises."
    while read -r k budget tol; do [ -n "$k" ] || continue; m=$(val "$T/m" "$k"); b=$(val "$base" "$k" 2>/dev/null || true); { [ -z "$b" ] || [ "$m" -lt "$b" ]; } && b=$m; echo "$k $b"; done <<<"$KEYS"; } > "$T/out"
  cp "$T/out" "$base"; echo "fgate-slow: baseline written: $base"; exit 0
fi
[ -f "$base" ] || die "no baseline $base (create it with --update)"
evaluate "$T/m" "$base" || die "the footprint gate (slow half) FAILED"
echo "footprint slow: ok"
if [ "$mode" = selftest ]; then
  bump() { awk -v k="$2" -v d="$3" '$1 == k {$2 = $2 + d} {print $1, $2}' "$1"; }
  cp "$T/m" "$T/fixed"; evaluate "$T/m" "$T/fixed" >/dev/null 2>&1 || die "selftest: a measurement against itself failed"
  bump "$T/m" m6_idle_pss_anon_kb 3000 > "$T/fat"; evaluate "$T/fat" "$T/fixed" >/dev/null 2>&1 && die "selftest: an idle agent 3 MB fatter was accepted"
  bump "$T/m" m7_tool_pss_kb 3000 > "$T/fat"; evaluate "$T/fat" "$T/fixed" >/dev/null 2>&1 && die "selftest: a tool-using agent 3 MB fatter was accepted"
  awk '$1 == "m6_idle_pss_anon_kb" {$2 = 14849} {print $1, $2}' "$T/m" > "$T/over"; evaluate "$T/over" "$T/over" >/dev/null 2>&1 && die "selftest: m6 over its budget was accepted"
  echo "footprint slow: selftest ok"
fi
