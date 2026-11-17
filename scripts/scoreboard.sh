#!/usr/bin/env bash
# The scoreboard (decision 0047, docs/roadmap-to-vbm.md section 3): how lung stands against VBM, per shipped binary, and how much its changes overlap. ONE command, no arguments to read:
#   scripts/scoreboard.sh            print the table and the overlap lists
#   scripts/scoreboard.sh --check    exit 1 if any binary's specified share fell or its deciding glue rose against scripts/scoreboard-baseline.txt (a floor that only moves up)
#   scripts/scoreboard.sh --write    record improvements (and new binaries) in the baseline; it never records a worse number
# A binary's numbers are scripts/ClosureGate.lean over that binary's own entry (the gate had only ever been pointed at lung-agent): spec / handler / unverified mass in expression nodes, the code that decides
# outside the spec, and the specified share. The overlap lists are REPORTED, not gated: the files written by more than 5% of the last 150 commits (aggregates), and the dependencies named by more than 20% of the
# test scripts (hubs). Measurement only: this decides nothing but whether a floor held.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
base=scripts/scoreboard-baseline.txt; mode=${1:-}
# name  module  entry : each shipped binary, by the module its executable's main lives in
entries=("lung-agent Lung.CoreMain main" "lung-orchestrate Lung.OrchestrateMain Lung.OrchestrateMain.main" "lung-dispatch Lung.DispatchMain Lung.DispatchMain.main" "lung-queue Lung.PoolQueue Lung.PoolQueue.main" "lung-work Lung.WorkMain Lung.WorkMain.main" "lung-serve Lung.ServeMain Lung.ServeMain.main" "lung-protected Lung.ProtectedMain Lung.ProtectedMain.main")
declare -A bshare bdec
if [ -f "$base" ]; then while read -r n s d _; do [ -z "${n:-}" ] || [[ $n == \#* ]] || { bshare[$n]=$s; bdec[$n]=$d; }; done < "$base"; fi
printf '%-18s %10s %12s %10s\n' binary "specified" "deciding" "(floor)"
fail=0; declare -A nshare ndec
for e in "${entries[@]}"; do read -r n m en <<<"$e"
  line=$(mise exec -- lake env lean --run scripts/ClosureGate.lean --module "$m" --entry "$en" 2>&1 | grep -E '^closure gate: spec [0-9]' | head -1)
  [ -n "$line" ] || { echo "scoreboard: no measurement for $n ($m)" >&2; exit 2; }
  s=$(sed -E 's/.*specified share ([0-9.]+)%.*/\1/' <<<"$line" | awk '{printf "%d", $1 * 100 + 0.5}')   # hundredths of a percent
  d=$(sed -E 's/.*deciding ([0-9]+) \(.*/\1/' <<<"$line")
  nshare[$n]=$s; ndec[$n]=$d
  fl="-"; [ -z "${bshare[$n]:-}" ] || fl="${bshare[$n]}/${bdec[$n]}"
  mark=""; if [ -n "${bshare[$n]:-}" ]; then { [ "$s" -ge "${bshare[$n]}" ] && [ "$d" -le "${bdec[$n]}" ]; } || { mark="  BELOW FLOOR"; fail=1; }; fi
  printf '%-18s %9s%% %12s %10s%s\n' "$n" "$(awk -v s="$s" 'BEGIN{printf "%.2f", s/100}')" "$d" "$fl" "$mark"
done
echo; echo "overlap (reported, not gated):"
echo "  aggregates: files written by more than 5% of the last 150 commits"
git log -n 150 --name-only --pretty=format: | grep -v '^$' | sort | uniq -c | sort -rn | awk '$1 > 7 {printf "    %4.1f%%  %s\n", $1 / 150 * 100, $2}' | head -10
echo "  hubs: dependencies named by more than 20% of the test scripts (scripts/tests-map.txt)"
total=$(grep -c '^scripts/test_' scripts/tests-map.txt || true)
grep '^scripts/test_' scripts/tests-map.txt | sed 's/^[^:]*: *//' | tr ' ' '\n' | grep -v '^$' | sort | uniq -c | sort -rn | awk -v t="$total" '$1 > t * 0.2 {printf "    %4.1f%%  %s\n", $1 / t * 100, $2}' | head -8
if [ "$mode" = --write ]; then
  { echo "# name  specified-share(hundredths of a percent)  deciding-nodes   (a floor: it moves only toward better; scripts/scoreboard.sh --write)"
    for e in "${entries[@]}"; do read -r n _ <<<"$e"; s=${nshare[$n]}; d=${ndec[$n]}
      [ -z "${bshare[$n]:-}" ] || { [ "${bshare[$n]}" -le "$s" ] || s=${bshare[$n]}; [ "${bdec[$n]}" -ge "$d" ] || d=${bdec[$n]}; }
      echo "$n $s $d"; done; } > "$base"; echo; echo "scoreboard: baseline written ($base)"
fi
if [ "$mode" = --check ] && [ "$fail" = 1 ]; then echo "scoreboard: a binary fell below its floor" >&2; exit 1; fi
exit 0
