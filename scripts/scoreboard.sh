#!/usr/bin/env bash
# The scoreboard (decision 0047, docs/roadmap-to-vbm.md section 3; the floor is decision 0064): how lung stands against VBM, per shipped binary, and how much its changes overlap. ONE command, no arguments to read:
#   scripts/scoreboard.sh            print the table and the overlap lists
#   scripts/scoreboard.sh --check    exit 1 if any binary's UNSPECIFIED MASS rose against scripts/scoreboard-baseline.txt (a floor that only falls) or its deciding mass is above 0; it first runs the --selftest
#   scripts/scoreboard.sh --write    record improvements (and new binaries) in the baseline; it never records a higher unspecified mass, and always banks deciding 0
#   scripts/scoreboard.sh --selftest the decision functions on synthetic numbers, each shown able to fail (no build): a planted rise of unspecified mass fails, a deletion of spec mass with it unchanged PASSES, a rise of deciding mass fails
# A binary's numbers are scripts/ClosureGate.lean over that binary's own entry (the gate had only ever been pointed at lung-agent). The FLOOR is (a) deciding mass 0 and (b) the ABSOLUTE UNSPECIFIED MASS: refined + handler +
# boundary + UNVERIFIED expression nodes (what the gate counts as not specified; the toolchain, the C substrate and the guest are outside it), lower is better. The specified share (spec / executed) is REPORTED, never a floor:
# deleting verified code shrinks the numerator and the denominator together and the share falls (decision 0064). The overlap lists are REPORTED, not gated: the files written by more than 5% of the last 150 commits
# (aggregates), and the dependencies named by more than 20% of the test scripts (hubs). Measurement only: this decides nothing but whether a floor held.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
base=scripts/scoreboard-baseline.txt; mode=${1:-}
# The floor, as two pure decisions over typed numbers (the --selftest shows each can fail).
# held UNSPEC DECIDING FLOOR : the unspecified mass did not rise above its floor ("-" = no floor yet) and the deciding mass is 0
held() { { [ "$3" = - ] || [ "$1" -le "$3" ]; } && [ "$2" -eq 0 ]; }
# banked NEW OLD : what --write records for the unspecified mass: the lower of the two ("-" = no floor yet), never a rise
banked() { if [ "$2" = - ] || [ "$1" -le "$2" ]; then echo "$1"; else echo "$2"; fi; }
selftest() {
  local bad=0 t
  t() { if "${@:2}"; then [ "$1" = pass ] || { echo "scoreboard selftest: $2 ${*:3} passed but must fail" >&2; bad=1; }; else [ "$1" = fail ] || { echo "scoreboard selftest: $2 ${*:3} failed but must pass" >&2; bad=1; }; fi; }
  t pass held 1000 0 1000        # at the floor
  t pass held 900 0 1000         # an improvement
  t pass held 900 0 -            # a new binary has no floor yet
  t fail held 1001 0 1000        # a planted regression of unspecified mass
  t fail held 1000 1 1000        # a rise of deciding mass
  t fail held 900 7 1000         # an improvement does not buy deciding mass
  # a deletion of spec mass with the unspecified mass equal: 70 spec of 100 executed (30 unspecified) becomes 60 of 90 (still 30). The old ratio floor failed it (60 * 100 < 70 * 90); the absolute floor passes it.
  local s0=70 t0=100 s1=60 t1=90
  [ $((s1 * t0)) -lt $((s0 * t1)) ] || { echo "scoreboard selftest: the old ratio floor would not have failed the deletion (vacuous)" >&2; bad=1; }
  t pass held $((t1 - s1)) 0 $((t0 - s0))
  t fail held $((t1 - s1 + 1)) 0 $((t0 - s0))
  [ "$(banked 900 1000)" = 900 ] && [ "$(banked 1100 1000)" = 1000 ] && [ "$(banked 900 -)" = 900 ] || { echo "scoreboard selftest: --write banks a rise or fails to bank a fall" >&2; bad=1; }
  return $bad
}
if [ "$mode" = --selftest ]; then selftest && { echo "scoreboard: selftest ok"; exit 0; }; exit 1; fi
if [ "$mode" = --check ]; then selftest || exit 1; fi
# name  module  entry : each shipped binary, by the module its executable's main lives in
entries=("lung-agent Lung.CoreMain main" "lung-orchestrate Lung.OrchestrateMain Lung.OrchestrateMain.main" "lung-dispatch Lung.DispatchMain Lung.DispatchMain.main" "lung-queue Lung.PoolQueue Lung.PoolQueue.main" "lung-work Lung.WorkMain Lung.WorkMain.main" "lung-serve Lung.ServeMain Lung.ServeMain.main" "lung-protected Lung.ProtectedMain Lung.ProtectedMain.main")
declare -A bun
if [ -f "$base" ]; then while read -r n u _; do [ -z "${n:-}" ] || [[ $n == \#* ]] || bun[$n]=$u; done < "$base"; fi
printf '%-18s %12s %10s %10s %10s\n' binary "unspecified" "deciding" "(floor)" "share"
fail=0; declare -A nun
for e in "${entries[@]}"; do read -r n m en <<<"$e"
  line=$(mise exec -- lake env lean --run scripts/ClosureGate.lean --module "$m" --entry "$en" 2>&1 | grep -E '^closure gate: spec [0-9]' | head -1)
  [ -n "$line" ] || { echo "scoreboard: no measurement for $n ($m)" >&2; exit 2; }
  sh=$(sed -E 's/.*specified share ([0-9.]+)%.*/\1/' <<<"$line")   # reported only
  u=$(sed -E 's/.*\| unspecified ([0-9]+) \(floor.*/\1/' <<<"$line")
  d=$(sed -E 's/.*deciding ([0-9]+) \(.*/\1/' <<<"$line")
  nun[$n]=$u
  fl=${bun[$n]:--}
  mark=""; held "$u" "$d" "$fl" || { mark="  BELOW FLOOR"; fail=1; }
  printf '%-18s %12s %10s %10s %9s%%%s\n' "$n" "$u" "$d" "$fl" "$sh" "$mark"
done
echo; echo "overlap (reported, not gated):"
echo "  aggregates: files written by more than 5% of the last 150 commits"
git log -n 150 --name-only --pretty=format: | grep -v '^$' | sort | uniq -c | sort -rn | awk '$1 > 7 {printf "    %4.1f%%  %s\n", $1 / 150 * 100, $2}' | head -10
echo "  hubs: dependencies named by more than 20% of the test scripts (scripts/tests-map.txt)"
total=$(grep -c '^scripts/test_' scripts/tests-map.txt || true)
grep '^scripts/test_' scripts/tests-map.txt | sed 's/^[^:]*: *//' | tr ' ' '\n' | grep -v '^$' | sort | uniq -c | sort -rn | awk -v t="$total" '$1 > t * 0.2 {printf "    %4.1f%%  %s\n", $1 / t * 100, $2}' | head -8
if [ "$mode" = --write ]; then
  { echo "# name  unspecified-mass(refined+handler+boundary+UNVERIFIED expression nodes; lower is better)  deciding-nodes(always 0)   (a floor: it moves only toward better; decision 0064; scripts/scoreboard.sh --write)"
    for e in "${entries[@]}"; do read -r n _ <<<"$e"; echo "$n $(banked "${nun[$n]}" "${bun[$n]:--}") 0"; done; } > "$base"; echo; echo "scoreboard: baseline written ($base)"
fi
if [ "$mode" = --check ] && [ "$fail" = 1 ]; then echo "scoreboard: a binary fell below its floor" >&2; exit 1; fi
exit 0
