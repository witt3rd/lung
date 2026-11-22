#!/usr/bin/env bash
# The scoreboard (decision 0047, docs/roadmap-to-vbm.md section 3; the floor is decision 0064): how lung stands against VBM, per shipped binary, and how much its changes overlap. ONE command, no arguments to read:
#   scripts/scoreboard.sh            print the table and the overlap lists
#   scripts/scoreboard.sh --check-mass  the same check WITHOUT the executable sizes: what every landing runs. Sizes are a RELEASE property (an exact byte count that every landing moves made every landing collide on the baseline files), so only --check (the release candidate) enforces them.
#   scripts/scoreboard.sh --check    exit 1 if any binary's UNSPECIFIED MASS rose against its file scripts/scoreboard/<binary>.txt (a floor that only falls) or its deciding mass is above 0; it first runs the --selftest
#   scripts/scoreboard.sh --write    record improvements (and new binaries) in the binary's own file, touching only the files that changed; it never records a higher unspecified mass, and always banks deciding 0
#   scripts/scoreboard.sh --selftest the decision functions on synthetic numbers, each shown able to fail (no build): a planted rise of unspecified mass fails, a deletion of spec mass with it unchanged PASSES, a rise of deciding mass fails
# The SIZE of each shipped executable is a second metric, `exe-bytes-<name>` (unit bytes, lower is better): the byte size of `.lake/build/bin/<name>`, an exact integer read by `stat`. It has the same kind of floor (the fourth column of its baseline file; it only falls; --write banks a fall and never a rise).
# A binary that is not built is a typed refusal of that metric (printed as `refused`, red under --check, never recorded as zero or as a floor). docs/scorecard.md says why the size is measured.
# A binary's numbers are scripts/ClosureGate.lean over that binary's own entry (the gate had only ever been pointed at lung-agent). The FLOOR is (a) deciding mass 0 and (b) the ABSOLUTE UNSPECIFIED MASS: refined + handler +
# boundary + UNVERIFIED expression nodes (what the gate counts as not specified; the toolchain, the C substrate and the guest are outside it), lower is better. The specified share (spec / executed) is REPORTED, never a floor:
# deleting verified code shrinks the numerator and the denominator together and the share falls (decision 0064). The overlap lists are REPORTED, not gated: the files written by more than 5% of the last 150 commits
# (aggregates), and the dependencies named by more than 20% of the test scripts (hubs). Measurement only: this decides nothing but whether a floor held.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
# One baseline file per binary (factor for disjointness: a landing that re-banks one binary edits one file; a new binary adds a file, nothing shared is edited). A file holds `#` comment lines (the recorded reasons) and one data line: name unspecified deciding exe-bytes.
basedir=scripts/scoreboard; mode=${1:-}
# The floor, as two pure decisions over typed numbers (the --selftest shows each can fail).
# held UNSPEC DECIDING FLOOR : the unspecified mass did not rise above its floor ("-" = no floor yet) and the deciding mass is 0
held() { { [ "$3" = - ] || [ "$1" -le "$3" ]; } && [ "$2" -eq 0 ]; }
# within BYTES FLOOR : the executable did not grow past its floor ("-" = no floor yet)
within() { [ "$2" = - ] || [ "$1" -le "$2" ]; }
# exe_bytes PATH : the exact size of a built executable; a missing file is a refusal (status 1, nothing on stdout), never a zero
exe_bytes() { [ -f "$1" ] || return 1; stat -c %s "$1"; }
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
  # the size metric: a binary larger than its floor is red, at or under it is green; a missing binary is refused, not zero
  t pass within 2000 2000; t pass within 1999 2000; t pass within 5 -; t fail within 2001 2000
  local tmp; tmp=$(mktemp -d); trap 'rm -rf "$tmp"' RETURN
  head -c 2000 /dev/zero > "$tmp/exe"
  [ "$(exe_bytes "$tmp/exe")" = 2000 ] || { echo "scoreboard selftest: exe_bytes does not read the exact size" >&2; bad=1; }
  t pass within "$(exe_bytes "$tmp/exe")" 2000      # built at its floor
  head -c 2001 /dev/zero > "$tmp/exe"
  t fail within "$(exe_bytes "$tmp/exe")" 2000      # the planted binary one byte over its floor
  t fail exe_bytes "$tmp/not-built"                 # not built: a refusal
  return $bad
}
if [ "$mode" = --selftest ]; then selftest && { echo "scoreboard: selftest ok"; exit 0; }; exit 1; fi
if [ "$mode" = --check ] || [ "$mode" = --check-mass ]; then selftest || exit 1; fi
# name  module  entry : each shipped binary, by the module its executable's main lives in
entries=("lung-agent Lung.CoreMain main" "lung-orchestrate Lung.OrchestrateMain Lung.OrchestrateMain.main" "lung-dispatch Lung.DispatchMain Lung.DispatchMain.main" "lung-queue Lung.PoolQueue Lung.PoolQueue.main" "lung-work Lung.WorkMain Lung.WorkMain.main" "lung-serve Lung.ServeMain Lung.ServeMain.main" "lung-protected Lung.ProtectedMain Lung.ProtectedMain.main" "lung-judge-report Lung.JudgeReportMain Lung.JudgeReportMain.main" "lung-telemetry Lung.TelemetryShip Lung.TelemetryShip.main")
declare -A bun
declare -A bex
for f in "$basedir"/*.txt; do [ -f "$f" ] || continue; while read -r n u _ x; do [ -z "${n:-}" ] || [[ $n == \#* ]] || { bun[$n]=$u; bex[$n]=${x:--}; }; done < "$f"; done
printf '%-18s %12s %10s %10s %10s\n' binary "unspecified" "deciding" "(floor)" "share"
fail=0; declare -A nun
for e in "${entries[@]}"; do read -r n m en <<<"$e"
  line=$(mise exec -- lake env lean --run scripts/ClosureGate.lean --module "$m" --entry "$en" 2>&1 | grep -E '^closure gate: spec [0-9]' | head -1)
  [ -n "$line" ] || { echo "scoreboard: no measurement for $n ($m)" >&2; exit 2; }
  sh=$(sed -E 's/.*specified share ([0-9.]+)%.*/\1/' <<<"$line")   # reported only
  u=$(sed -E 's/.*\| unspecified ([0-9]+)$/\1/' <<<"$line")
  d=$(sed -E 's/.*deciding ([0-9]+) \(.*/\1/' <<<"$line")
  nun[$n]=$u
  fl=${bun[$n]:--}
  mark=""; held "$u" "$d" "$fl" || { mark="  BELOW FLOOR"; fail=1; }
  printf '%-18s %12s %10s %10s %9s%%%s\n' "$n" "$u" "$d" "$fl" "$sh" "$mark"
done
echo; printf '%-30s %14s %14s\n' "metric (bytes, lower is better)" "size" "(floor)"
declare -A nex
for e in "${entries[@]}"; do read -r n _ <<<"$e"
  fx=${bex[$n]:--}
  if b=$(exe_bytes ".lake/build/bin/$n"); then
    nex[$n]=$b; mark=""; within "$b" "$fx" || { mark="  BELOW FLOOR"; [ "$mode" = --check-mass ] || fail=1; }
    printf '%-30s %14s %14s%s\n' "exe-bytes-$n" "$b" "$fx" "$mark"
  else
    nex[$n]=-; printf '%-30s %14s %14s  REFUSED: not built\n' "exe-bytes-$n" refused "$fx"; [ "$mode" = --check-mass ] || fail=1
  fi
done
echo; echo "overlap (reported, not gated):"
echo "  aggregates: files written by more than 5% of the last 150 commits"
git log -n 150 --name-only --pretty=format: | grep -v '^$' | sort | uniq -c | sort -rn | awk '$1 > 7 {printf "    %4.1f%%  %s\n", $1 / 150 * 100, $2}' | head -10
echo "  hubs: dependencies named by more than 20% of the test scripts (scripts/tests-map.txt)"
total=$(grep -c '^scripts/test_' scripts/tests-map.txt || true)
grep '^scripts/test_' scripts/tests-map.txt | sed 's/^[^:]*: *//' | tr ' ' '\n' | grep -v '^$' | sort | uniq -c | sort -rn | awk -v t="$total" '$1 > t * 0.2 {printf "    %4.1f%%  %s\n", $1 / t * 100, $2}' | head -8
if [ "$mode" = --write ]; then
  mkdir -p "$basedir"
  for e in "${entries[@]}"; do read -r n _ <<<"$e"
    f="$basedir/$n.txt"
    line="$n $(banked "${nun[$n]}" "${bun[$n]:--}") 0 $(if [ "${nex[$n]}" = - ]; then echo "${bex[$n]:--}"; else banked "${nex[$n]}" "${bex[$n]:--}"; fi)"
    if [ -f "$f" ]; then
      [ "$(grep -v '^#' "$f" | grep -v '^$' || true)" = "$line" ] && continue   # unchanged: the file is not touched
      { grep '^#' "$f" || true; echo "$line"; } > "$f.new" && mv "$f.new" "$f"
    else
      { echo "# $n: unspecified-mass(refined+handler+boundary+UNVERIFIED expression nodes; lower is better)  deciding-nodes(always 0)  exe-bytes(size of .lake/build/bin/$n; lower is better). A floor: it moves only toward better (decision 0064; scripts/scoreboard.sh --write). Record why a floor is re-banked on purpose as a comment line here."; echo "$line"; } > "$f"
    fi
    echo "scoreboard: baseline written ($f)"
  done
fi
if { [ "$mode" = --check ] || [ "$mode" = --check-mass ]; } && [ "$fail" = 1 ]; then echo "scoreboard: a binary fell below its floor (or an executable is not built)" >&2; exit 1; fi
exit 0
