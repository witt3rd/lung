#!/usr/bin/env bash
# Tier 1 (pre-landing gate): incremental build, zero warnings, no forbidden tokens, the Lean guards (symbol gate, trust ledger), the real tests. Run from the repo root.
# The ratchet NUMBERS (generated-C counts, footprint, in-place updates, obligation ledger, closure: specified share and handler mass) are measured and PRINTED on every run and never gate it (decision 0022).
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."

# Tier 1 wall time, printed to stderr at exit: one `tier1-time: NAME SECONDSs` line per stage, slowest first, then the total. MEASURED and PRINTED, never gated (decision 0022).
# tstage NAME opens a stage (closing the previous one) at the top of each numbered section: a slow section shows itself. Nothing here decides anything.
tier1_start=$SECONDS; tier1_mark=$tier1_start; tier1_stage='(start)'; tier1_stages=()
tier1_times=${LUNG_TIER1_TIMES:-$HOME/.lung/tier1-times.log}; tier1_head=$(git rev-parse --short HEAD 2>/dev/null || echo none); export tier1_times   # the REAL HOME: section 1d replaces it below, so the durable path is captured here, before that
tstage() { tier1_stages+=("$tier1_stage $((SECONDS - tier1_mark))"); tier1_mark=$SECONDS; tier1_stage=$1; }   # the stage just CLOSED gets the elapsed time; NAME opens the next one
tier1_time_report() {   # the last stage is still open at exit (a refused tool stops the run inside it): close it here
  local line out tmp
  out=$({ for line in ${tier1_stages[@]+"${tier1_stages[@]}"} "$tier1_stage $((SECONDS - tier1_mark))"; do printf '%s\n' "$line"; done; } |
    LC_ALL=C sort -k2,2nr | { while read -r n s; do echo "tier1-time: $n ${s}s"; done; echo "tier1-time: total $((SECONDS - tier1_start)) s"; })
  echo "tier1-time:" >&2; printf '%s\n' "$out" >&2
  # Durable copy: the lander discards Tier 1 stderr. The same lines, one block per run, a header first; a failed write is ignored (never the exit status) and the file is kept bounded.
  if mkdir -p "$(dirname "$tier1_times")" 2>/dev/null; then   # an `if`, not `a && b`: a failing left side of && is exempt from errexit, one in a list is not
    { printf 'tier1-times: %s host=%s head=%s exit=%s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$(hostname -s)" "$tier1_head" "${tier1_rc:-0}"
      printf '%s\n' "$out"; } >>"$tier1_times" 2>/dev/null
    [ "$(wc -l <"$tier1_times" 2>/dev/null || echo 0)" -le 2000 ] ||
      { tmp=$(mktemp "${tier1_times}.XXXXXX" 2>/dev/null) && tail -n 1000 "$tier1_times" >"$tmp" && mv -f "$tmp" "$tier1_times"; } || :
  fi 2>/dev/null
}
tier1_rc=0
tier1_time_end() { local rc=$?; rm -rf "$run"; tier1_rc=$rc; tier1_time_report; }   # the exit trap: the run's private scratch goes FIRST, as before, then the table (both on every exit, failure included)

# RAN-EVIDENCE (docs/decisions/0016-ran-evidence.md): a gate or self-test that never ran must not pass. Every test script ends with `ran: NAME: N cases` (N > 0); scripts/run-tests-parallel.sh FAILS a script without it, and a refused
# tool, a SKIPPED check or a stop by a guard is a failure, never a pass (scripts/ran-evidence.sh; the shared negative test is scripts/test_ran_evidence.sh). The serial gates below stop the run on a refused tool (set -e).
[ "$(grep -c '^ran_done()' scripts/lib-ran.sh)" = 1 ] || { echo "tier1: scripts/lib-ran.sh does not define ran_done" >&2; exit 1; }
[ "$(grep -c '^must_fail()' scripts/lib-ran.sh)" = 1 ] || { echo "tier1: scripts/lib-ran.sh does not define must_fail" >&2; exit 1; }
[ "$(grep -c '^  check-dir)' scripts/ran-evidence.sh)" = 1 ] || { echo "tier1: scripts/ran-evidence.sh does not define check-dir" >&2; exit 1; }
# One private scratch directory per run, removed on exit (also on failure), and exported as TMPDIR so every mktemp below (and in every test script) lands in it.
# Many workers and the lander run Tier 1 on one machine at the same time: a fixed path outside it (/tmp/x.journal) is shared state, and two runs collide on it
# (a flaky "the fleet depth guard is missing"). scripts/lint-hermetic.sh forbids a fixed /tmp path in a gate or test script.
run=$(mktemp -d "${TMPDIR:-/tmp}/lung-tier1.XXXXXX"); trap 'tier1_time_end' EXIT; export TMPDIR=$run   # one EXIT handler for both: the scratch cleanup below, then the time table


# The independent test scripts (scripts/test_*.sh) run in parallel at the end (scripts/run-tests-parallel.sh): Tier 1 wall time is the longest script, not the sum.
# A test script must use its own temp dirs and bind port 0 (scripts/mock-serve.sh).
# SERIAL group: the tests of the LANDER (scripts/land, scripts/red-check, scripts/tier2-revert.sh) run AFTER the parallel batch, one at a time, never alongside it (a STOPGAP for a load flake
# of main's push 8252118, root-caused and fixed in scripts/test_land.sh; the serial group stays until the cause of a flake is gone, scripts/known-flaky.txt)
serial=(scripts/test_tier2_revert.sh scripts/test_tier2_watchdog.sh)

tstage 1
# 1. Forbidden constructs anywhere in Lean sources (AGENTS.md "What is protected").
#    Comments are allowed to mention them only on lines marked `-- tier1-allow`.
bad=$(grep -rnE '\b(sorry|admit|axiom|unsafe|implemented_by|csimp)\b' \
        --include='*.lean' spec impl | grep -v 'tier1-allow' || true)
if [ -n "$bad" ]; then
  echo "tier1: forbidden construct(s):" >&2; echo "$bad" >&2; exit 1
fi






tstage 1b5
# 1b5. Workflow files are valid (a broken one starts ZERO jobs and CI silently stops): parse + structural step rules, negative self-test inside.
scripts/lint-workflows.py



tstage "1c'"
# 1c''. Pinned libraries (docs/decisions/0015-pinned-library.md): every package of the lake manifest is a line of the protected lock scripts/pinned-libs.lock, and every adopted one is exactly what the lock says
# (rev, checkout HEAD, spec_hash of its spec files); the lock, its tool and its test are in the protected set. The closure gate counts a library as specified only on this same verdict.
scripts/pinned-lib.py fetch   # a cold checkout (the CI runner, a scratch tree) has no packages yet: clone a missing pinned library at the LOCK's rev; verify below judges it, so nothing is trusted
scripts/pinned-lib.py verify
# vbm-json (from c0d7830) compiles LeanJsonSimd with `-include <its own dir>/.lake/packages/vbm-simd/include/vbm_simd.h`, but as a dependency lake puts vbm-simd beside it: link that path to the checkout (an upstream defect of vbm-json's lakefile, trust ledger T35).
mkdir -p .lake/packages/vbm-json/.lake/packages; ln -sfn ../../../vbm-simd .lake/packages/vbm-json/.lake/packages/vbm-simd



tstage 1d
# 1d. From here on, a private HOME. The agent's defaults live under $HOME/.lung (fleet/<project>/queue.journal, py/core, calls.log, chief/...): a test that runs a
# steward or core without naming every one of them would write the REAL ~/.lung, which every concurrent Tier 1 on the machine shares ("journal: another live
# process holds ~/.lung/fleet/1/queue.journal"). Git keeps the caller's global config (identity, HTTPS rewrites) through GIT_CONFIG_GLOBAL; nothing below needs more of HOME.
# ...except mise (the line above is the old claim): `mise exec` under an EMPTY HOME finds no Lean and downloads + installs the toolchain (22 tools, 55 s), 20 tests at once, scripts/task inside a 120 s
# timeout: scripts/test_task.sh failed in parallel and passed alone on the CI runner (Tier 2's nested Tier 1, 2026-11-05). The private HOME gets symlinks to the real mise data, state and cache
# dirs (scripts/test_mise_home.sh checks it). Plain lines only, they are all scripts/gate-diff-improving.sh lets a gate add.
mkdir -p "$HOME/.local/share/mise" "$HOME/.local/state/mise" "$HOME/.cache/mise" "$run/home/.local/share" "$run/home/.local/state" "$run/home/.cache"   # hermetic-ok: the one shared thing, the installed toolchain (mise data/state/cache), found not rebuilt
ln -s "$HOME/.local/share/mise" "$run/home/.local/share/mise"   # hermetic-ok: the one shared thing, the installed toolchain (mise data/state/cache), found not rebuilt
ln -s "$HOME/.local/state/mise" "$run/home/.local/state/mise"   # hermetic-ok: the one shared thing, the installed toolchain (mise data/state/cache), found not rebuilt
ln -s "$HOME/.cache/mise" "$run/home/.cache/mise"   # hermetic-ok: the one shared thing, the installed toolchain (mise data/state/cache), found not rebuilt
mkdir -p "$run/home"; export GIT_CONFIG_GLOBAL=${GIT_CONFIG_GLOBAL:-$HOME/.gitconfig}; export HOME=$run/home   # hermetic-ok: reads the caller's gitconfig, writes nothing

tstage 2
# 2. Build; warningAsError is set in lakefile.toml, so any warning fails.
# The pinned libraries first, alone: on a cold tree vbm-json's link objects name vbm-simd's modules a second way (`@vbm-simd/+VbmSimd.X:o`), and two jobs of one module written at once in one lake run corrupt each other's
# output (a truncated .setup.json, a missing .olean or .c.o: the failed CI runs of d37dbf0 and 5506f77, a lander run on x). Built here, objects included (:static), they are up to date for the one build below.
lake build VbmSimd:static LeanJson:static VbmLlm
lake build Lung LungSpec lung-agent lung-sim lung-check skeleton lung-footprint
tstage 2a
# 2a. The zero-warning mechanism (scripts/check-zero-warning.sh): the option is set; a file with a warning FAILS with the warning's own diagnostic (a refused or missing lake also fails, with another message: that is not a pass); a clean file passes.
scripts/check-zero-warning.sh

tstage 2b
# 2b. The obligation ledger (decision 0007): named theorems exist; proved may only rise, open may only fall. Renders docs/proof-ledger.md.
# (--selftest, one process: the gate can fail -- against a baseline claiming more proved than exist it must reject; check-failure-modes, test 2)
lake env lean --run scripts/LedgerGate.lean --selftest || echo "ledger: reported, not gated"

tstage 2c
# 2c. The quick ratchets (moved here from Tier 2: a PR that raises one must fail BEFORE it merges, not turn main red afterwards). Each has a negative self-test.
#     Every one of these runs in seconds on the .olean/IR the build above just produced; the slow assurance checks (leanchecker, axiom gate, nanoda) stay in Tier 2.
echo "tier1: C substrate symbol gate"
# denied_in DENYLIST: the symbols the substrate objects import that the list denies (empty = clean)
denied_in() { for o in .lake/build/substrate/*.o; do nm -u "$o" | awk '{print $2}' | grep -xFf <(grep -v '^#' "$1") || true; done; }
denied=$(denied_in scripts/symbols.deny)
[ -z "$denied" ] || { echo "tier1: denied symbol(s) imported by the substrate:" >&2; echo "$denied" >&2; exit 1; }
# the gate can fail: a deny list naming a symbol the objects really import must reject them
imported=$(nm -u .lake/build/substrate/http.o | awk '{print $2}' | sed -n 1p)
printf '%s\n' "$imported" > "$run/symbols-impossible.deny"
[ -n "$imported" ] && [ -n "$(denied_in "$run/symbols-impossible.deny")" ] || { echo "tier1: the symbol gate cannot fail" >&2; exit 1; }
echo "tier1: generated-C counts (REPORTED, not gated: allocation sites, indirect calls, refcount ops of the machine; scripts/cgate.py)"
python3 scripts/cgate.py || echo "cgate: reported, not gated"
echo "tier1: footprint gate (what one more agent costs: live bytes per parked agent, state per turn, allocations per turn and their growth with depth, startup faults; may only fall; scripts/fgate.sh)"
scripts/fgate.sh --selftest || echo "footprint: reported, not gated"   # prints every number and the "footprint gate:" summary line; negative self-tests on synthetic numbers (a fatter machine, a raised budget, tolerances, --update never raises)
echo "tier1: in-place update gate (reset/reuse vs fresh allocation per state update; scripts/fbip.py)"
python3 scripts/fbip.py || echo "fbip: reported, not gated"
echo "tier1: closure gate (what main executes; the unverified set and the handler mass may only shrink; the specified share may only rise)"
# One Lean process loads the environment, measures once, runs the real gate, then its negative self-tests on synthetic baselines built from the
# MEASURED handler mass (never the committed one: a stale baseline must not turn a self-test into a false "cannot fail"): empty baseline, handler-mass
# ratchet one node low, stale-baseline notice (and not a failure), no target, debt printed / not printed, --write without a target refused; the specified share:
# a fall fails, no floor fails, --write never lowers it, and relabeling handler mass (to UNVERIFIED, refined, boundary) leaves it unchanged. See ClosureGate.selfTests.
lake env lean --run scripts/ClosureGate.lean --selftest || echo "closure: reported, not gated (specified share, handler mass: printed above)"
tstage "2c'"
# 2c'. The trust ledger (docs/trust-ledger.md): everything outside our control that lung runs or depends on has an entry; a new boundary with none FAILS; prints "trust ledger: N entries"
scripts/trust-ledger-check.sh


tstage 3
# 3. Offline self-tests: the provider-error classification table against recorded substrate errors.
.lake/build/bin/lung-check     # the ports' conformance suites (journal, inbox, verifier) incl. two broken backends each must reject; provider-error classification; the python executor; stream folding
# the registry the binary was built from names every suite the tree defines (a module defining `def selfTest : IO UInt32` IS a suite): a stale or partial registry fails here, not silently
want=$(scripts/gen-aggregates.sh --suites | wc -l); listed=$(.lake/build/bin/lung-check --list | wc -l)
[ "$want" -gt 0 ] && [ "$listed" = "$want" ] || { echo "tier1: lung-check lists $listed suites, the tree defines $want" >&2; exit 1; }


tstage 4
# 4. Scale smoke: 20,000 real agents against a mock LLM must all finish.
.lake/build/bin/lung-sim --swarm 20000 3

tstage 5
# 5. Behavioural smoke of the fleet pieces: the watchdog ends hung agents, ingress routing is total.
.lake/build/bin/lung-sim --watchdog 1000
.lake/build/bin/lung-sim --ingress 100000
.lake/build/bin/lung-sim --speculate 900

tstage 6
# 6. "A crew member cannot start crew": a process at fleet depth >= 2 refuses steward mode (chief 0, steward 1, crew 2) (no recursion, whatever its
#    environment says). A recursive steward once created hundreds of worktrees before this guard existed.
depth_out=$(LUNG_ROLE=steward LUNG_DEPTH=2 LUNG_HOME="$run/home" LUNG_JOURNAL="$run/depth.journal" .lake/build/bin/lung-agent "hi" 2>&1 || true)
if grep -q "cannot be a steward" <<<"$depth_out"; then
  echo "depth guard: a crew member cannot be a steward: ok"
else
  echo "tier1: the fleet depth guard is missing" >&2; exit 1
fi
# ... and a chief below the top is refused with the same exact words the spec gives (LungSpec.RoleGuard.refusal; lung-check pins them too)
chief_rc=0; depth_out=$(LUNG_ROLE=chief LUNG_DEPTH=1 LUNG_HOME="$run/home" LUNG_JOURNAL="$run/depth.journal" .lake/build/bin/lung-agent "hi" 2>&1) || chief_rc=$?
[ "$chief_rc" -ne 0 ] && grep -qF "a chief cannot run below the top of the fleet (fleet depth >= 1): refusing" <<<"$depth_out" || { echo "tier1: the chief depth guard is missing (exit $chief_rc)" >&2; exit 1; }











tstage 20
# 20. The test scripts, in parallel: every scripts/test_*.sh (sorted glob, scripts/list-tests.sh; the Tier 2 acceptance runs scripts/test_e2e_*.sh are exempt; a misnamed one is an error).
# There is no list to edit: a new test script is picked up by its name (each script's own header says what it proves). A failing, missing or silently skipped one fails Tier 1.
list=$(scripts/list-tests.sh)
mapfile -t tests <<<"$list"   # (a failing list-tests, e.g. a misnamed test script, fails Tier 1 here)
# LUNG_SELECT=1 (default off): run only T(sub), the tests the diff against origin/main (LUNG_SELECT_BASE) can affect, plus the selector's own self-test (always); the gates
# above never skip. The soundness check (--check) re-derives the dependencies from the tree and fails if the committed map selected less than the tree says is affected;
# anything unmapped selects all. Not `mapfile < <(...)`: that would hide a failed check.
if [ "${LUNG_SELECT:-0}" = 1 ]; then
  all=${#tests[@]}; picked=$(scripts/select-tests.sh --check --base "${LUNG_SELECT_BASE:-origin/main}" --tests "${tests[@]}")
  tests=(scripts/test_select_tests.sh); for t in $picked; do case "$t" in scripts/test_select_tests.sh) ;; *) tests+=("$t");; esac; done
  echo "tier1: LUNG_SELECT=1: ${#tests[@]} of $all test scripts run (the rest cannot be affected by this diff)"
fi
pt=(); st=(); for t in "${tests[@]}"; do case " ${serial[*]} " in *" $t "*) st+=("$t");; *) pt+=("$t");; esac; done
scripts/run-tests-parallel.sh "${pt[@]}" ${st[@]:+--serial "${st[@]}"}

echo "tier1: ok"
