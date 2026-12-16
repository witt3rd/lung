#!/usr/bin/env bash
# Tier 1 (pre-landing gate): incremental build, zero warnings, no forbidden tokens, the Lean guards (symbol gate, trust ledger), the real tests. Run from the repo root.
# The ratchet NUMBERS (generated-C counts, footprint, in-place updates, obligation ledger) are measured and PRINTED on every run and never gate it (decision 0022).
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

# RAN-EVIDENCE (.land/tool/docs/ran-evidence.md): a gate or self-test that never ran must not pass. Every test script ends with `ran: NAME: N cases` (N > 0); .land/tool/bin/run-tests-parallel FAILS a script without it, and a refused
# tool, a SKIPPED check or a stop by a guard is a failure, never a pass. The tools are the vendored ones (tested in vbm-land): land-check refuses an edited copy.
[ "$(grep -c '^  check-dir)' .land/tool/bin/ran-evidence)" = 1 ] || { echo "tier1: .land/tool/bin/ran-evidence does not define check-dir" >&2; exit 1; }
# One private scratch directory per run, removed on exit (also on failure), and exported as TMPDIR so every mktemp below (and in every test script) lands in it.
# Many workers and the lander run Tier 1 on one machine at the same time: a fixed path outside it (/tmp/x.journal) is shared state, and two runs collide on it
# (a flaky "the fleet depth guard is missing"). scripts/lint-hermetic.sh forbids a fixed /tmp path in a gate or test script.
run=$(mktemp -d "${TMPDIR:-/tmp}/lung-tier1.XXXXXX"); trap 'tier1_time_end' EXIT; export TMPDIR=$run   # one EXIT handler for both: the scratch cleanup below, then the time table


# The independent test scripts (scripts/test_*.sh) run in parallel at the end (.land/tool/bin/run-tests-parallel): Tier 1 wall time is the longest script, not the sum.
# A test script must use its own temp dirs and bind port 0 (scripts/mock-serve.sh).

tstage 1
# 1. Forbidden constructs anywhere in Lean sources (AGENTS.md "What is protected").
#    Comments are allowed to mention them only on lines marked `-- tier1-allow`.
bad=$(grep -rnE '\b(sorry|admit|axiom|unsafe|implemented_by|csimp)\b' \
        --include='*.lean' spec impl | grep -v 'tier1-allow' || true)
if [ -n "$bad" ]; then
  echo "tier1: forbidden construct(s):" >&2; echo "$bad" >&2; exit 1
fi



tstage "1c'"
# 1c''. Pinned libraries (vbm-land docs/pin.md): every vendored library is exactly its lock line (.land/pins.lock: tag, commit, tree hash of the signed release), none is unlocked, and there is one copy of each in the closure. The closure gate counts a library
# as specified only on this same verdict. Nothing is fetched: the libraries are in vendor/, so a cold checkout builds offline.
.land/tool/bin/land-pin verify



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
# scripts/build-all.sh (also the finish gate's and the pool prebuild's build): the pinned libraries first and alone, then everything the gates read.
scripts/build-all.sh
# 2b. The axiom gate (vbm-land docs/lean-gates.md; modules in .land/lean.conf): every constant of LungSpec and Lung depends only on the three standard axioms; its differential self-test runs with it. About 4 s.
.land/tool/bin/land-lean axiom --selftest
# 2c. The trust ledger (docs/trust-ledger.md): what cannot be proven is marked as trusted, and what must be marked is derived from the tree (the tool: vbm-land docs/lean-gates.md; the lung-specific keys: scripts/trust-keys-lung.sh, named in .land/lean.conf)
.land/tool/bin/land-lean trust
# 2d. The proof recheck (vbm-land docs/lean-gates.md, `land-lean recheck`): every proof of LungSpec and Lung and of everything they import (the vendored libraries and Lean's core included) replayed by a second kernel, leanchecker --fresh; its own negative self-test first. About 2 minutes, so it runs in the background beside the tests and is collected at the end.
.land/tool/bin/land-lean recheck --selftest >"$run/recheck.out" 2>&1 & recheck_pid=$!
# 2d-rc. Independent Rust NbE kernel check (nano-lean nl-fast) on release candidates (LAND_RC=1): runs in parallel beside tests (~25s).
nl_pid=""
if [ "${LAND_RC:-0}" = "1" ] && command -v nl-fast >/dev/null 2>&1; then
  ((lake env nl-fast --olean LungSpec || lake env leanexport LungSpec | nl-fast -) && (lake env nl-fast --olean Lung || lake env leanexport Lung | nl-fast -)) >"$run/nl-fast.out" 2>&1 & nl_pid=$!
fi
# 2e. The obligation ledger (vbm-land docs/lean-gates.md, `land-lean ledger`): docs/proof-ledger.md rendered, every theorem a claim names checked, and each claim classed by whether its theorems are about code `lung-agent` runs. Reported, never gated (decision 0022): .land/lean.conf names no baseline.
.land/tool/bin/land-lean ledger --selftest
tstage 3
# 3. Offline self-tests: the provider-error classification table against recorded substrate errors.
.lake/build/bin/lung-check     # the ports' conformance suites (journal, inbox, verifier) incl. two broken backends each must reject; provider-error classification; the python executor; stream folding
# the registry the binary was built from names every suite the tree defines (a module defining `def selfTest : IO UInt32` IS a suite): a stale or partial registry fails here, not silently
want=$(scripts/gen-aggregates.sh --suites | wc -l); listed=$(.lake/build/bin/lung-check --list | wc -l)
[ "$want" -gt 0 ] && [ "$listed" = "$want" ] || { echo "tier1: lung-check lists $listed suites, the tree defines $want" >&2; exit 1; }













tstage 20
# 19b. The scoreboard (decision 0064) is a SCORECARD: it says how lung is doing (deciding and unspecified mass, executable sizes) and NEVER stops a landing (decision 0022: no baseline can stop a landing). Features add mass. Until 2026-11-19 only the release candidate ran this, and a worker's landing put 3068 deciding nodes into lung-serve unnoticed.
sbout=$(mktemp); trap 'rm -f "$sbout"' EXIT
scripts/scoreboard.sh --check > "$sbout" 2>&1; tail -n 14 "$sbout"   # a scorecard: reported, never gated (decision 0022)
# 20. The test scripts, in parallel: every scripts/test_*.sh (sorted glob, scripts/list-tests.sh; the Tier 2 acceptance runs scripts/test_e2e_*.sh are exempt; a misnamed one is an error).
# There is no list to edit: a new test script is picked up by its name (each script's own header says what it proves). A failing, missing or silently skipped one fails Tier 1.
list=$(scripts/list-tests.sh)
mapfile -t tests <<<"$list"   # (a failing list-tests, e.g. a misnamed test script, fails Tier 1 here)
.land/tool/bin/run-tests-parallel "${tests[@]}"

wait "$recheck_pid" || { cat "$run/recheck.out" >&2; echo "tier1: the proof recheck failed" >&2; exit 1; }
cat "$run/recheck.out"
if [ -n "$nl_pid" ]; then
  wait "$nl_pid" || { cat "$run/nl-fast.out" >&2; echo "tier1: independent nano-lean kernel check failed" >&2; exit 1; }
  echo "nano-lean: independent Rust kernel check ok"
  tail -n 6 "$run/nl-fast.out"
fi
echo "tier1: ok"
