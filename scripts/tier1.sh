#!/usr/bin/env bash
# Tier 1 (pre-landing gate): incremental build, zero warnings, no forbidden tokens, spec lock respected,
# and every quick ratchet (symbol gate, generated-C gate, closure gate incl. handler mass, ledger gate). Run from the repo root.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."

# One private scratch directory per run, removed on exit (also on failure), and exported as TMPDIR so every mktemp below (and in every test script) lands in it.
# Many workers and the lander run Tier 1 on one machine at the same time: a fixed path outside it (/tmp/x.journal) is shared state, and two runs collide on it
# (a flaky "the fleet depth guard is missing"). scripts/lint-hermetic.sh forbids a fixed /tmp path in a gate or test script.
run=$(mktemp -d "${TMPDIR:-/tmp}/lung-tier1.XXXXXX"); trap 'rm -rf "$run"' EXIT; export TMPDIR=$run

# The independent test scripts are declared with `par` where they are described below and run in parallel at the end (scripts/run-tests-parallel.sh):
# Tier 1 wall time is the longest script, not the sum. A test script must use its own temp dirs and bind port 0 (scripts/mock-serve.sh).
tests=(); serial=(); par() { tests+=("$@"); }
# `ser` declares a test of the LANDER (scripts/land, scripts/red-check, scripts/tier2-revert.sh) that runs in the SERIAL group: after the parallel batch, one at a time, never alongside it (a STOPGAP for a load flake
# of main's push 8252118, root-caused and fixed in scripts/test_land.sh; the serial group stays until the cause of a flake is gone, scripts/known-flaky.txt)
ser() { tests+=("$@"); serial+=("$@"); }

# 1. Forbidden constructs anywhere in Lean sources (AGENTS.md "spec lock").
#    Comments are allowed to mention them only on lines marked `-- tier1-allow`.
bad=$(grep -rnE '\b(sorry|admit|axiom|unsafe|implemented_by|csimp)\b' \
        --include='*.lean' spec impl | grep -v 'tier1-allow' || true)
if [ -n "$bad" ]; then
  echo "tier1: forbidden construct(s):" >&2; echo "$bad" >&2; exit 1
fi

# 1b. Pipefail-unsafe pipelines (an early-exiting consumer) are flaky by construction; the lint has a negative self-test.
scripts/lint-pipefail.sh

# 1b'. Locale/readdir-order dependence (a golden pinned on one box must be the same bytes on every box); the lint has a negative self-test.
scripts/lint-determinism.sh

# 1b''. Hermetic git: a script that makes a scratch repo or remote must source scripts/git-hermetic.sh (no ambient identity/config/branch; a scratch base is a tree snapshot,
# since the CI checkout is shallow and a shallow push is refused); the lint has a negative self-test, test_git_hermetic reproduces the CI failure.
scripts/lint-git-hermetic.sh
par scripts/test_git_hermetic.sh

# 1b'''. No fixed path outside the repo (a fixed /tmp file is shared by every concurrent Tier 1 on the machine); the lint has a negative self-test.
scripts/lint-hermetic.sh

# 1b4. scripts/known-flaky.txt is debt: well-formed entries, an expiry within 7 days, a root-cause issue for a test that guards the lander or the gates; the lint has a negative self-test.
scripts/lint-known-flaky.sh

# 1c. Baselines are tied to main (F3): no ratchet baseline may be worse than at the merge-base with origin/main unless scripts/baseline-approvals.txt, as it
# exists ON main, already authorizes exactly that move (approval-before-use). A hand-edited baseline cannot pass the gate that reads it. Fetches the base if absent.
scripts/baseline-monotone.py
par scripts/test_baseline_monotone.sh

# 1c'. The generated aggregates (spec/LungSpec.lean, impl/Lung/Registry.lean) say what the tree says: adding a module edits only its own files (scripts/gen-aggregates.sh;
# the checked-in lines are compared as a set, so two PRs that each added a module still pass after a union merge). Its negative self-test: scripts/test_gen_aggregates.sh.
scripts/gen-aggregates.sh --check
par scripts/test_gen_aggregates.sh

# 1d. Delta selection (scripts/select-tests.sh, docs/decisions/0011-delta-selection.md): the test->dependency map is derived from the test scripts and must not drift
# (regenerate: scripts/select-tests.sh --write-map); its self-test (selection, conservatism, a soundness check that can fail) is declared below.
scripts/select-tests.sh --check-map

# 1d. From here on, a private HOME. The agent's defaults live under $HOME/.lung (fleet/<project>/queue.journal, py/core, calls.log, chief/...): a test that runs a
# steward or core without naming every one of them would write the REAL ~/.lung, which every concurrent Tier 1 on the machine shares ("journal: another live
# process holds ~/.lung/fleet/1/queue.journal"). Git keeps the caller's global config (identity, HTTPS rewrites) through GIT_CONFIG_GLOBAL; nothing below needs more of HOME.
mkdir -p "$run/home"; export GIT_CONFIG_GLOBAL=${GIT_CONFIG_GLOBAL:-$HOME/.gitconfig}; export HOME=$run/home   # hermetic-ok: reads the caller's gitconfig, writes nothing

# 2. Build; warningAsError is set in lakefile.toml, so any warning fails.
lake build Lung LungSpec lung-agent lung-sim lung-check skeleton

# 2b. The obligation ledger (decision 0007): named theorems exist; proved may only rise, open may only fall. Renders docs/proof-ledger.md.
# (--selftest, one process: the gate can fail -- against a baseline claiming more proved than exist it must reject; check-failure-modes, test 2)
lake env lean --run scripts/LedgerGate.lean --selftest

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
echo "tier1: generated-C gate (the machine; allocation sites, indirect calls, refcount ops may only fall; no panic path)"
python3 scripts/cgate.py   # its own negative self-tests (zero baseline, a panic site, reachability) run inside
# the allocation debt is visible and cannot be raised quietly (negative self-tests on synthetic baselines, like the handler-mass ones below):
#  a baseline with no alloc_target fails; a target above the baseline fails; above-target prints "alloc sites are N above target" on every run;
#  a re-base (--rebase, --write) with no target is refused and writes nothing; --write refuses a rise; a baseline raise with a target is accepted.
cgb=$run/cgate-baseline.txt
ceil=$(awk '/^LungSpec/ {split($3,a,"="); s+=a[2]} END{print s}' scripts/cgate-baseline.txt)
cg_tgt() { { grep -v '^alloc_target' scripts/cgate-baseline.txt | sed '1q'; [ -z "${1:-}" ] || echo "alloc_target $1"; grep -v '^#\|^alloc_target' scripts/cgate-baseline.txt; } > "$cgb"; }
cg_tgt
if python3 scripts/cgate.py --baseline "$cgb" >/dev/null 2>&1; then echo "tier1: the generated-C gate accepts a baseline with no alloc_target" >&2; exit 1; fi
cg_tgt $((ceil + 1))
if python3 scripts/cgate.py --baseline "$cgb" >/dev/null 2>&1; then echo "tier1: the generated-C gate accepts an alloc_target above its baseline" >&2; exit 1; fi
cg_tgt $((ceil - 1))
python3 scripts/cgate.py --baseline "$cgb" | grep "alloc sites are [0-9]* above target" >/dev/null || { echo "tier1: the generated-C gate does not print alloc sites above target" >&2; exit 1; }
cg_tgt $ceil
if python3 scripts/cgate.py --baseline "$cgb" | grep "above target" >/dev/null; then echo "tier1: the generated-C gate prints a debt with no debt" >&2; exit 1; fi
cg_tgt; cp "$cgb" "$cgb.orig"
for flag in --rebase --write; do
  if python3 scripts/cgate.py --baseline "$cgb" $flag >/dev/null 2>&1 || ! cmp -s "$cgb" "$cgb.orig"; then echo "tier1: the generated-C gate re-bases ($flag) without a target" >&2; exit 1; fi
done
#  a baseline one allocation too low is a raise: --write refuses it (nothing written), --rebase with a target accepts it
cg_tgt $((ceil - 1)); sed -i '0,/^LungSpec\/Agent /s/alloc=[0-9]*/alloc=0/' "$cgb"; cp "$cgb" "$cgb.orig"
if python3 scripts/cgate.py --baseline "$cgb" --write >/dev/null 2>&1 || ! cmp -s "$cgb" "$cgb.orig"; then echo "tier1: the generated-C gate --write accepts a raise" >&2; exit 1; fi
python3 scripts/cgate.py --baseline "$cgb" --rebase >/dev/null && python3 scripts/cgate.py --baseline "$cgb" >/dev/null || { echo "tier1: the generated-C gate cannot --rebase a raise that has a target" >&2; exit 1; }
echo "tier1: in-place update gate (reset/reuse vs fresh allocation per state update; scripts/fbip.py)"
python3 scripts/fbip.py
echo "tier1: closure gate (what main executes; the unverified set and the handler mass may only shrink; the specified share may only rise)"
# One Lean process loads the environment, measures once, runs the real gate, then its negative self-tests on synthetic baselines built from the
# MEASURED handler mass (never the committed one: a stale baseline must not turn a self-test into a false "cannot fail"): empty baseline, handler-mass
# ratchet one node low, stale-baseline notice (and not a failure), no target, debt printed / not printed, --write without a target refused; the specified share:
# a fall fails, no floor fails, --write never lowers it, and relabeling handler mass (to UNVERIFIED, refined, boundary) leaves it unchanged. See ClosureGate.selfTests.
lake env lean --run scripts/ClosureGate.lean --selftest
# 2c'. The trust ledger (docs/trust-ledger.md): everything outside our control that lung runs or depends on has an entry; a new boundary with none FAILS; prints "trust ledger: N entries"
scripts/trust-ledger-check.sh

# 2d. "proved" means proved about code the binary runs: the reached-by-lung-agent column, the demotion, the wording, the bridges (offline)
par scripts/test_ledger_reach.sh

# 3. Offline self-tests: the provider-error classification table against recorded substrate errors.
.lake/build/bin/lung-check     # the ports' conformance suites (journal, inbox, verifier) incl. two broken backends each must reject; provider-error classification; the python executor; stream folding
# the registry the binary was built from names every suite the tree defines (a module defining `def selfTest : IO UInt32` IS a suite): a stale or partial registry fails here, not silently
want=$(scripts/gen-aggregates.sh --suites | wc -l); listed=$(.lake/build/bin/lung-check --list | wc -l)
[ "$want" -gt 0 ] && [ "$listed" = "$want" ] || { echo "tier1: lung-check lists $listed suites, the tree defines $want" >&2; exit 1; }

# 3b. The C journal substrate against its contract (docs/trust-boundary.md): fault injection on the real journal.c, plus a negative self-test (nine mutants must be caught).
par scripts/test_substrate.sh

# 4. Scale smoke: 20,000 real agents against a mock LLM must all finish.
.lake/build/bin/lung-sim --swarm 20000 3

# 5. Behavioural smoke of the fleet pieces: the watchdog ends hung agents, ingress routing is total.
.lake/build/bin/lung-sim --watchdog 1000
.lake/build/bin/lung-sim --ingress 100000
.lake/build/bin/lung-sim --speculate 900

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

# 7. The call breaker: a hard machine-wide ceiling on model calls (a recursive steward once made 585+ paid calls).
par scripts/test_breaker.sh
# 7b. The limits: window from the environment, then the provider, then a fallback; caps derived; no max_tokens invented.
par scripts/test_limits.sh

# 8. Provider overflow is recovered from (mock model, offline).
par scripts/test_overflow.sh

# 9. Streaming (mock model, offline): a long streamed reply arrives whole; a cut-off reply is reported.
par scripts/test_stream.sh

# 10. The chief (mock model, file and gh-shim ledgers, stub members): verified path, keyed hold, refusal of a vague ask.
par scripts/test_core.sh
par scripts/test_core_recover.sh
par scripts/test_core_steer.sh
par scripts/test_core_gate.sh
par scripts/test_core_chief.sh
par scripts/test_host.sh
par scripts/test_heartbeat.sh   # liveness by heartbeat (decision 0010): a killed, wedged, crashed or beat-less member is dead and never idle; ls exits non-zero; the assertion rejects blind observers
par scripts/test_core_steward.sh
par scripts/test_githook.sh
par scripts/test_cli.sh
par scripts/test_cli_golden.sh   # every command line of lung-agent byte for byte (exit, stdout, stderr, files written): the grammar is LungSpec.Cli

# 11. Instructions: stacked AGENTS.md along the path tree, skills discovered along it (mock model, offline).
par scripts/test_instructions.sh

# 12. Models resolved per role in one place; drift reported (mock model, offline).
par scripts/test_models.sh
# 12b. One mock server plays four roles (by_model script): chief, steward, crew and judge get different scripted replies on one port (offline).
par scripts/test_mock_models.sh

# 13. Steering: a durable inbox read at the next boundary; steer_task (mock model, stub crew, offline).
par scripts/test_steer.sh

# 14. The journal head is signed; cut-back, rewritten and wrong-key journals are refused (mock model, offline).
par scripts/test_journal_sig.sh

# 15. The protected set (scripts/protected-paths.txt, read by scripts/protected-set.sh): every class fails a fixture diff, a docs-only diff passes (offline, scratch repo).
par scripts/test_protected_set.sh
# 16. scripts/tier2-revert.sh: opens a revert PR only when tier2 fails; dry run, re-run, conflict and off-main sha handled (local bare remote, gh shim).
ser scripts/test_tier2_revert.sh
# 16a. scripts/tier2-watchdog.sh (CI, only when Tier 2 fails on main): reverts the failing commit (not the tip), merges the revert, one issue `fix: <sha>`, no halt (local bare remote, gh shim).
ser scripts/test_tier2_watchdog.sh
# 16b. scripts/land: two PRs that rewrite the same baseline land one after the other with no manual step; a worsening baseline, a code conflict and a failing Tier 1 stop; a second lander waits (local bare remote, gh shim).
ser scripts/test_land.sh
# 16b'. scripts/red-check KNOWN-FLAKY rule (scripts/known-flaky.txt): a listed test's failure on main is rerun once; every other shape is red (gh shim); the list's lint (scripts/lint-known-flaky.sh) has its own negative self-test.
ser scripts/test_known_flaky.sh
# 16c. scripts/gate-diff-improving.sh: the owner's landing rule (a gate-file diff must be purely improving) as a tool; every worsening, weakening and list/source change fails, improvements pass (scratch repo, offline).
par scripts/test_gate_diff_improving.sh
# 16d. AGENTS.md and docs/worker-brief.md agree with the tooling they name: every script/doc path exists (unless marked coming), every gate is mentioned (offline; negative self-test).
par scripts/test_agents_md.sh
# 17. scripts/deliver-pr: pushes the branch and opens one PR only with LUNG_PR_WRITE=1; off prints the command (local bare remote, gh shim).
par scripts/test_deliver_pr.sh
# 17b. scripts/run-tests-parallel.sh: a failing, missing or silently skipped script fails the run, scripts run concurrently in their own temp dirs (stub scripts).
par scripts/test_run_parallel.sh
# 18. scripts/validate_gate: a PASS needs protected-set clean, Tier 1 green on a clean checkout of the sha and the judge's PASS; each fails closed (scratch repo, stub tier1 and judge, offline).
par scripts/test_validate_gate.sh
# 19. scripts/chief-run, the standing queue's tick (docs/queue.md): idle => zero model calls, one ask => one chief run, a live runner excludes a second (mock model, offline).
par scripts/test_chief_run.sh
# 20. scripts/seed-queue: the committed seed asks (docs/queue-seed/) load into a file ledger, the binary and chief-run read them, a malformed ask is refused (offline).
par scripts/test_seed_queue.sh

# 17. scripts/task's crew seams: launcher prefix, configured binary, task ids <request>-t<n>; a mock crew commits on a branch in a scratch clone (offline).
par scripts/test_task.sh

# 17c. scripts/select-tests.sh: only the tests a diff can affect (import graph + named files; anything unmapped => all); the soundness check can fail (scratch repo, offline).
par scripts/test_select_tests.sh

# 20. The declared test scripts, in parallel; a failing, missing or silently skipped one fails Tier 1. Every scripts/test_*.sh must be declared.
# (scripts/test_e2e_*.sh are Tier 2 acceptance runs, minutes long, run by scripts/tier2.sh: the one exemption)
for f in scripts/test_*.sh; do case "$f" in scripts/test_e2e_*.sh) continue;; esac; case " ${tests[*]} " in *" $f "*) ;; *) echo "tier1: $f is not declared with par" >&2; exit 1;; esac; done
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
