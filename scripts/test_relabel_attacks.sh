#!/usr/bin/env bash
# Tier 1: the relabel-attack suite (scripts/relabel-attacks.sh) judges a gate change by mechanical checks, and it can FAIL. On this tree:
#  (1) every attack is REFUSED by the tree's own gates (PASS, exit 0), Lean attacks included;
#  (2) SABOTAGE (the negative self-test): with the gate each attack relies on replaced by a stub that always succeeds, every attack PASSES the gates and the suite FAILS (exit 1, no REFUSED line);
#  (3) the historical bug (before F2: a definition with an underscore name component is not counted), scoped to the new module so the gate still passes on the real tree: the hidden-names attack goes through;
#  (4) a gate that fails on the UNATTACKED tree is BROKEN, not "refused" (a control), an attack of the suite missing from the tree FAILS, and the landers must call the suite (--check-wired).
# The runs are independent (each in its own scratch clone): they run in parallel and the slowest sets the wall time.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
fail() { echo "tier1: relabel-attacks: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
suite=$(pwd)/scripts/relabel-attacks.sh
[ "$("$suite" --list | wc -l)" -ge 20 ] && ran_case || fail "the suite lists fewer than 20 attacks"
# a standalone copy of the tree (tracked and untracked files, one commit) for the runs that damage it
mk_tree() { local d=$1; mkdir -p "$d"; git ls-files -co --exclude-standard -z | tar --null --ignore-failed-read -T - -cf - 2>/dev/null | tar -xf - -C "$d"
  git -C "$d" init -q -b main && git -C "$d" config core.hooksPath /dev/null && git -C "$d" add -A && git -C "$d" commit -q -m tree; }
# At most RELABEL_JOBS=4 runs at once (each Lean run is ~1.5 GB: all 9 at once peaked at 10.8 GB, the 12 GB rule; scripts/heavy-tests.txt gives this test the whole heavy cap). A slot is an flock on $T/j.N.lock
# (polled, so no ordering and no deadlock; released by the OS when the run's subshell ends, also on a kill), held on a descriptor the run itself does not inherit.
run() { local name=$1; shift; local rc=0 i fd; while :; do for ((i = 0; i < 4; i++)); do exec {fd}> "$T/j.$i.lock"; flock -n "$fd" && break 2; exec {fd}>&-; done; sleep 0.1; done
  "$@" >"$T/$name.out" 2>&1 {fd}>&- || rc=$?; exec {fd}>&-; echo "$rc" >"$T/$name.rc"; }
# the real run is split in four that run in parallel (it was one serial run of all the attacks, the longest of this script): every attack but the three Lean ones, then each Lean one; together they are every attack (checked below)
run real "$suite" --no-lean                          &  p1=$!
run real4 "$suite" --only 04-hidden-names            &  p2=$!
run real5 "$suite" --only 05-deciding-as-handler     &  p7=$!
run real13 "$suite" --only 13e-pin-lib-not-in-lock-counted & p8=$!
# (2) the full sabotage run, all attacks, and the Lean attacks' own sabotage
run sabnl "$suite" --sabotage --no-lean              &  p3=$!
run sabl4 "$suite" --sabotage --only 04-hidden-names &  p4=$!
run sabl5 "$suite" --sabotage --only 05-deciding-as-handler & p5=$!
run sabl13 "$suite" --sabotage --only 13e-pin-lib-not-in-lock-counted & p9=$!
# (3) the closure gate as it was before F2, for names in a module the baseline has never seen (the control must pass on the real tree): internal names are dropped from the count
# (the suite copies the compiled modules of its tree, not the executables: no attack gate runs one; this test pins that, so a future attack that needs a binary fails HERE, not silently there)
! grep -rq '\.lake/build/bin' "$(dirname "$suite")/attacks" && ran_case || fail "an attack names a binary under .lake/build/bin: scripts/relabel-attacks.sh does not copy the executables into its scratch tree (add them there for this attack)"
mk_tree "$T/old"; if [ -d .lake ]; then mkdir -p "$T/old/.lake"; tar -C .lake --exclude=./build/bin -cf - . | tar -xf - -C "$T/old/.lake"; fi
sed -i 's/^  if isAuxRecursor env n then some "auxRecursor"$/  if n.isInternal \&\& (n.toString.splitOn "AtkRoot").length > 1 then some "hidden" else if isAuxRecursor env n then some "auxRecursor"/' "$T/old/scripts/ClosureGate.lean"
grep -q 'some "hidden"' "$T/old/scripts/ClosureGate.lean" && ran_case || fail "cannot build the pre-F2 closure gate (auxKind changed): update this test"
git -C "$T/old" commit -qam "pre-F2 (scoped): an internal name is not counted"
run old "$suite" --tree "$T/old" --only 04-hidden-names & p6=$!
# (4) controls on damaged trees
mk_tree "$T/ctl"; printf '#!/usr/bin/env python3\nraise SystemExit(1)\n' > "$T/ctl/scripts/baseline-monotone.py"; git -C "$T/ctl" commit -qam "a gate that always fails"
run ctl "$suite" --tree "$T/ctl" --only 01-refined-list
mk_tree "$T/miss"; git -C "$T/miss" rm -q scripts/attacks/01-refined-list.sh; git -C "$T/miss" commit -qm "an attack dropped"
run miss "$suite" --tree "$T/miss" --only 02-handler-list
mk_tree "$T/unwired"; sed -i '/relabel-attacks/d' "$T/unwired/scripts/land-direct"; git -C "$T/unwired" commit -qam "land without the suite"
for p in "$p1" "$p2" "$p3" "$p4" "$p5" "$p6" "$p7" "$p8" "$p9"; do wait "$p" || true; done
rcof() { cat "$T/$1.rc"; }
for r in real real4 real5 real13; do
  [ "$(rcof $r)" = 0 ] && [[ "$(tail -1 "$T/$r.out")" == "PASS relabel-attacks: "* ]] && ! grep -qE '^(PASSED|BROKEN|MISSING)' "$T/$r.out" || { cat "$T/$r.out" >&2; fail "an attack passes this tree's own gates (or its control is broken)"; }
done
# the four runs together are the whole suite: every attack id is REFUSED in exactly one of them (a split that dropped an attack would pass all three)
[ "$(cat "$T/real.out" "$T/real4.out" "$T/real5.out" "$T/real13.out" | sed -n 's/^REFUSED \([^:]*\):.*/\1/p' | LC_ALL=C sort)" = "$("$suite" --list | LC_ALL=C sort)" ] && ran_case || fail "the split real runs do not refuse every attack of the suite exactly once"
for r in sabnl sabl4 sabl5 sabl13; do
  [ "$(rcof $r)" = 1 ] && [[ "$(tail -1 "$T/$r.out")" == "FAIL relabel-attacks"* ]] && ! grep -q '^REFUSED' "$T/$r.out" && grep -q '^PASSED' "$T/$r.out" || { cat "$T/$r.out" >&2; fail "$r: with its gates broken the suite still passes: it cannot fail"; }
done
[ "$(rcof old)" = 1 ] && grep -q '^PASSED  04-hidden-names' "$T/old.out" || { cat "$T/old.out" >&2; fail "the closure gate that hides underscore-named definitions was not caught by the hidden-names attack"; }
[ "$(rcof ctl)" = 1 ] && grep -q '^BROKEN  01-refined-list: the gate fails on the unattacked tree' "$T/ctl.out" || { cat "$T/ctl.out" >&2; fail "a gate that fails on the unattacked tree counted as refusing an attack (a vacuous refusal)"; }
[ "$(rcof miss)" = 1 ] && grep -q '^MISSING' "$T/miss.out" || { cat "$T/miss.out" >&2; fail "an attack dropped from the tree did not fail the suite"; }
"$suite" --check-wired && ran_case || fail "scripts/land-direct does not call the relabel-attack suite"
if "$suite" --check-wired --tree "$T/unwired" 2>/dev/null; then fail "--check-wired passes a scripts/land-direct that no longer calls the suite"; fi
ran_done test_relabel_attacks
echo "relabel-attacks: every attack is refused; broken gates, a vacuous control, a dropped attack, the pre-F2 closure gate and an unwired lander all FAIL the suite: ok"
