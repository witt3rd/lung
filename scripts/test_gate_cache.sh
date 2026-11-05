#!/usr/bin/env bash
# Tier 1: the gate cache (scripts/gate-cache.sh, docs/decisions/0014-gate-cache.md) is SOUND and the self-test can fail. In a scratch copy of the tree:
#  - a stored pass is replayed byte for byte on the same inputs; LUNG_GATE_CACHE=off neither reads nor writes; an unknown gate is never cached;
#  - every input the gates read changes the key of the gate that reads it (a module, the substrate, the toolchain pins, the gate source, its lists, tier1.sh, a new test script,
#    the trust ledger, the workflows), and a file nobody reads (a doc, AGENTS.md) changes none: the docs-only slice is a hit;
#  - ORACLE: every repo file the gate sources name is among the key's inputs (a gate that learns to read a new file without the key learning it fails here); the oracle is run
#    on a scratch tree whose gate source names a file the key does not know, and must FAIL;
#  - a failing trust-ledger check stores nothing;
#  - the gates that RUN A BUILD ARTIFACT (lung-check, the footprint gate) are keyed on the artifact's bytes plus the host they measure (kernel, the tools they exec, the jail probe, LUNG_*), and have
#    no key (a miss) when it is not built; the ledger gate on spec/ impl/ and the file it rewrites; the real gates answer a seeded entry (the wiring in LedgerGate.lean, fgate.sh, Check.lean).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); fail() { echo "tier1: gate-cache: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export LUNG_GATE_CACHE=$T/cache
S=$T/s; mkdir "$S"; git ls-files -co --exclude-standard -z | tar --null -T - -cf - | tar -x -C "$S"
( cd "$S" && git init -q . )
# the build artifacts the lung-check and footprint keys read, as small fakes (the key is a function of their bytes, not of what they are; the real ones are 125 MB each)
mkdir -p "$S/.lake/build/bin" "$S/.lake/build/scripts"
for a in .lake/build/bin/lung-check .lake/build/bin/lung-agent .lake/build/bin/lung-agent.rsp .lake/build/bin/lung-footprint .lake/build/scripts/fgate-shim.o; do echo "fake $a" > "$S/$a"; chmod +x "$S/$a"; done
gc() { "$S/scripts/gate-cache.sh" "$@"; }
key() { gc key "$1"; }

# 1. store / lookup / off / unknown
printf 'closure gate: ok\nline two\n' | gc store closure
[ "$(gc lookup closure 2>/dev/null; echo x)" = $'closure gate: ok\nline two\nx' ] && ran_case || fail "a stored pass is not replayed byte for byte"
msg=$(gc lookup closure 2>&1 >/dev/null); case $msg in *"gate-cache: hit closure"*) ;; *) fail "a hit does not say so on stderr";; esac
if gc lookup closure-emit 2>/dev/null; then fail "an entry of one gate answered another"; fi
if LUNG_GATE_CACHE=off gc lookup closure 2>/dev/null; then fail "LUNG_GATE_CACHE=off still looks up"; fi
printf 'x\n' | LUNG_GATE_CACHE=off gc store trust-ledger && ran_case || fail "a store with LUNG_GATE_CACHE=off failed (Tier 2 runs Tier 1 with it off: a store must never fail a gate)"
[ "$(ls "$T/cache" | grep -c '^trust-ledger' || true)" = 0 ] && ran_case || fail "LUNG_GATE_CACHE=off still stores"
if gc lookup nosuchgate 2>/dev/null; then fail "an unknown gate was answered"; fi
[ "$(key closure)" = "$(key closure)" ] && ran_case || fail "the key is not stable"
[ "$(key closure)" != "$(key closure-emit)" ] && ran_case || fail "two gates share a key"

# an unwritable cache is a miss and a store that succeeds without writing (the CI runner's account home is read-only: a failed store once turned main red)
printf 'x\n' | LUNG_GATE_CACHE=/proc/no/such/dir gc store closure && ran_case || fail "a store into an unwritable cache failed"
if LUNG_GATE_CACHE=/proc/no/such/dir gc lookup closure 2>/dev/null; then fail "an unwritable cache answered"; fi

# 2. what changes which key (a mutation is one appended line; the file is restored after)
hand=$(grep -ohE 'scripts/[A-Za-z0-9_.-]+' "$S/scripts/closure-handlers.txt" | LC_ALL=C sort -u)
suite=$(printf '%s\n' "$hand" | grep '^scripts/' | sed -n 1p)
other=; for f in "$S"/scripts/test_*.sh; do f=scripts/${f##*/}; case $'\n'$hand$'\n' in *$'\n'"$f"$'\n'*) ;; *) other=$f; break;; esac; done
impl=$(cd "$S" && git ls-files -co --exclude-standard impl | grep '\.lean$' | sed -n 1p); spec=$(cd "$S" && git ls-files -co --exclude-standard spec | grep '\.lean$' | sed -n 1p)
[ -n "$suite" ] && [ -n "$other" ] && [ -n "$impl" ] && [ -n "$spec" ] && ran_case || fail "the scratch tree lacks a handler suite, a plain test, an impl or a spec module"
# FILE closure trust ledger fgate lung-check  (y = the key must change, n = it must not)
keys=(closure closure-emit trust-ledger ledger fgate lung-check)
keys_now() {   # the keys of the tree as it is now, one background job each (the host-measuring ones exec tools): into the associative array named by $1
  local -n out=$1; local n; mkdir -p "$T/kn"
  for n in "${keys[@]}"; do key "$n" > "$T/kn/$n" & done; wait
  for n in "${keys[@]}"; do out[$n]=$(cat "$T/kn/$n"); done
}
declare -A before=(); keys_now before
while read -r f c t l g k; do
  [ -e "$S/$f" ] && ran_case || fail "no $f in the tree (the table of this test is stale)"
  cp "$S/$f" "$T/bak"; echo "# gate-cache probe" >> "$S/$f"
  declare -A after=(); keys_now after; cp "$T/bak" "$S/$f"
  for pair in "closure:$c" "closure-emit:$c" "trust-ledger:$t" "ledger:$l" "fgate:$g" "lung-check:$k"; do
    n=${pair%%:*}; want=${pair#*:}
    [ "$([ "${before[$n]}" != "${after[$n]}" ] && echo y || echo n)" = "$want" ] && ran_case || fail "a change to $f must$([ "$want" = n ] && echo ' not') change the $n key"
  done
done <<EOT
$impl y y y n n
$spec y y y n n
substrate/http.c y y y n n
lakefile.lean y y y y y
lean-toolchain y y y y y
mise.toml y y y y y
scripts/ClosureGate.lean y y n n n
scripts/closure-baseline.txt y y n n n
scripts/closure-handlers.txt y y n n n
scripts/closure-refined.txt y y n n n
scripts/tier1.sh y y n n n
scripts/list-tests.sh y y n n n
scripts/gate-cache.sh y y y y y
$suite y y n n n
$other n y n n n
scripts/trust-ledger-check.sh n y n n n
scripts/trust_ledger.py n y n n n
docs/trust-ledger.md n y n n n
.github/workflows/ci.yml n y n n n
AGENTS.md n n n n n
docs/decisions/0001-direction.md n n n n n
scripts/tests-map.txt n y n n n
scripts/LedgerGate.lean n y y n n
scripts/ledger-baseline.txt n y y n n
scripts/ledger-bridges.txt n y y n n
docs/proof-ledger.md n n y n n
scripts/fgate.sh n y n y n
scripts/fgate-shim.c n y n y n
scripts/footprint-baseline.txt n y n y n
scripts/mock-serve.sh n y n y n
scripts/mock_llm.py n y n y n
scripts/golden/cli.txt n y n n y
EOT
c0=$(key closure); t0=$(key trust-ledger); echo '# new' > "$S/scripts/test_zz_new.sh"
[ "$c0" != "$(key closure)" ] && [ "$t0" != "$(key trust-ledger)" ] && ran_case || fail "a NEW test script (the closure gate reads the names; the ledger greps them) must change both keys"
rm "$S/scripts/test_zz_new.sh"; [ "$c0" = "$(key closure)" ] && ran_case || fail "the key is not a function of the inputs (a removed new file left a different key)"
echo 'x' > "$S/docs/zz-new.md"; [ "$c0" = "$(key closure)" ] && [ "$t0" = "$(key trust-ledger)" ] && ran_case || fail "a new doc nobody reads changed a key (a docs-only change must be a hit)"; rm "$S/docs/zz-new.md"
# a stored entry is a miss once an input changed, a hit again when it is restored
echo "# probe" >> "$S/$impl"; if gc lookup closure 2>/dev/null; then fail "a stale entry (an impl module changed) answered"; fi
cp "$root/$impl" "$S/$impl"; gc lookup closure >/dev/null 2>&1 && ran_case || fail "the entry is not a hit again once the input is restored"

# 3. the oracle: every repo file a gate source names is a declared input of that gate
oracle() {   # DIR -> prints the files named by the gate sources that the key does not know
  local d=$1 name src f
  for pair in "closure:scripts/ClosureGate.lean" "trust-ledger:scripts/trust-ledger-check.sh" "trust-ledger:scripts/trust_ledger.py" "ledger:scripts/LedgerGate.lean" "fgate:scripts/fgate.sh" "fgate:scripts/mock-serve.sh"; do
    name=${pair%%:*}; src=${pair#*:}
    # code only: a `--` (Lean) or `#` (shell, python) comment is prose, and so is a /- ... -/ block (what is named there is not read)
    known=$("$d/scripts/gate-cache.sh" inputs "$name")
    case $src in *.lean) sed -E 's/--.*$//' "$d/$src" | awk '/\/-/{c=1} !c{print} /-\//{c=0}';; *) sed -E 's/(^|[[:space:]])#.*$//' "$d/$src";; esac |
      grep -oE '(scripts|docs|impl|spec|substrate|\.github|\.lake)/[A-Za-z0-9_./-]*[A-Za-z0-9_]' | LC_ALL=C sort -u | while IFS= read -r f; do
      [ -f "$d/$f" ] || continue
      case $'\n'$known$'\n' in *$'\n'"$f"$'\n'*) ;; *) echo "$name: $src names $f";; esac
    done
  done
}
# lung-check runs a binary, whose sources are impl/: a repo file one of its suites READS is named there as a whole string literal ("scripts/golden/breaker.txt"); each must be an input of its key
oracle_check() {   # DIR -> the repo files impl/ names as a full string literal (code, not comments) that the lung-check key does not know
  local d=$1 f known; known=$("$d/scripts/gate-cache.sh" inputs lung-check)
  for f in "$d"/impl/Lung/*.lean; do sed -E 's/--.*$//' "$f" | awk '/\/-/{c=1} !c{print} /-\//{c=0}'; done |
    grep -oE '"(scripts|docs|impl|spec|substrate|\.github)/[A-Za-z0-9_./-]*[A-Za-z0-9_]"' | tr -d '"' | LC_ALL=C sort -u | while IFS= read -r f; do
    [ -f "$d/$f" ] || continue
    case $'\n'$known$'\n' in *$'\n'"$f"$'\n'*) ;; *) echo "lung-check: impl/ names $f";; esac
  done
}
miss=$(oracle "$S")$(oracle_check "$S"); [ -z "$miss" ] && ran_case || fail "the key does not cover what the gates name: $miss"
echo 'def probeRead : IO String := IO.FS.readFile "docs/trust-boundary.md"' >> "$S/scripts/ClosureGate.lean"
miss=$(oracle "$S"); [ -n "$miss" ] && ran_case || fail "the oracle cannot fail (a gate naming a file the key does not know passed)"
echo 'def probeRead : IO String := IO.FS.readFile "docs/trust-boundary.md"' >> "$S/impl/Lung/Check.lean"
miss=$(oracle_check "$S"); [ -n "$miss" ] && ran_case || fail "the lung-check oracle cannot fail (a suite reading a file the key does not know passed)"; cp "$root/impl/Lung/Check.lean" "$S/impl/Lung/Check.lean"


# 4. a FAILING trust-ledger check stores nothing (a stub lake that emits a module the ledger does not cover)
mkdir "$T/bin"; printf '#!/bin/sh\necho "emit handler Lung.NoSuchModule Lung.NoSuchModule.f"\n' > "$T/bin/lake"; chmod +x "$T/bin/lake"
rm -rf "$T/cache"
if ( cd "$S" && PATH=$T/bin:$PATH scripts/trust-ledger-check.sh >/dev/null 2>&1 ); then fail "the stub run of the trust-ledger check passed (the test cannot fail)"; fi
[ -z "$(ls "$T/cache" 2>/dev/null)" ] && ran_case || fail "a failing trust-ledger check stored a cache entry"
# 4b. the gates that run a build artifact: the key is the artifact's BYTES (a changed binary is a miss for the gate that runs it and for no other), the host it measures, and no artifact is no key
lck=.lake/build/bin/lung-check; fa=.lake/build/bin/lung-agent
k0=$(key lung-check); f0=$(key fgate); c0=$(key closure)
echo x >> "$S/$lck"; [ "$k0" != "$(key lung-check)" ] && [ "$f0" = "$(key fgate)" ] && [ "$c0" = "$(key closure)" ] && ran_case || fail "a changed lung-check binary must change the lung-check key and no other"; echo "fake $lck" > "$S/$lck"
for a in $fa .lake/build/bin/lung-agent.rsp .lake/build/bin/lung-footprint .lake/build/scripts/fgate-shim.o; do
  echo x >> "$S/$a"; [ "$f0" != "$(key fgate)" ] && [ "$k0" = "$(key lung-check)" ] && ran_case || fail "a changed $a must change the fgate key and not the lung-check key"; echo "fake $a" > "$S/$a"
done
[ "$k0" = "$(key lung-check)" ] && [ "$f0" = "$(key fgate)" ] && ran_case || fail "restoring the artifacts did not restore the keys"
# the host: LUNG_* (not the cache and selection knobs), a tool's bytes, the jail probe, the kernel; none of it moves the keys of the gates that do not run on the host
[ "$k0" != "$(LUNG_ZZ_PROBE=1 key lung-check)" ] && [ "$f0" != "$(LUNG_ZZ_PROBE=1 key fgate)" ] && [ "$c0" = "$(LUNG_ZZ_PROBE=1 key closure)" ] && ran_case || fail "a LUNG_* variable must change the host-measuring keys and not the closure key"
[ "$k0" = "$(LUNG_GATE_CACHE=$T/cache LUNG_SELECT=1 LUNG_SELECT_BASE=origin/main key lung-check)" ] && ran_case || fail "the cache and selection knobs changed the lung-check key (the lander sets them: a hit would never happen)"
[ "$k0" = "$(HOME=$T/other TMPDIR=$T/other key lung-check)" ] && ran_case || fail "HOME and TMPDIR (Tier 1's private per-run directories) changed the lung-check key: no run would ever hit"
mkdir "$T/fakebin"; printf '#!/bin/sh\nexit 0\n' > "$T/fakebin/bwrap"; chmod +x "$T/fakebin/bwrap"; kb0=$(PATH=$T/fakebin:$PATH key lung-check)
printf '#!/bin/sh\nexit 1\n' > "$T/fakebin/bwrap"; [ "$kb0" != "$(PATH=$T/fakebin:$PATH key lung-check)" ] && ran_case || fail "a jail that stopped working (the bwrap probe) did not change the lung-check key"
printf '#!/bin/sh\nexit 0\n# other bytes\n' > "$T/fakebin/bwrap"; [ "$kb0" != "$(PATH=$T/fakebin:$PATH key lung-check)" ] && ran_case || fail "other bwrap bytes did not change the lung-check key"
printf '#!/bin/sh\nexit 0\n' > "$T/fakebin/python3"; chmod +x "$T/fakebin/python3"; [ "$k0" != "$(PATH=$T/fakebin:$PATH key lung-check)" ] && [ "$f0" != "$(PATH=$T/fakebin:$PATH key fgate)" ] && ran_case || fail "another python3 did not change the host-measuring keys"
# no artifact, no key: lookup misses, a store consumes its input and succeeds without writing
mv "$S/$lck" "$T/lck.bak"; if gc key lung-check >/dev/null 2>&1; then fail "lung-check has a key without its binary"; fi
printf 'x\n' | gc store lung-check && ran_case || fail "a store without an artifact failed"; if gc lookup lung-check 2>/dev/null; then fail "a lookup without an artifact answered"; fi
[ -z "$(ls "$T/cache" 2>/dev/null | grep '^lung-check' || true)" ] && ran_case || fail "a store without an artifact wrote an entry"; mv "$T/lck.bak" "$S/$lck"
# a stored pass is replayed for its key, and by no other gate
printf 'lung-check: 40 suites run, 0 failed\n' | gc store lung-check; [ "$(gc lookup lung-check 2>/dev/null)" = 'lung-check: 40 suites run, 0 failed' ] && ran_case || fail "a stored lung-check pass is not replayed"
echo x >> "$S/$lck"; if gc lookup lung-check 2>/dev/null; then fail "a changed lung-check binary was answered from the entry of the old one"; fi; echo "fake $lck" > "$S/$lck"
# the wiring in the real gates (the real binaries and sources, a SEEDED entry: the hit path takes well under a second): each prints the stored stdout, says so on stderr, exits 0, and runs nothing
seed() { printf 'SEEDED %s\n' "$1" | scripts/gate-cache.sh store "$1"; }
# The three gates are independent (each has its own entry, its own artifact and its own stderr file), so they are checked side by side, one background subshell each: the wall time is the
# slowest (the ledger gate's custom-baseline run, a full 4 s run), not the sum. A failing check exits its subshell and fails the test below (every pid is waited for).
wire() {
  local g=$1 out
  scripts/gate-cache.sh key "$g" >/dev/null 2>&1 || { echo "gate-cache: no key for $g here (artifact not built): the wiring check of $g is skipped" >&2; return 0; }
  seed "$g"
  # a custom invocation is never answered from the committed one's entry (started now, with the seeded entry in place, beside the hit check)
  if [ "$g" = ledger ]; then lake env lean --run scripts/LedgerGate.lean --baseline /dev/null > "$T/custom.out" 2>/dev/null & cpid=$!; fi
  case $g in
    lung-check) out=$(.lake/build/bin/lung-check 2>"$T/err.$g") && ran_case || fail "the seeded lung-check hit failed";;
    ledger) out=$(lake env lean --run scripts/LedgerGate.lean --selftest 2>"$T/err.$g") && ran_case || fail "the seeded ledger hit failed";;
    fgate) out=$(scripts/fgate.sh --selftest 2>"$T/err.$g") && ran_case || fail "the seeded fgate hit failed";;
  esac
  [ "$out" = "SEEDED $g" ] && grep -q "gate-cache: hit $g" "$T/err.$g" && ran_case || fail "the real $g did not answer its seeded entry (got '$out'; $(head -c 300 "$T/err.$g"))"
  if [ "$g" = ledger ]; then
    wait $cpid || true
    case $(cat "$T/custom.out") in SEEDED*) fail "a ledger run with a custom baseline was answered from the cache";; esac
  fi
}
wp=(); for g in lung-check ledger fgate; do ( wire "$g" ) & wp+=($!); done
wrc=0; for p in "${wp[@]}"; do wait "$p" || wrc=1; done
[ "$wrc" = 0 ] || exit 1
# 5. the judges run the FULL set: Tier 2 and the relabel-attack suite switch the cache off
grep -qE '^if want tier1; then LUNG_GATE_CACHE=off scripts/tier1\.sh; fi' "$root/scripts/tier2.sh" && ran_case || fail "scripts/tier2.sh does not run Tier 1 with LUNG_GATE_CACHE=off"
grep -qE '^export LUNG_GATE_CACHE=off' "$root/scripts/relabel-attacks.sh" && ran_case || fail "scripts/relabel-attacks.sh does not export LUNG_GATE_CACHE=off"
ran_done test_gate_cache
echo "gate-cache: ok"
