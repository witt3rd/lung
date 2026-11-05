#!/usr/bin/env bash
# Tier 1: the gate cache (scripts/gate-cache.sh, docs/decisions/0014-gate-cache.md) is SOUND and the self-test can fail. In a scratch copy of the tree:
#  - a stored pass is replayed byte for byte on the same inputs; LUNG_GATE_CACHE=off neither reads nor writes; an unknown gate is never cached;
#  - every input the gates read changes the key of the gate that reads it (a module, the substrate, the toolchain pins, the gate source, its lists, tier1.sh, a new test script,
#    the trust ledger, the workflows), and a file nobody reads (a doc, AGENTS.md) changes none: the docs-only slice is a hit;
#  - ORACLE: every repo file the gate sources name is among the key's inputs (a gate that learns to read a new file without the key learning it fails here); the oracle is run
#    on a scratch tree whose gate source names a file the key does not know, and must FAIL;
#  - a failing trust-ledger check stores nothing.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); fail() { echo "tier1: gate-cache: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export LUNG_GATE_CACHE=$T/cache
S=$T/s; mkdir "$S"; git ls-files -co --exclude-standard -z | tar --null -T - -cf - | tar -x -C "$S"
( cd "$S" && git init -q . )
gc() { "$S/scripts/gate-cache.sh" "$@"; }
key() { gc key "$1"; }

# 1. store / lookup / off / unknown
printf 'closure gate: ok\nline two\n' | gc store closure
[ "$(gc lookup closure 2>/dev/null; echo x)" = $'closure gate: ok\nline two\nx' ] || fail "a stored pass is not replayed byte for byte"
msg=$(gc lookup closure 2>&1 >/dev/null); case $msg in *"gate-cache: hit closure"*) ;; *) fail "a hit does not say so on stderr";; esac
if gc lookup closure-emit 2>/dev/null; then fail "an entry of one gate answered another"; fi
if LUNG_GATE_CACHE=off gc lookup closure 2>/dev/null; then fail "LUNG_GATE_CACHE=off still looks up"; fi
printf 'x\n' | LUNG_GATE_CACHE=off gc store trust-ledger || fail "a store with LUNG_GATE_CACHE=off failed (Tier 2 runs Tier 1 with it off: a store must never fail a gate)"
[ "$(ls "$T/cache" | grep -c '^trust-ledger' || true)" = 0 ] || fail "LUNG_GATE_CACHE=off still stores"
if gc lookup nosuchgate 2>/dev/null; then fail "an unknown gate was answered"; fi
[ "$(key closure)" = "$(key closure)" ] || fail "the key is not stable"
[ "$(key closure)" != "$(key closure-emit)" ] || fail "two gates share a key"

# an unwritable cache is a miss and a store that succeeds without writing (the CI runner's account home is read-only: a failed store once turned main red)
printf 'x\n' | LUNG_GATE_CACHE=/proc/no/such/dir gc store closure || fail "a store into an unwritable cache failed"
if LUNG_GATE_CACHE=/proc/no/such/dir gc lookup closure 2>/dev/null; then fail "an unwritable cache answered"; fi

# 2. what changes which key (a mutation is one appended line; the file is restored after)
hand=$(grep -ohE 'scripts/[A-Za-z0-9_.-]+' "$S/scripts/closure-handlers.txt" | LC_ALL=C sort -u)
suite=$(printf '%s\n' "$hand" | grep '^scripts/' | sed -n 1p)
other=; for f in "$S"/scripts/test_*.sh; do f=scripts/${f##*/}; case $'\n'$hand$'\n' in *$'\n'"$f"$'\n'*) ;; *) other=$f; break;; esac; done
impl=$(cd "$S" && git ls-files -co --exclude-standard impl | grep '\.lean$' | sed -n 1p); spec=$(cd "$S" && git ls-files -co --exclude-standard spec | grep '\.lean$' | sed -n 1p)
[ -n "$suite" ] && [ -n "$other" ] && [ -n "$impl" ] && [ -n "$spec" ] || fail "the scratch tree lacks a handler suite, a plain test, an impl or a spec module"
# FILE closure trust  (y = the key must change, n = it must not)
while read -r f c t; do
  [ -e "$S/$f" ] || fail "no $f in the tree (the table of this test is stale)"
  c0=$(key closure); e0=$(key closure-emit); t0=$(key trust-ledger); cp "$S/$f" "$T/bak"; echo "# gate-cache probe" >> "$S/$f"
  c1=$(key closure); e1=$(key closure-emit); t1=$(key trust-ledger); cp "$T/bak" "$S/$f"
  [ "$([ "$c0" != "$c1" ] && echo y || echo n)" = "$c" ] || fail "a change to $f must$([ "$c" = n ] && echo ' not') change the closure key"
  [ "$([ "$e0" != "$e1" ] && echo y || echo n)" = "$c" ] || fail "a change to $f must$([ "$c" = n ] && echo ' not') change the closure-emit key"
  [ "$([ "$t0" != "$t1" ] && echo y || echo n)" = "$t" ] || fail "a change to $f must$([ "$t" = n ] && echo ' not') change the trust-ledger key"
done <<EOT
$impl y y
$spec y y
substrate/http.c y y
lakefile.lean y y
lean-toolchain y y
mise.toml y y
scripts/ClosureGate.lean y y
scripts/closure-baseline.txt y y
scripts/closure-handlers.txt y y
scripts/closure-refined.txt y y
scripts/tier1.sh y y
scripts/list-tests.sh y y
scripts/gate-cache.sh y y
$suite y y
$other n y
scripts/trust-ledger-check.sh n y
scripts/trust_ledger.py n y
docs/trust-ledger.md n y
.github/workflows/ci.yml n y
AGENTS.md n n
docs/decisions/0001-direction.md n n
scripts/tests-map.txt n y
EOT
c0=$(key closure); t0=$(key trust-ledger); echo '# new' > "$S/scripts/test_zz_new.sh"
[ "$c0" != "$(key closure)" ] && [ "$t0" != "$(key trust-ledger)" ] || fail "a NEW test script (the closure gate reads the names; the ledger greps them) must change both keys"
rm "$S/scripts/test_zz_new.sh"; [ "$c0" = "$(key closure)" ] || fail "the key is not a function of the inputs (a removed new file left a different key)"
echo 'x' > "$S/docs/zz-new.md"; [ "$c0" = "$(key closure)" ] && [ "$t0" = "$(key trust-ledger)" ] || fail "a new doc nobody reads changed a key (a docs-only change must be a hit)"; rm "$S/docs/zz-new.md"
# a stored entry is a miss once an input changed, a hit again when it is restored
echo "# probe" >> "$S/$impl"; if gc lookup closure 2>/dev/null; then fail "a stale entry (an impl module changed) answered"; fi
cp "$root/$impl" "$S/$impl"; gc lookup closure >/dev/null 2>&1 || fail "the entry is not a hit again once the input is restored"

# 3. the oracle: every repo file a gate source names is a declared input of that gate
oracle() {   # DIR -> prints the files named by the gate sources that the key does not know
  local d=$1 name src f
  for pair in "closure:scripts/ClosureGate.lean" "trust-ledger:scripts/trust-ledger-check.sh" "trust-ledger:scripts/trust_ledger.py"; do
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
miss=$(oracle "$S"); [ -z "$miss" ] || fail "the key does not cover what the gates name: $miss"
echo 'def probeRead : IO String := IO.FS.readFile "docs/trust-boundary.md"' >> "$S/scripts/ClosureGate.lean"
miss=$(oracle "$S"); [ -n "$miss" ] || fail "the oracle cannot fail (a gate naming a file the key does not know passed)"

# 4. a FAILING trust-ledger check stores nothing (a stub lake that emits a module the ledger does not cover)
mkdir "$T/bin"; printf '#!/bin/sh\necho "emit handler Lung.NoSuchModule Lung.NoSuchModule.f"\n' > "$T/bin/lake"; chmod +x "$T/bin/lake"
rm -rf "$T/cache"
if ( cd "$S" && PATH=$T/bin:$PATH scripts/trust-ledger-check.sh >/dev/null 2>&1 ); then fail "the stub run of the trust-ledger check passed (the test cannot fail)"; fi
[ -z "$(ls "$T/cache" 2>/dev/null)" ] || fail "a failing trust-ledger check stored a cache entry"
# 5. the judges run the FULL set: Tier 2 and the relabel-attack suite switch the cache off
grep -qE '^if want tier1; then LUNG_GATE_CACHE=off scripts/tier1\.sh; fi' "$root/scripts/tier2.sh" || fail "scripts/tier2.sh does not run Tier 1 with LUNG_GATE_CACHE=off"
grep -qE '^export LUNG_GATE_CACHE=off' "$root/scripts/relabel-attacks.sh" || fail "scripts/relabel-attacks.sh does not export LUNG_GATE_CACHE=off"
echo "gate-cache: ok"
