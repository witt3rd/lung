#!/usr/bin/env bash
# Tier 1: scripts/gen-aggregates.sh can fail, and the aggregates it generates commute. In a scratch tree (GEN_ROOT) and a scratch git repo:
#   the umbrella lists every spec module (not the one that imports the umbrella), the registry every suite; a spec module or a suite ADDED WITHOUT REGENERATING
#   fails --check; a *Check.lean with no suite, a selfTest of another shape, two in one file, one outside a namespace are refused (nothing written);
#   --check is order-free; two branches that each add a module merge with no conflict thanks to .gitattributes (and DO conflict without it: the attribute is what
#   makes the edits commute); and the real tree's .gitattributes names both generated files.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); gen=$root/scripts/gen-aggregates.sh
fail() { echo "tier1: gen-aggregates: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GEN_ROOT=$T/t
mkdir -p "$T/t/spec/LungSpec/Sub" "$T/t/impl/Lung"
cd "$T/t"
for m in A B Sub/C; do printf 'namespace X\nend X\n' > "spec/LungSpec/$m.lean"; done
printf 'import LungSpec\n' > spec/LungSpec/Ledger.lean
suite() { printf 'namespace Lung.%s\ndef selfTest : IO UInt32 := do\n  return 0\nend Lung.%s\n' "$2" "$2" > "impl/Lung/$1.lean"; }
suite Alpha Alpha; suite BetaCheck BetaCheck; printf 'namespace Lung\nend Lung\n' > impl/Lung/Plain.lean
"$gen"; "$gen" --check && ran_case || fail "a freshly generated tree fails --check"
u=$(grep '^import' spec/LungSpec.lean | tr '\n' ' ')
[ "$u" = "import LungSpec.A import LungSpec.B import LungSpec.Sub.C " ] && ran_case || fail "umbrella wrong (the Ledger importer must be left out, subdirectories in): $u"
[ "$("$gen" --suites | tr '\n' ' ')" = "Lung.Alpha Lung.BetaCheck " ] && ran_case || fail "suites wrong: $("$gen" --suites | tr '\n' ' ')"
grep -qx '  ("Lung.Alpha", Lung.Alpha.selfTest),' impl/Lung/Registry.lean && grep -qx 'import Lung.BetaCheck' impl/Lung/Registry.lean && ran_case || fail "registry wrong"
# NEGATIVE: a spec module added without registration is detected, naming the file
printf 'namespace X\nend X\n' > spec/LungSpec/D.lean
if "$gen" --check 2>"$T/e"; then fail "a spec module added without regenerating passed --check"; fi; grep -q 'spec/LungSpec.lean' "$T/e" && ran_case || fail "--check did not name spec/LungSpec.lean"
# NEGATIVE: a suite added without registration is detected (and the count the tree defines moves, so Tier 1's equality with what lung-check ran would fail)
suite Gamma Gamma
if "$gen" --check 2>"$T/e"; then fail "a suite added without regenerating passed --check"; fi; grep -q 'Registry.lean' "$T/e" && ran_case || fail "--check did not name Registry.lean"
[ "$("$gen" --suites | wc -l)" = 3 ] && ran_case || fail "a new suite was not discovered"
# NEGATIVE: a stale entry (a suite removed from the tree) is detected too
"$gen"; "$gen" --check; rm impl/Lung/Gamma.lean
if "$gen" --check 2>/dev/null; then fail "a registry naming a deleted suite passed --check"; fi
"$gen"; "$gen" --check
# the lines are order-free: a shuffled aggregate still passes, a dropped line does not
sort -r spec/LungSpec.lean > x && mv x spec/LungSpec.lean; "$gen" --check && ran_case || fail "--check depends on line order"
grep -v 'Sub.C' spec/LungSpec.lean > x && mv x spec/LungSpec.lean; if "$gen" --check 2>/dev/null; then fail "a dropped import passed --check"; fi; "$gen"
# NEGATIVE: what cannot be registered is refused, and nothing is written
before=$(cat spec/LungSpec.lean impl/Lung/Registry.lean)
refuse() { printf '%s\n' "$2" > "impl/Lung/$1.lean"; printf 'namespace X\nend X\n' > spec/LungSpec/E.lean
  if "$gen" 2>/dev/null; then fail "refusal: $1 was accepted"; fi
  [ "$before" = "$(cat spec/LungSpec.lean impl/Lung/Registry.lean)" ] && ran_case || fail "refusal: $1 wrote files"; rm "impl/Lung/$1.lean" spec/LungSpec/E.lean; }
refuse OrphanCheck $'namespace Lung.OrphanCheck\ndef helper : Nat := 1\nend Lung.OrphanCheck'
refuse Shape $'namespace Lung.Shape\ndef selfTest : IO Unit := do\n  pure ()\nend Lung.Shape'
refuse Twice $'namespace Lung.Twice\ndef selfTest : IO UInt32 := do\n  return 0\ndef selfTest : IO UInt32 := do\n  return 0\nend Lung.Twice'
refuse Bare $'def selfTest : IO UInt32 := do\n  return 0'
# commutation: two branches each add a module (and regenerate); merging them has no conflict and the result passes --check
git init -q -b main . && git config user.email t@t && git config user.name t && git config core.hooksPath /dev/null
cp "$root/.gitattributes" .gitattributes; git add -A; git commit -qm base
git checkout -q -b one; printf 'namespace X\nend X\n' > spec/LungSpec/AOne.lean; suite AOneCheck AOneCheck; "$gen"; git add -A; git commit -qm one
git checkout -q main; git checkout -q -b two; printf 'namespace X\nend X\n' > spec/LungSpec/ATwo.lean; suite ATwoCheck ATwoCheck; "$gen"; git add -A; git commit -qm two
git merge -q --no-edit one >/dev/null 2>&1 && ran_case || fail "two branches that each added a module conflict"
"$gen" --check && ran_case || fail "the merged aggregates fail --check"
[ "$("$gen" --suites | wc -l)" = 4 ] && grep -q AOne spec/LungSpec.lean && grep -q ATwo spec/LungSpec.lean && ran_case || fail "the merge lost an entry"
# NEGATIVE: without the attribute the same two edits DO conflict (the attribute is what makes them commute)
git checkout -q one; git checkout -q -b one-plain; git rm -q --cached .gitattributes; rm .gitattributes; git commit -qm "no attrs"
git checkout -q two^1; git checkout -q -b two-plain; git rm -q --cached .gitattributes; rm .gitattributes; git commit -qm "no attrs"
if git merge -q --no-edit one-plain >/dev/null 2>&1; then fail "without .gitattributes the two edits merged cleanly (the attribute proves nothing)"; fi
git merge --abort
# the real repository wires it
for f in spec/LungSpec.lean impl/Lung/Registry.lean; do grep -qx "$f merge=union" "$root/.gitattributes" && ran_case || fail "$root/.gitattributes does not give $f merge=union"; done
ran_done test_gen_aggregates
echo "gen-aggregates: ok"
