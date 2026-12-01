#!/usr/bin/env bash
# scripts/select-tests.sh (delta selection): verifies that the real repository's Lean import graph resolves (tree.ok == True,
# including generated aggregates LungSpec / Lung.Registry and vendored/required library roots), that delta selection narrows
# rather than falling back to all tests, and that a scratch repo with generated aggregates, required vendor libs, import
# closures, conservative fallbacks, and soundness checks behaves as specified.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
. scripts/git-hermetic.sh

root=$(pwd)
sel=$root/scripts/select-tests.py
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-select-tests.XXXXXX")
trap 'rm -rf -- "$T"' EXIT
fail() { echo "tier1: select-tests: $*" >&2; exit 1; }

# 1. Real repository: tree.ok must be True, aggregates resolved, and non-gate changes narrow selection (< all tests)
python3 - "$sel" "$root" <<'PY' && ran_case || fail "real repo Tree.ok is False or aggregates missing"
import importlib.util, sys
s = importlib.util.spec_from_file_location("st", sys.argv[1])
m = importlib.util.module_from_spec(s)
s.loader.exec_module(m)
t = m.Tree(sys.argv[2])
assert t.ok, "Tree.ok is False on real repo"
assert "LungSpec" in t.mod and len(t.imports["LungSpec"]) > 0, "LungSpec aggregate missing"
assert "Lung.Registry" in t.mod and len(t.imports["Lung.Registry"]) > 0, "Lung.Registry aggregate missing"
PY

all=$(scripts/list-tests.sh)
nall=$(wc -l <<<"$all")
real() { python3 "$sel" --files "$@" --tests $all | paste -sd' '; }
[ "$(real README.md | wc -w)" -lt "$nall" ] && ran_case || fail "README.md selected all $nall tests (fallback?)"
[ "$(real docs/decisions/0011-delta-selection.md | wc -w)" -lt "$nall" ] && ran_case || fail "docs/decisions/0011-delta-selection.md selected all $nall tests"
[ "$(real impl/Lung/ProtectedExe.lean | wc -w)" -lt "$nall" ] && ran_case || fail "impl/Lung/ProtectedExe.lean selected all $nall tests"
for f in AGENTS.md lakefile.lean scripts/select-tests.py; do
  [ "$(real "$f" | wc -w)" = "$nall" ] && ran_case || fail "unmapped/gate path $f did not select all $nall tests"
done

# 2. Scratch repository: exes ea (Lib.A) and eb (Lib.B) + Lung.Check (generated Lung.Registry) + lung-check-foo (generated Lung.RegistryFoo) + generated LungSpec + vendored lib
S=$T/s
mkdir -p "$S/impl/Lib" "$S/impl/Lung" "$S/spec/LungSpec" "$S/docs" "$S/scripts" "$S/vendor/vbm-x" "$S/.land/tool/lean"
cd "$S"
git init -q -b main .
cat > .gitignore <<'EOF'
/spec/LungSpec.lean
/impl/Lung/Registry*.lean
EOF
cat > lakefile.lean <<'EOF'
require «vbm-x» from "vendor/vbm-x"
require «land-ledger» from ".land/tool/lean"
lean_exe ea where
  root := `Lib.A
  srcDir := "impl"
lean_exe «eb» where
  root := `Lib.B
  srcDir := "impl"
lean_exe «lung-check» where
  root := `Lung.Check
  srcDir := "impl"
lean_exe «lung-check-foo» where
  root := `Lung.RegistryFoo
  srcDir := "impl"
EOF
cat > vendor/vbm-x/lakefile.lean <<'EOF'
lean_lib VbmX
lean_lib VbmXWire
lean_lib VbmXProofs
EOF
cat > .land/tool/lean/lakefile.toml <<'EOF'
name = "land-ledger"
[[lean_lib]]
name = "LandLedger"
roots = ["LandLedger", "LandWalk"]
EOF
cat > impl/Lib/A.lean <<'EOF'
import Lib.Common
import VbmXWire
EOF
cat > impl/Lib/B.lean <<'EOF'
import Lib.Common
import Lib.OnlyB
import Lean.Data.Json
import VbmXProofs.Foo
import LandLedger
EOF
: > impl/Lib/Common.lean
: > impl/Lib/OnlyB.lean
: > impl/Lib/Leaf.lean
cat > spec/LungSpec/S1.lean <<'EOF'
import VbmX
EOF
cat > spec/LungSpec/Ledger.lean <<'EOF'
import LungSpec
import LandWalk
EOF
cat > impl/Lung/S1Check.lean <<'EOF'
import LungSpec
namespace Lung.S1Check
def selfTest : IO UInt32 := pure 0
end Lung.S1Check
EOF
cat > impl/Lung/Check.lean <<'EOF'
import Lung.Registry
EOF

printf '.lake/build/bin/ea x\n' > scripts/test_a.sh
printf '.lake/build/bin/eb x\n# .lake/build/bin/ea only in prose\n' > scripts/test_b.sh
printf '.lake/build/bin/lung-check\n' > scripts/test_c.sh
printf '.lake/build/bin/lung-check-foo\n' > scripts/test_foo.sh
printf 'cat docs/x.md\n' > scripts/test_docs.sh
printf 'scripts/outer.sh\n' > scripts/test_scr.sh
printf 'bash scripts/inner.sh\n' > scripts/outer.sh
printf 'echo hi\n' > scripts/inner.sh
printf 'x\n' > docs/x.md
printf 'y\n' > docs/other.md
echo '#!/bin/sh' > scripts/tier1.sh
echo cfg > weird.cfg
echo '# a' > AGENTS.md
python3 "$sel" --write-map
git add -A && git commit -qm base

run() { python3 "$sel" --check --base main "$@" | paste -sd' '; }
expect() {
  local want=$1; shift; local got
  got=$(run "$@") && ran_case || fail "$* failed"
  [ "$got" = "$want" ] && ran_case || fail "changing '$*' selected [$got], wanted [$want]"
}
ALL="scripts/test_a.sh scripts/test_b.sh scripts/test_c.sh scripts/test_docs.sh scripts/test_foo.sh scripts/test_scr.sh"
ch() { git checkout -q -- .; git clean -fdq; for f in "$@"; do mkdir -p "$(dirname "$f")"; echo "change $RANDOM" >> "$f"; done; }

# tree.ok must be True in scratch repo even though spec/LungSpec.lean and impl/Lung/Registry*.lean are gitignored & absent
python3 -c "import importlib.util, sys; s=importlib.util.spec_from_file_location('st', sys.argv[1]); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); t=m.Tree('.'); assert t.ok; assert 'Lung.RegistryFoo' in t.mod and 'Lung.S1Check' in t.imports['Lung.RegistryFoo']" "$sel" && ran_case || fail "scratch Tree.ok or Lung.RegistryFoo was False"

ch impl/Lib/Common.lean;      expect "scripts/test_a.sh scripts/test_b.sh"
ch impl/Lib/A.lean;           expect "scripts/test_a.sh"
ch impl/Lib/OnlyB.lean;       expect "scripts/test_b.sh"
ch impl/Lib/Leaf.lean;        expect ""
ch spec/LungSpec/S1.lean;     expect "scripts/test_c.sh scripts/test_foo.sh"
ch spec/LungSpec/Ledger.lean; expect ""
ch docs/x.md;                 expect "scripts/test_docs.sh"
ch docs/other.md;             expect ""
ch scripts/inner.sh;          expect "scripts/test_scr.sh"

# Conservative fallbacks
for f in weird.cfg AGENTS.md lakefile.lean scripts/tier1.sh; do ch "$f"; expect "$ALL"; done
git checkout -q -- .; git clean -fdq; git rm -q docs/other.md; expect "$ALL"
git reset -q --hard; ch impl/Lib/Leaf.lean; echo 'import Lib.Nowhere' >> impl/Lib/Leaf.lean; expect "$ALL"
git reset -q --hard; git clean -fdq

# Soundness check (--check) rejects a stale map that drops a dependency
sed 's/ bin:eb//' scripts/tests-map.txt > "$T/stale.txt"
ch impl/Lib/B.lean
out=$(SELECT_MAP=$T/stale.txt python3 "$sel" --check --base main 2>&1) && fail "soundness check accepted stale map" || true
grep -q 'UNSOUND: affected tests not selected: scripts/test_b.sh' <<<"$out" && ran_case || fail "soundness error missing test_b: $out"

ran_done test_select_tests
echo "select-tests: tree.ok, umbrella/generated/vendor resolution, delta selection, fallbacks and soundness: ok"
