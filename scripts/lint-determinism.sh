#!/usr/bin/env bash
# Lint: a gate that compares against a golden, or counts, or picks "the first" must not depend on the machine it runs on. Directory order (readdir), glob
# expansion and `sort`/`ls` collation follow the AMBIENT LOCALE (en_US.UTF-8 ignores punctuation: "3--40.json" sorts before "3--4.json"; C says the
# opposite), so a golden pinned on a developer box went red on the CI runner (main, 12:15Z). The rules, per script under scripts/:
#   1. `ls`, `sort`, `uniq`, `comm`, `join` and a glob in a `for` need the script to say `export LC_ALL=C` (a line of its own) or, for sort/uniq/comm/join,
#      `LC_ALL=C` on the same line. A script that does not pin the locale is at the mercy of the caller's.
#   2. `find` lists in readdir order whatever the locale: its line must sort (`| LC_ALL=C sort`), or end the listing (`-quit`).
#   3. Lean (impl/, spec/), per top-level declaration (a block runs to the next column-0 line): a `readDir` (directory order) must be sorted
#      (`qsort`, `.sort`, `mergeSort`, `insertionSort`) or REDUCED (the declaration returns a bare `Nat`/`Bool`: `IO Nat`, `IO Bool`: a count or a test cannot
#      leak the order); a `Std.HashMap`/`HashSet` declaration must not iterate (`.toList`, `.toArray`, `.fold`, `.keys`, `.values`, `forM`, `forIn`) unless
#      it sorts or reduces the same way. A line that needs the exception says `-- determinism-ok`.
#   3b. Python: `os.listdir`, `glob.glob`, `os.scandir`, `.iterdir()` and `.glob(` must be wrapped in `sorted(`. 4. `env`/`printenv` piped on needs a sort.
# A shell/python line that needs the exception says `# determinism-ok` (and why). Usage: scripts/lint-determinism.sh [--files F...]
set -euo pipefail
cd "$(dirname "$0")/.."
cmdpos='(^|[|;&{]|\$\(|\([[:space:]])[[:space:]]*'
re_ls="${cmdpos}ls([[:space:]]+[-\"\$./'@][^=]*)?([|;&)}<>]|\$|[[:space:]]#)"
re_sort="${cmdpos}(sort|uniq|comm|join)([[:space:]]|\$)"
re_find="${cmdpos}find[[:space:]]"
re_glob='for[[:space:]]+[A-Za-z_]+[[:space:]]+in[[:space:]][^;]*[*?]|\$\(ls[[:space:]]'
re_py='(os\.listdir|glob\.glob|os\.scandir|\.iterdir|\.glob)\('
re_env="${cmdpos}(env|printenv)([[:space:]]*\||[[:space:]]*\$)"
# scan_lean FILE...: print file:line:text for every directory listing / hash-container iteration that escapes its declaration unsorted and unreduced
scan_lean() {
  awk '
    function flush(   i) {
      if (!ok && !sorted && !red) {
        for (i = 1; i <= nd; i++) printf "%s:%d: readDir order escapes unsorted (qsort it, reduce it to a Nat/Bool, or say -- determinism-ok): %s\n", F, dl[i], dt[i]
        if (hash) for (i = 1; i <= ni; i++) printf "%s:%d: hash container iterated unsorted (sort it, reduce it to a Nat/Bool, or say -- determinism-ok): %s\n", F, il[i], it[i]
      }
      nd = 0; ni = 0; ok = 0; sorted = 0; red = 0; hash = 0
    }
    FNR == 1 { flush(); F = FILENAME; incom = 0 }
    {
      raw = $0; l = raw
      if (incom) { if (l ~ /-\//) incom = 0; next }
      if (l ~ /\/-/ && l !~ /-\//) { incom = 1; if (l ~ /^[^ \t]/) flush(); next }
      if (raw ~ /determinism-ok/) ok = 1
      sub(/--.*$/, "", l)
      if (l ~ /^\/-/) next
      if (l ~ /^[^ \t]/) { flush(); if (l ~ /^[^=]*:[ \t]*(IO[ \t]+)?(Nat|Bool)[ \t]*:=/) red = 1 }
      if (l ~ /(qsort|\.sort[^A-Za-z]|mergeSort|insertionSort)/) sorted = 1
      if (l ~ /HashMap|HashSet/) hash = 1
      if (l ~ /readDir/) { nd++; dl[nd] = FNR; dt[nd] = raw }
      if (l ~ /\.(toList|toArray|fold|foldM|keys|keysArray|values|valuesArray|forM|forIn)([^A-Za-z]|$)/) { ni++; il[ni] = FNR; it[ni] = raw }
    }
    END { flush() }' "$@"
}
# scan FILE...: print file:line:text for every unpinned, order-dependent construct
scan() {
  local f pinned
  for f in "$@"; do
    pinned=0; grep -qE '^export LC_ALL=C([[:space:]]|$)' "$f" && pinned=1
    RE_LS=$re_ls RE_SORT=$re_sort RE_FIND=$re_find RE_GLOB=$re_glob RE_PY=$re_py RE_ENV=$re_env awk -v pinned="$pinned" -v F="$f" '
      BEGIN { ls_ = ENVIRON["RE_LS"]; sort_ = ENVIRON["RE_SORT"]; find_ = ENVIRON["RE_FIND"]; glob_ = ENVIRON["RE_GLOB"]; py_ = ENVIRON["RE_PY"]; env_ = ENVIRON["RE_ENV"] }
      /^[[:space:]]*#/ || /# determinism-ok/ { next }
      {
        l = $0; bad = ""
        if (!pinned && l ~ ls_) bad = "ls without export LC_ALL=C"
        else if (!pinned && l ~ sort_ && l !~ /LC_ALL=C/) bad = "sort-like command without LC_ALL=C"
        else if (l ~ find_ && l !~ /sort/ && l !~ /-quit/) bad = "find without sort (readdir order)"
        else if (!pinned && l ~ glob_ && l !~ /sorted\(/) bad = "glob/ls expansion without export LC_ALL=C"
        else if (l ~ py_ && l !~ /sorted\(/) bad = "directory listing not wrapped in sorted()"
        else if (l ~ env_ && l !~ /sort/) bad = "environment listing without sort"
        if (bad != "") printf "%s:%d: %s: %s\n", F, NR, bad, l
      }' "$f"
  done
}
# scan_any FILE...: the Lean files by the Lean rules, the rest by the shell/python rules
scan_any() {
  local lean=() other=() f
  for f in "$@"; do case "$f" in *.lean) lean+=("$f");; *) other+=("$f");; esac; done
  [ ${#other[@]} = 0 ] || scan "${other[@]}"
  [ ${#lean[@]} = 0 ] || scan_lean "${lean[@]}"
}
if [ "${1:-}" = --files ]; then shift; hits=$(scan_any "$@"); [ -z "$hits" ] || { echo "$hits" >&2; exit 1; }; exit 0; fi
# negative self-test: each known-bad script must be flagged (also through the exit status of the real entry point), each good one must pass
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
mk() { printf '%s\n' "$@" > "$t/s.sh"; }
for bad in 'ls "$d"' 'x=$(ls "$d")' 'cmd | sort -u' 'cmd | uniq -c' 'a | comm -12 - b' 'find . -type f' 'for f in "$d"/*; do echo "$f"; done' 'x=$(ls $d/*.msg)' \
           'files=$(os.listdir(d))' 'for p in glob.glob(d + "/*"): pass' 'env | grep X' '{ ls -R "$d" >&2; }'; do
  mk "$bad"; [ -n "$(scan "$t/s.sh")" ] || { echo "lint-determinism: self-test: did not flag: $bad" >&2; exit 1; }
  if scripts/lint-determinism.sh --files "$t/s.sh" 2>/dev/null; then echo "lint-determinism: self-test: exit 0 on: $bad" >&2; exit 1; fi
done
mk 'export LC_ALL=C' 'find . -type f' ; [ -n "$(scan "$t/s.sh")" ] || { echo "lint-determinism: self-test: find without sort passed under a pinned locale" >&2; exit 1; }
for ok in 'cmd | LC_ALL=C sort -u' 'find . -type f | LC_ALL=C sort' 'find . -name x -quit' 'ls "$d" # determinism-ok: count only' 'sorted(os.listdir(d))' 'cmd | grep foo' \
          'ls = body.split()' 'x=$(git ls-files)' 'echo "$A ls"' '$A ls | grep running >/dev/null' 'for i in $(seq 1 5); do :; done' 'for f in "${arr[@]}"; do :; done'; do
  mk "$ok"; [ -z "$(scan "$t/s.sh")" ] || { echo "lint-determinism: self-test: flagged a good line: $ok" >&2; exit 1; }
done
for pinned in 'ls "$d"' 'cmd | sort -u' 'for f in "$d"/*; do :; done' 'x=$(ls $d/*.msg)'; do
  mk 'export LC_ALL=C' "$pinned"; [ -z "$(scan "$t/s.sh")" ] || { echo "lint-determinism: self-test: flagged under export LC_ALL=C: $pinned" >&2; exit 1; }
done
# Lean: a def that returns a directory in readDir order, or iterates a hash container into its result, must be flagged; sorted, reduced and exempted ones pass
ml() { printf '%s\n' "$@" > "$t/s.lean"; }
chk_lean() {  # chk_lean bad|good LINE...
  local want=$1; shift; ml "$@"; local got; got=$(scan_any "$t/s.lean")
  if [ "$want" = bad ]; then
    [ -n "$got" ] || { echo "lint-determinism: self-test: did not flag the Lean: $*" >&2; exit 1; }
    if scripts/lint-determinism.sh --files "$t/s.lean" 2>/dev/null; then echo "lint-determinism: self-test: exit 0 on the Lean: $*" >&2; exit 1; fi
  else [ -z "$got" ] || { echo "lint-determinism: self-test: flagged a good Lean def: $*: $got" >&2; exit 1; }; fi
}
chk_lean bad 'def entries (d : System.FilePath) : IO (Array String) := do' '  let mut out := #[]' '  for e in (← d.readDir) do' '    out := out.push e.fileName' '  pure out'
chk_lean bad 'def names (d : System.FilePath) : IO (Array String) := do' '  pure ((← d.readDir).map (·.fileName))'
chk_lean bad 'def f (m : Std.HashMap String Nat) : List String :=' '  m.toList.map (·.1)'
chk_lean bad 'def f (m : Std.HashMap String Nat) : Nat := 0' '' 'def g (m : Std.HashMap String Nat) : Array Nat :=' '  m.fold (fun a _ v => a.push v) #[]'
chk_lean good 'def entries (d : System.FilePath) : IO (Array String) := do' '  let mut out := #[]' '  for e in (← d.readDir) do' '    out := out.push e.fileName' '  pure (out.qsort (· < ·))'
chk_lean good 'def count (d : System.FilePath) : IO Nat := do' '  let mut n := 0' '  for e in (← d.readDir) do' '    n := n + 1' '  pure n'
chk_lean good 'def has (d : System.FilePath) : IO Bool := do' '  pure ((← d.readDir).any (·.fileName == "x"))'
chk_lean good 'def f (m : Std.HashMap String Nat) : List String :=' '  (m.toList.map (·.1)).mergeSort'
chk_lean good 'def f (m : Std.HashMap String Nat) : Nat := m.fold (fun a _ v => a + v) 0'
chk_lean good 'def f (m : Std.HashMap String Nat) (k : String) : Option Nat := m[k]?'
chk_lean good '/-- the readDir of a dir, sorted -/' 'def a : Nat := 1' '/- a note: readDir' 'is a listing -/' 'def b : Nat := 2  -- readDir is mentioned here only'
chk_lean good 'def e (d : System.FilePath) : IO (Array String) := do' '  let es ← d.readDir  -- determinism-ok: consumers treat it as a set' '  pure (es.map (·.fileName))'
chk_lean bad 'def e (d : System.FilePath) : IO Nat := pure 0' '' 'def g (d : System.FilePath) : IO (Array String) := do' '  pure ((← d.readDir).map (·.fileName))'
files=$(git ls-files 'scripts/*.sh' scripts/wt scripts/land scripts/red-check scripts/task scripts/validate scripts/validate_gate scripts/validate_repo scripts/chief-run scripts/deliver-pr scripts/seed-queue scripts/githooks/pre-commit | grep -v '^scripts/lint-determinism.sh$' || true)
leanfiles=$(git ls-files 'impl/*.lean' 'spec/*.lean')   # the product; scripts/*.lean are the gates (toolchain-side, Name-ordered, their output is sorted by their callers)
# shellcheck disable=SC2086
hits=$(scan $files; scan_lean $leanfiles)
[ -z "$hits" ] || { echo "tier1: locale/readdir-order dependent constructs (pin the locale: export LC_ALL=C; sort what find lists; or say # determinism-ok):" >&2; echo "$hits" >&2; exit 1; }
echo "lint-determinism: ok"
