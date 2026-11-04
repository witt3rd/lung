#!/usr/bin/env bash
# Lint: a gate that compares against a golden, or counts, or picks "the first" must not depend on the machine it runs on. Directory order (readdir), glob
# expansion and `sort`/`ls` collation follow the AMBIENT LOCALE (en_US.UTF-8 ignores punctuation: "3--40.json" sorts before "3--4.json"; C says the
# opposite), so a golden pinned on a developer box went red on the CI runner (main, 12:15Z). The rules, per script under scripts/:
#   1. `ls`, `sort`, `uniq`, `comm`, `join` and a glob in a `for` need the script to say `export LC_ALL=C` (a line of its own) or, for sort/uniq/comm/join,
#      `LC_ALL=C` on the same line. A script that does not pin the locale is at the mercy of the caller's.
#   2. `find` lists in readdir order whatever the locale: its line must sort (`| LC_ALL=C sort`), or end the listing (`-quit`).
#   3. Python: `os.listdir`, `glob.glob`, `os.scandir`, `.iterdir()` and `.glob(` must be wrapped in `sorted(`. 4. `env`/`printenv` piped on needs a sort.
# A line that needs the exception says `# determinism-ok` (and why). Usage: scripts/lint-determinism.sh [--files F...]
set -euo pipefail
cd "$(dirname "$0")/.."
cmdpos='(^|[|;&{]|\$\(|\([[:space:]])[[:space:]]*'
re_ls="${cmdpos}ls([[:space:]]+[-\"\$./'@][^=]*)?([|;&)}<>]|\$|[[:space:]]#)"
re_sort="${cmdpos}(sort|uniq|comm|join)([[:space:]]|\$)"
re_find="${cmdpos}find[[:space:]]"
re_glob='for[[:space:]]+[A-Za-z_]+[[:space:]]+in[[:space:]][^;]*[*?]|\$\(ls[[:space:]]'
re_py='(os\.listdir|glob\.glob|os\.scandir|\.iterdir|\.glob)\('
re_env="${cmdpos}(env|printenv)([[:space:]]*\||[[:space:]]*\$)"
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
if [ "${1:-}" = --files ]; then shift; hits=$(scan "$@"); [ -z "$hits" ] || { echo "$hits" >&2; exit 1; }; exit 0; fi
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
files=$(git ls-files 'scripts/*.sh' scripts/wt scripts/land scripts/red-check scripts/task scripts/validate scripts/validate_gate scripts/validate_repo scripts/chief-run scripts/deliver-pr scripts/seed-queue scripts/githooks/pre-commit | grep -v '^scripts/lint-determinism.sh$' || true)
# shellcheck disable=SC2086
hits=$(scan $files)
[ -z "$hits" ] || { echo "tier1: locale/readdir-order dependent constructs (pin the locale: export LC_ALL=C; sort what find lists; or say # determinism-ok):" >&2; echo "$hits" >&2; exit 1; }
echo "lint-determinism: ok"
