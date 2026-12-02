#!/usr/bin/env bash
# Offline process-boundary test of `lung-protected ROOT [REV]` (LungSpec.ProtectedPlan, LungSpec.JailProtect):
# - .land/land.conf-only repo (vbm-land consumer shape): protects LAND_PROTECTED globs/paths + *.signers + *.pub.
# - scripts/land.conf repo: protects its LAND_PROTECTED globs/paths + *.signers + *.pub, and wins over .land/land.conf when both exist.
# - scripts/protected-paths.txt repo: own list wins over both land.conf files, keeps plain entries even when absent, drops comments/whitespace/leading ?.
# - Bare repo (no protected-paths.txt or land.conf): falls back to scripts/land-direct + *.signers + *.pub.
# - REV argument reads the committed tree at that revision rather than uncommitted working-tree edits.
# - Invalid CLI usage (0 or 3+ args) and bad git root/rev exit 2 with empty stdout and stderr naming the error.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
. scripts/git-hermetic.sh

P=$PWD/.lake/build/bin/lung-protected
[ -x "$P" ] || { echo "tier1: protected: missing binary $P" >&2; exit 1; }

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-protected-test.XXXXXX")
trap 'rm -rf -- "$T"' EXIT

fail() { echo "tier1: protected: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }

init_repo() {
  local dir=$1
  mkdir -p "$dir"
  git init -q -b main "$dir"
  git -C "$dir" config user.email "lung-test@lung.invalid"
  git -C "$dir" config user.name "lung-test"
}

write_file() {
  local path=$1 content=$2
  mkdir -p "$(dirname "$path")"
  printf '%s' "$content" > "$path"
}

runp() {
  local rc=0
  "$P" "$@" > "$T/out" 2> "$T/err" || rc=$?
  printf '%s' "$rc" > "$T/rc"
}

assert_ok() {
  local label=$1 want=$2 got rc
  rc=$(cat "$T/rc")
  got=$(cat "$T/out")
  [ "$rc" = 0 ] && [ ! -s "$T/err" ] && [ "$got" = "$want" ] && ran_case ||
    fail "$label: expected exit=0 out='$want' empty stderr, got exit=$rc out='$got'"
}

assert_fail2() {
  local label=$1 pattern=$2 rc
  rc=$(cat "$T/rc")
  [ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -qE "$pattern" "$T/err" && ran_case ||
    fail "$label: expected exit=2 empty stdout matching '$pattern', got exit=$rc out='$(cat "$T/out")'"
}

# 1. .land/land.conf-only repo (vbm-land consumer shape): no scripts/land.conf, no scripts/protected-paths.txt
R1="$T/dotland-only"
init_repo "$R1"
write_file "$R1/.land/land.conf" $'# vbm-land\nLAND_BASE=main\nLAND_PROTECTED=.land/* .lung/* ?scripts/absent.pub\n'   # select: data
write_file "$R1/.land/land-direct" $'#!/usr/bin/env bash\n'   # select: data
write_file "$R1/.lung/tool" $'bin\n'   # select: data
write_file "$R1/keys/a.pub" $'pub\n'   # select: data
write_file "$R1/keys/b.signers" $'sig\n'   # select: data
write_file "$R1/src/app.txt" $'app\n'   # select: data
git -C "$R1" add -A && git -C "$R1" commit -qm "dotland-only"

runp "$R1"
assert_ok "dotland-only working tree" ".land/land-direct:.land/land.conf:.lung/tool:keys/b.signers:keys/a.pub"   # select: data

# 2. scripts/land.conf repo (without .land/land.conf)
R2="$T/scripts-conf"
init_repo "$R2"
write_file "$R2/scripts/land.conf" $'LAND_BASE=main\nLAND_PROTECTED=scripts/land-direct ?scripts/missing.txt\n'   # select: data
write_file "$R2/scripts/land-direct" $'#!/usr/bin/env bash\n'   # select: data
write_file "$R2/keys/a.pub" $'pub\n'   # select: data
write_file "$R2/README.md" $'hi\n'   # select: data
git -C "$R2" add -A && git -C "$R2" commit -qm "scripts-conf"

runp "$R2"
assert_ok "scripts/land.conf working tree" "scripts/land-direct:keys/a.pub"   # select: data

# 3. scripts/land.conf wins over .land/land.conf when both exist
R3="$T/scripts-wins"
init_repo "$R3"
write_file "$R3/scripts/land.conf" $'LAND_PROTECTED=scripts/land-direct\n'   # select: data
write_file "$R3/.land/land.conf" $'LAND_PROTECTED=.land/*\n'   # select: data
write_file "$R3/scripts/land-direct" $'#!/usr/bin/env bash\n'   # select: data
write_file "$R3/.land/land-direct" $'#!/usr/bin/env bash\n'   # select: data
git -C "$R3" add -A && git -C "$R3" commit -qm "scripts-wins"

runp "$R3"
assert_ok "scripts/land.conf wins over .land/land.conf" "scripts/land-direct"   # select: data

# 4. scripts/protected-paths.txt wins over both land.conf files
R4="$T/own-list"
init_repo "$R4"
write_file "$R4/scripts/protected-paths.txt" $'# own list\nscripts/custom.sh\n?scripts/optional-missing.txt\n?*.pub\n'   # select: data
write_file "$R4/scripts/land.conf" $'LAND_PROTECTED=scripts/land-direct\n'   # select: data
write_file "$R4/.land/land.conf" $'LAND_PROTECTED=.land/*\n'   # select: data
write_file "$R4/scripts/custom.sh" $'#!/usr/bin/env bash\n'   # select: data
write_file "$R4/scripts/land-direct" $'#!/usr/bin/env bash\n'   # select: data
write_file "$R4/.land/land-direct" $'#!/usr/bin/env bash\n'   # select: data
write_file "$R4/keys/a.pub" $'pub\n'   # select: data
git -C "$R4" add -A && git -C "$R4" commit -qm "own-list"

runp "$R4"
assert_ok "own protected-paths.txt wins" "scripts/custom.sh:scripts/optional-missing.txt:keys/a.pub"   # select: data

# 5. Bare repo (neither protected-paths.txt nor land.conf): default scripts/land-direct + *.signers + *.pub
R5="$T/bare"
init_repo "$R5"
write_file "$R5/scripts/land-direct" $'#!/usr/bin/env bash\n'   # select: data
write_file "$R5/keys/a.pub" $'pub\n'   # select: data
write_file "$R5/keys/b.signers" $'sig\n'   # select: data
write_file "$R5/notes.txt" $'n\n'   # select: data
git -C "$R5" add -A && git -C "$R5" commit -qm "bare"

runp "$R5"
assert_ok "bare fallback" "scripts/land-direct:keys/b.signers:keys/a.pub"   # select: data

# 6. REV argument reads committed revision rather than uncommitted working-tree edits
write_file "$R1/.land/land.conf" $'LAND_PROTECTED=src/*\n'   # select: data
runp "$R1" HEAD
assert_ok "REV reads committed tree" ".land/land-direct:.land/land.conf:.lung/tool:keys/b.signers:keys/a.pub"   # select: data
runp "$R1"
assert_ok "working tree reflects uncommitted edit" "src/app.txt:keys/b.signers:keys/a.pub"

# 7. Usage and git-listing errors exit 2 with empty stdout
runp
assert_fail2 "0 args" '^usage: lung-protected ROOT \[REV\]$'
runp "$R1" HEAD extra
assert_fail2 "3 args" '^usage: lung-protected ROOT \[REV\]$'
runp "$T/does-not-exist"
assert_fail2 "missing root" '^lung-protected: git cannot list the files of '
runp "$R1" nonexistent-rev
assert_fail2 "bad rev" '^lung-protected: git cannot list the files of '

ran_done test_protected
