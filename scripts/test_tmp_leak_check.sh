#!/usr/bin/env bash
# Tier 1: the leak check (scripts/tmp-leak-check.sh, applied by scripts/run-tests-parallel.sh: every test script runs under its own private /tmp) can fail and cannot be fooled by other
# processes: a fake test that leaves a directory, and one that leaves a file, in /tmp (a hard-coded path outside its TMPDIR) fails the run and is named; a fake test that cleans up, and one
# that leaves files under its own TMPDIR, pass; an entry another process made on the HOST's /tmp (a foreign fm-* directory) is not in a test's /tmp and does not fail anything.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
# the fake scripts live in the (git-ignored) build directory, not /tmp: a test runs with its own empty /tmp, where /tmp/x.sh would not exist
mkdir -p .lake; T=$(mktemp -d "$(pwd)/.lake/leak-selftest.XXXXXX"); trap 'rm -rf "$T"' EXIT
fail() { echo "test_tmp_leak_check: $*" >&2; exit 1; }
if ! scripts/tmp-leak-check.sh probe; then
  [ -z "${CI:-}" ] && ran_case || fail "bwrap cannot build a private /tmp on this CI runner"
  echo "test_tmp_leak_check: SKIPPED (bwrap unusable here)"; exit 0
fi
# fake NAME BODY: a fake test script; judge NAME...: run-tests-parallel over them (rc, stdout and stderr in $T/rc, $T/o, $T/e)
fake() { printf '#!/usr/bin/env bash\nset -e\n%s\necho "ran: %s: 1 cases"\n' "$2" "$1" > "$T/$1.sh"; }   # a fixture carries its ran-evidence line
judge() { local a=(); for n in "$@"; do a+=("$T/$n.sh"); done; if env -u LUNG_PRIVATE_TMP scripts/run-tests-parallel.sh "${a[@]}" >"$T/o" 2>"$T/e"; then echo 0 >"$T/rc"; else echo 1 >"$T/rc"; fi; }
host=$(mktemp -d /tmp/fm-remote-selftest.XXXXXX); : > "$host/x"   # a foreign entry on the outer /tmp, here for the whole run
fake clean 'd=$(mktemp -d); : > "$d/f"; rm -rf "$d"; [ ! -e "'"$host"'" ]'   # also: the foreign entry is not visible to the test
fake keeps ': > "$TMPDIR/left-in-own-tmpdir"'
judge clean keeps; [ "$(cat "$T/rc")" = 0 ] && ran_case || fail "a clean test, or one that keeps files in its own TMPDIR, failed: $(cat "$T/e")"
fake dir 'mkdir /tmp/audit_fixture1'   # hermetic-ok: the leak under test
judge clean dir; [ "$(cat "$T/rc")" = 1 ] && ran_case || fail "a leaked directory passed"
grep -q audit_fixture1 "$T/e" && grep -q "dir.sh" "$T/e" && ran_case || fail "the leaked directory, or the test that leaked it, was not named: $(cat "$T/e")"
fake file ': > /tmp/lung-store-1'   # hermetic-ok: the leak under test
judge file; [ "$(cat "$T/rc")" = 1 ] && ran_case || fail "a leaked file passed"
grep -q lung-store-1 "$T/e" && ran_case || fail "the leaked file was not named"
rm -rf "$host"
# a checkout that itself lives in /tmp (Tier 2's e2e nested Tier 1): the runner must still find its scripts, and the checkout is not a leak
R=$(mktemp -d /tmp/lung-leak-selftest.XXXXXX); mkdir -p "$R/scripts"; cp scripts/run-tests-parallel.sh scripts/tmp-leak-check.sh scripts/ran-evidence.sh "$R/scripts/"; : > "$R/scripts/heavy-tests.txt"   # hermetic-ok: the checkout under test lives in /tmp
printf '#!/usr/bin/env bash\nset -e\n: > "$TMPDIR/x"\necho "ran: fake: 1 cases"\n' > "$R/scripts/test_fake.sh"
if (cd "$R" && env -u LUNG_PRIVATE_TMP -u TMPDIR bash scripts/run-tests-parallel.sh scripts/test_fake.sh) >"$T/o" 2>"$T/e"; then :; else rm -rf "$R"; fail "a checkout under /tmp: its test script was not found or counted as a leak: $(cat "$T/e")"; fi
rm -rf "$R"
ran_done test_tmp_leak_check
echo "test_tmp_leak_check: ok (a checkout in /tmp keeps working; a leaked directory and a leaked file each fail and are named; clean tests pass; a foreign host entry is ignored)"
