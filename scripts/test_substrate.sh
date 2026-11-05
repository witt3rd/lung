#!/usr/bin/env bash
# The C journal substrate against its contract (docs/trust-boundary.md, spec/LungSpec/Substrate.lean), with the
# syscalls interposed for failure injection (scripts/substrate_test/test_journal.c). No sanitizers: AGENTS.md, proofs replace them. Then the gate's negative self-test: nine mutants
# of journal.c (each breaks one assumption) must each be caught; a mutation that no longer applies fails the script (the check cannot
# silently pass).  Needs a C compiler and OpenSSL headers; the Lean runtime is not needed (a shim lean.h).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
T=scripts/substrate_test
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
CC=${CC:-gcc}
WRAP=-Wl,--wrap=open,--wrap=write,--wrap=fsync,--wrap=ftruncate,--wrap=close
build() {  # build SRC OUT [extra flags]
  $CC -std=c2x -O1 -g -Wall -Wextra -Werror -I "$T" \
      "$1" "$T/test_journal.c" $WRAP -o "$2" -lcrypto ${3:-}
}
build substrate/journal.c "$tmp/real"
timeout 120 "$tmp/real"; ran_case   # the control: the unmutated journal passes its own test

mutate() {  # mutate NAME OLD NEW: a copy of journal.c with the first OLD replaced by NEW
  python3 - "$1" "$2" "$3" "$tmp/$1.c" <<'PY'
import sys
name, old, new, out = sys.argv[1:]
s = open('substrate/journal.c').read()
if old not in s: sys.exit(f"mutant {name}: pattern not found in journal.c (update the self-test)")
open(out, 'w').write(s.replace(old, new, 1))
PY
  build "$tmp/$1.c" "$tmp/$1" -w     # a mutant must compile; only the test may reject it
  if timeout 120 "$tmp/$1" >/dev/null 2>&1; then echo "substrate: mutant $1 survived: the test cannot fail" >&2; exit 1; fi
  echo "substrate: mutant $1 caught"; ran_case
}
mutate no_file_fsync   'if (fsync(fd) != 0) { int e = errno; close(fd); return io_err("journal fsync", e); }
  close(fd);
  if (!existed' 'close(fd);
  if (!existed'
mutate ignore_fsync_err 'if (fsync(fd) != 0) { int e = errno; close(fd); return io_err("journal fsync", e); }
  close(fd);
  if (!existed' 'fsync(fd);
  close(fd);
  if (!existed'
mutate no_dir_fsync    '!existed && fsync_dir_of(p) != 0' '0'
mutate no_eintr_retry  'if (errno == EINTR) continue;' ''
mutate no_short_write  'off += (size_t)r;' 'off = n;'
mutate no_o_append     'O_WRONLY | O_APPEND | O_CREAT' 'O_WRONLY | O_CREAT'
mutate wide_mode       '0600);' '0644);'
mutate fd_leak         'if (fsync(fd) != 0) { int e = errno; close(fd); return io_err("journal fsync", e); }
  close(fd);
  if (!existed' 'if (fsync(fd) != 0) { int e = errno; return io_err("journal fsync", e); }
  close(fd);
  if (!existed'
mutate truncate_off_by_one '(off_t)len)' '(off_t)len + 1)'
ran_done test_substrate
echo "test_substrate: ok"
