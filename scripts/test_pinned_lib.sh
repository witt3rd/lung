#!/usr/bin/env bash
# Tier 1: the pinned-library gate (scripts/pinned-lib.py, docs/decisions/0015-pinned-library.md) can FAIL. On a scratch package checkout (scripts/attacks/pin-check.sh): the matching pin is ok and
# every mutation of it (a stale rev, an edited spec file, an extra spec file, a fork, a plain copy with no .git, an edited lock hash or rev, an unlocked package, a symlinked or missing spec path)
# is refused with its reason; a library that is not adopted yet is `absent`, not a failure; the lock is read strictly (a short hash, a reserved root, a duplicate, an unsafe path fail); `verdict`
# is what the closure gate reads; the real lock and the real tree pass; `protected` fails on a list that does not cover the lock, its tool and its test.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
fail() { echo "tier1: pinned-lib: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
tool=scripts/pinned-lib.py
chk=scripts/attacks/pin-check.sh
"$chk" none >"$T/o" 2>&1 || fail "the matching pin is refused: $(cat "$T/o")"
grep -q ': ok: rev and spec_hash match' "$T/o" || fail "the matching pin does not say ok"
want() {   # want MUTATION REGEX
  if "$chk" "$1" >"$T/o" 2>&1; then fail "mutation $1 passes verify (a gate that cannot fail)"; fi
  grep -Eq -- "$2" "$T/o" || fail "mutation $1 fails, but not for the reason ($2): $(tail -2 "$T/o" | tr '\n' ' ')"
}
want stale-rev 'stale rev'
want hash-mismatch 'spec_hash mismatch'
want extra-spec-file 'spec_hash mismatch'
want fork 'fork or a moved checkout'
want no-git 'not a git checkout'
want lock-hash 'spec_hash mismatch'
want lock-rev 'stale rev'
want unlocked 'not in the lock'
want symlink 'not a regular file'
want missing-path 'is missing or not a regular file'
# the real lock and the real tree
"$tool" verify >"$T/o" 2>&1 || fail "the tree's own lock does not verify: $(cat "$T/o")"
"$tool" protected >/dev/null 2>&1 || fail "the lock, its tool and its test are not protected"
[ "$("$tool" names | wc -l)" -ge 1 ] || fail "the lock names no library"
# the lock is read strictly; each of these is a hard error (exit 2), never a quiet skip
good=$(awk '!/^[[:space:]]*#/ && NF { print; exit }' scripts/pinned-libs.lock); set -- $good
rej() { printf '%s\n' "$2" > "$T/lock"; rc=0; "$tool" names --lock "$T/lock" >/dev/null 2>&1 || rc=$?; [ "$rc" = 2 ] || fail "a malformed lock line is accepted ($1)"; }
printf '%s\n' "$good" > "$T/lock"; [ "$("$tool" names --lock "$T/lock")" = "$1" ] || fail "a well-formed lock line is refused"
rej "a short rev" "$1 abc $3 $4 $5"; rej "a short hash" "$1 $2 abc $4 $5"; rej "a missing field" "$1 $2 $3 $4"; rej "a reserved root (LungSpec)" "$1 $2 $3 LungSpec $5"
rej "a reserved root (Lean)" "$1 $2 $3 Lean $5"; rej "an unsafe path" "$1 $2 $3 $4 ../x"; rej "an absolute path" "$1 $2 $3 $4 /etc"
printf '%s\n%s\n' "$good" "$good" > "$T/lock"; rc=0; "$tool" names --lock "$T/lock" >/dev/null 2>&1 || rc=$?; [ "$rc" = 2 ] || fail "a duplicate lock line is accepted"
# verdict: what the closure gate reads (`ROOT ok DIR HASH`, `ROOT absent - why`, `ROOT bad DIR why`)
verdicts=$("$tool" verdict); grep -Eq "^$4 (ok|absent) " <<<"$verdicts" || fail "verdict does not name the lock's root $4 as ok or absent"
# protected: a list that does not cover the lock fails and names it
grep -v 'scripts/pinned-libs.lock' scripts/protected-paths.txt > "$T/list"; rc=0; "$tool" protected --list "$T/list" >"$T/o" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q 'scripts/pinned-libs.lock' "$T/o" || fail "a protected list without the lock passes"
echo "tier1: pinned-lib: ok (a matching pin passes; a stale rev, an edited spec file, a fork, an unlocked package, an edited lock and a malformed lock all fail)"
