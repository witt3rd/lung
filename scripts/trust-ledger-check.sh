#!/usr/bin/env bash
# Tier 1: the trust ledger (docs/trust-ledger.md) names everything outside our direct control that lung executes or depends on. The REQUIRED set is derived
# from the code, not from the ledger: every @[extern] symbol in the sources, every C/Python/CI file, every closure module that is a handler, boundary or UNVERIFIED
# (scripts/ClosureGate.lean --emit), the toolchain roots, the libraries lakefile.lean links, the tools impl/ and scripts/ call, the hosts impl/ talks to, the OS
# facilities it relies on. A new boundary with no entry FAILS; an entry covering nothing required FAILS. Prints `trust ledger: N entries ...` (scripts/land and
# scripts/deliver-pr quote it). The checker (scripts/trust_ledger.py) negative-self-tests itself on every run: remove any entry and it must fail.
# Usage: scripts/trust-ledger-check.sh [ledger]     (--count: only print N, no build needed)
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
ledger=${1:-docs/trust-ledger.md}
if [ "${1:-}" = --count ]; then grep -c '^### T[0-9]' docs/trust-ledger.md; exit 0; fi
# the gate cache (scripts/gate-cache.sh): the default invocation passed before on these very inputs -> replay its output; never for a custom ledger
if [ $# -eq 0 ] && scripts/gate-cache.sh lookup trust-ledger; then exit 0; fi
req=$(mktemp); trap 'rm -f "$req"' EXIT
{
  # the C and Python we execute, the CI that gates us, the build pins (files)
  { git ls-files 'substrate/*.c' 'impl/*.py' '.github/workflows/*' lean-toolchain mise.toml lakefile.lean scripts/chief-run; } | sed 's/^/file:/'
  # the wake path outside the proofs (decision 0016 section 12): a directory the driver reads, and the two fleet-ops units the tick script says it depends on
  # (a unit lives in another repo, so its key is derived from the script's own words: deleting the words drops the key, and then the entry covers nothing and fails)
  { grep -rq '"resolutions"' impl --include='*.lean' && echo fs:resolutions
    grep -q 'Run it from a timer' scripts/chief-run && echo outside:tick-unit
    grep -q 'dead-man' scripts/chief-run && echo outside:dead-man || true; }
  # every FFI symbol declared in Lean (private externs are invisible to the closure walk, so read the source; an unnamed one needs a key too)
  grep -rhE '^[[:space:]]*@\[extern' impl spec --include='*.lean' | sed -E 's/.*@\[extern[^"]*"([^"]+)".*/extern:\1/; t; s/.*/extern:UNNAMED/' | sort -u
  # the closure: every handler / boundary / UNVERIFIED / refined module outside the proofs, and the toolchain roots
  lake env lean --run scripts/ClosureGate.lean --emit | awk '$1=="emit"{ if ($2=="toolchain") print "toolchain:" $3; else print "module:" $3 }' | sort -u
  # the pinned libraries (docs/decisions/0015-pinned-library.md): one key per line of the protected lock, adopted or not
  scripts/pinned-lib.py names | sed 's/^/pin:/'
  # libraries linked, the runtime header, the system library bundle, the CA store
  { grep -ohE '"-l[a-z0-9]+"' lakefile.lean | tr -d '"' | sed 's/^-l/lib:/'; grep -q 'lean/lean.h' substrate/*.c && echo lean-runtime; echo libc
    grep -q 'ca-certificates' substrate/http.c && echo ca-bundle || true; } | sort -u
  # tools run as processes: literal commands in impl/, and a fixed watch-list found in scripts/ and the build file
  { grep -rhoE 'cmd := "[a-zA-Z0-9_-]+"' impl --include='*.lean' | sed -E 's/.*"(.*)"/\1/'
    for t in git gh doppler wt mise python3 bwrap jq flock lake leanchecker nanoda nm gcc cc timeout bash; do
      git ls-files scripts lakefile.lean | grep -v -e 'scripts/trust' | xargs grep -lw -- "$t" >/dev/null 2>&1 && echo "$t" || true; done; } | sort -u | sed 's/^/tool:/'
  # hosts impl/ talks to (a bare "https://api." prefix is not a host)
  grep -rhoE 'https?://[a-z0-9-]+(\.[a-z0-9-]+)+' impl --include='*.lean' | sed -E 's#https?://##' | sort -u | sed 's/^/host:/'
  # OS facilities the machine relies on
  { grep -rqE 'tryLock|flock' impl substrate && echo flock; grep -rq 'IO.FS.rename' impl && echo rename; grep -q fsync substrate/*.c && echo fsync
    grep -q eventfd substrate/*.c && echo eventfd; grep -q getaddrinfo substrate/*.c && echo dns; grep -rqE 'IO.Process.(spawn|output)' impl && echo process
    grep -rqE 'CLOCK_|time\(|"date"' impl substrate && echo clock || true; } | sed 's/^/os:/'
} | sort -u > "$req"
rc=0; out=$(python3 scripts/trust_ledger.py "$ledger" "$req") || rc=$?
printf '%s\n' "$out"
[ "$rc" = 0 ] || exit "$rc"
[ $# -ne 0 ] || printf '%s\n' "$out" | scripts/gate-cache.sh store trust-ledger   # only a PASS is stored
