#!/usr/bin/env bash
# The lung-specific keys of the trust ledger (docs/trust-ledger.md), printed one per line for `land-lean trust` (LAND_LEAN_TRUST_KEYS_CMD in .land/lean.conf).
# The tool derives the common ones (C and build files, externs, pins, toolchain, tools); this adds what only lung has: the wake path outside the proofs
# (decision 0016 section 12), every closure module that is a handler, boundary or UNVERIFIED (scripts/ClosureGate.lean --emit), the libraries linked,
# the commands impl/ runs, the hosts it talks to, the OS facilities it relies on.
export LC_ALL=C   # collation and glob order are the locale's unless pinned (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
{
  # the wake path outside the proofs (decision 0016 section 12): a directory the driver reads, and the two fleet-ops units the tick script says it depends on
  # (a unit lives in another repo, so its key is derived from the script's own words: deleting the words drops the key, and then the entry covers nothing and fails)
  { grep -rq '"resolutions"' impl --include='*.lean' && echo fs:resolutions
    grep -q 'Run it from a timer' scripts/chief-run && echo outside:tick-unit
    grep -q 'dead-man' scripts/chief-run && echo outside:dead-man || true; }
  # the closure: every handler / boundary / UNVERIFIED / refined module outside the proofs, and the toolchain roots
  lake env lean --run scripts/ClosureGate.lean --emit | awk '$1=="emit"{ if ($2=="toolchain") print "toolchain:" $3; else print "module:" $3 }' | sort -u
  # the kernel's pressure files the dispatcher's guard decides from (decision 0042; vbm-dispatcher 0.3.0)
  grep -rq '/proc/pressure' impl --include='*.lean' && echo os:psi || true
  # libraries linked, the runtime header, the system library bundle, the CA store
  { grep -ohE '"-l[a-z0-9]+"' lakefile.lean | tr -d '"' | sed 's/^-l/lib:/'; grep -q 'lean/lean.h' substrate/*.c && echo lean-runtime; echo libc
    grep -q 'ca-certificates' substrate/http.c && echo ca-bundle || true; } | sort -u
  # commands impl/ runs as processes (a spec may compose the command, an interpreter runs it: both count)
  grep -rhoE 'cmd := "[a-zA-Z0-9_-]+"' impl spec --include='*.lean' | sed -E 's/.*"(.*)"/tool:\1/'
  # ... and through the interpreters' `sh "tool"` helper (Lung.WorkMain): the same trust, spelled another way
  grep -rhoE '\.inr \("[a-zA-Z0-9_-]+"' spec --include='*.lean' | sed -E 's/.*"(.*)"/tool:\1/'   # ... and an effect a spec composes as a process call, `.inr ("tool", args, env)` (LungSpec.WorkSteps)
  grep -rhoE '\bsh "[a-zA-Z0-9_-]+"' impl --include='*.lean' | sed -E 's/.*"(.*)"/tool:\1/'
  # hosts impl/ talks to (a bare "https://api." prefix is not a host)
  grep -rhoE 'https?://[a-z0-9-]+(\.[a-z0-9-]+)+' impl --include='*.lean' | sed -E 's#https?://##' | sort -u | sed 's/^/host:/'
  # OS facilities the machine relies on
  { grep -rqE 'tryLock|flock' impl substrate && echo flock; grep -rq 'IO.FS.rename' impl && echo rename; grep -q fsync substrate/*.c && echo fsync
    grep -q eventfd substrate/*.c && echo eventfd; grep -q getaddrinfo substrate/*.c && echo dns; grep -rqE 'IO.Process.(spawn|output)' impl && echo process
    grep -rqE 'CLOCK_|time\(|"date"' impl substrate && echo clock || true; } | sed 's/^/os:/'
} | sort -u
