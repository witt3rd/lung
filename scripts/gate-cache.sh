#!/usr/bin/env bash
# The gate cache (docs/decisions/0014-gate-cache.md): a slow Tier 1 gate that PASSED on exactly these inputs is not run again on the same inputs.
#   scripts/gate-cache.sh key NAME      print the cache key of gate NAME (sha256 of its declared inputs)
#   scripts/gate-cache.sh inputs NAME   print the input files of gate NAME, one per line, sorted (the self-test compares them with what the gate's source names)
#   scripts/gate-cache.sh lookup NAME   HIT: print the stored stdout of the passing run, exit 0, and say so on stderr; MISS (or the cache is off): print nothing, exit 1
#   scripts/gate-cache.sh store NAME    record stdin as the stdout of a PASSING run of gate NAME on the inputs as they are now (callers store only on exit 0: a failure is never cached)
# A gate is cacheable only if it is a pure function of its declared inputs, so the declared set is a CONSERVATIVE over-approximation (a path it names, a whole source
# directory, the toolchain, every script for a gate that scans scripts/), and the date for a gate that reads the clock. A caller caches only its DEFAULT invocation (no
# argument that names another file), so a custom baseline or debt file can never be answered from an entry made with the committed one.
# LUNG_GATE_CACHE=off disables lookup and store (Tier 2 and the relabel-attack suite set it: they judge the full set); LUNG_GATE_CACHE=DIR picks the directory; the default is
# ~/.cache/lung-gates of the REAL home (Tier 1 swaps HOME for a private one half way: the account database does not move), so every worktree and run on the machine shares it.
# Soundness: a hit means "the same gate passed on the same bytes". Unknown NAME = no cache. Entries are written atomically; at most 30 per gate are kept.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."

cmd=${1:-}; name=${2:-}
case $cmd in key|inputs|lookup|store) ;; *) echo "usage: gate-cache.sh key|inputs|lookup|store NAME" >&2; exit 2;; esac
case $name in closure|closure-emit|trust-ledger) ;; *) echo "gate-cache: unknown gate '$name' (not cacheable)" >&2; [ "$cmd" = key ] || [ "$cmd" = inputs ] && exit 2; exit 1;; esac

# the files a gate reads (sorted, tracked or new, never ignored); what it scans as a directory is listed by `git ls-files -co`, so a new file under it counts at once
files() { git ls-files -co --exclude-standard -- "$@" | LC_ALL=C sort -u; }
common() { printf '%s\n' lean-toolchain lake-manifest.json lakefile.lean mise.toml scripts/gate-cache.sh; }
closure_inputs() {   # scripts/ClosureGate.lean: the module sources it measures, its lists, tier1.sh and list-tests.sh, the files its handlers name (the NAMES of the test scripts are added by key())
  { common; files spec impl substrate scripts/ClosureGate.lean 'scripts/closure-*.txt' scripts/tier1.sh scripts/list-tests.sh
    grep -ohE 'scripts/[A-Za-z0-9_.-]+' scripts/closure-handlers.txt 2>/dev/null || true; } | LC_ALL=C sort -u
}
inputs() {
  case $name in
    closure|closure-emit) closure_inputs;;
    trust-ledger)   # scripts/trust-ledger-check.sh greps impl, spec, substrate, scripts/ (tool names), the workflows, the build files and the ledger; it runs the closure --emit
      { common; closure_inputs; files spec impl substrate .github scripts docs/trust-ledger.md; } | LC_ALL=C sort -u;;
  esac
}
key() {
  local clock= tests=; case $name in closure|closure-emit) clock=$(date +%F); tests=$(files 'scripts/test_*.sh');; esac   # debt windows read today's date (ClosureGate.todayStr); the glob of test scripts is scripts/list-tests.sh
  local present=() f
  { echo "gate $name clock $clock lean $(lean --version 2>&1)"; echo "tests $tests"
    while IFS= read -r f; do if [ -f "$f" ]; then present+=("$f"); else echo "absent $f"; fi; done < <(inputs)
    [ ${#present[@]} -eq 0 ] || sha256sum -- "${present[@]}"; } | sha256sum | cut -c1-64
}
case $cmd in
  key) key; exit 0;;
  inputs) inputs; exit 0;;
esac
# off, or no usable directory: lookup is a miss (exit 1); store consumes its input and does nothing (exit 0: the cache is an accelerator, never a verdict)
if [ "${LUNG_GATE_CACHE:-}" = off ]; then [ "$cmd" != store ] || cat > /dev/null; [ "$cmd" = store ]; exit; fi
# the directory: LUNG_GATE_CACHE, else ~/.cache/lung-gates of the first writable home among (a) the home the toolchain is installed under (the self-hosted runner's account home is read-only; its
# mise home is not, and it persists between runs) and (b) the account's home. A cache that cannot be written is a MISS and a no-op store, never a failure: it is an accelerator, not a gate.
dir=${LUNG_GATE_CACHE:-}
if [ -z "$dir" ]; then
  l=$(command -v lean || true)
  for h in "${l%%/.local/share/mise/*}" "$(getent passwd "$(id -u)" | cut -d: -f6)"; do
    [ -n "$h" ] && [ "$h" != "$l" ] && [ -d "$h" ] && [ -w "$h" ] || continue
    dir=$h/.cache/lung-gates; break
  done
fi
if [ -z "$dir" ]; then if [ "$cmd" = store ]; then cat > /dev/null; exit 0; fi; exit 1; fi
k=$(key); entry=$dir/$name.$k
case $cmd in
  lookup)
    [ -f "$entry" ] || exit 1
    echo "gate-cache: hit $name ${k:0:12} (the same inputs passed before; LUNG_GATE_CACHE=off runs it)" >&2
    cat "$entry";;
  store)   # best effort: the input is always consumed (the caller's pipe must not break) and a failure to write is not an error
    if mkdir -p "$dir" 2>/dev/null && t=$(mktemp "$dir/.tmp.XXXXXX" 2>/dev/null); then
      { cat > "$t" && mv -f "$t" "$entry"; } 2>/dev/null || rm -f "$t"
      # keep the newest 30 entries of this gate
      ls -t "$dir"/"$name".* 2>/dev/null | sed '1,30d' | while IFS= read -r old; do rm -f "$old"; done || true
    else cat > /dev/null; fi
    exit 0;;
esac
