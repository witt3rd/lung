#!/usr/bin/env bash
# LAND_AFFECTS_CMD for the lander's reuse rule (vbm-land README "Reuse"): paths on stdin, the paths they affect on stdout. A Lean source under spec/ or impl/ affects every source that
# imports it, transitively (the importers are what its change can break). A file that builds or judges everything (the build, the toolchain, the vendored libraries, the substrate, the
# scripts and gates, the ledgers, the settings) affects everything: it prints `*`, and the lander then validates. Any other path (docs, pool/, ...) affects only itself. Data and
# string handling only: no decision is read from prose.
set -euo pipefail
cd "$(dirname "$0")/.."
seeds=""
while IFS= read -r p; do
  case $p in
    spec/*.lean|impl/*.lean) m=${p#spec/}; m=${m#impl/}; m=${m%.lean}; seeds="$seeds ${m//\//.}"; echo "$p";;
    lakefile.lean|lean-toolchain|lake-manifest.json|mise.toml|vendor/*|substrate/*|scripts/*|docs/trust-ledger.md|docs/proof-ledger.md|.land/*|AGENTS.md) echo '*';;
    *) echo "$p";;
  esac
done
[ -n "$seeds" ] || exit 0
grep -rHE '^import ' --include='*.lean' spec impl | awk -v seeds="$seeds" '
  BEGIN { n = split(seeds, a, " "); for (i = 1; i <= n; i++) S[a[i]] = 1 }
  { i = index($0, ":"); f = substr($0, 1, i - 1); rest = substr($0, i + 1); sub(/^import +/, "", rest); imp[f] = imp[f] " " rest
    m = f; sub(/^(spec|impl)\//, "", m); sub(/\.lean$/, "", m); gsub("/", ".", m); mod[f] = m }
  END { do { ch = 0
      for (f in imp) if (!(f in D)) { k = split(imp[f], b, " "); for (j = 1; j <= k; j++) if (b[j] in S) { D[f] = 1; S[mod[f]] = 1; ch = 1; break } }
    } while (ch); for (f in D) print f }'
