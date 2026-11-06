#!/usr/bin/env bash
# Tier 1: scripts/protected-jail.sh, the crew jail's read-only set of ONE repository: its own lander files and signing keys, nothing else (scripts/task and pool/enqueue read it).
# Four shapes: a repository with scripts/protected-paths.txt (lung's own form: plain entries, an optional glob), one whose lander names LAND_PROTECTED in scripts/land.conf (a vbm-land repository),
# one with only a scripts/land-direct (fleet-ops), and one with no lander at all (nothing exists to protect). Read from the working tree and, with a REV, from that revision alone.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
fail() { echo "tier1: protected-jail: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
J=$(pwd)/scripts/protected-jail.sh
mk() { git init -q -b main "$T/$1"; }
seal() { git -C "$T/$1" add -A && git -C "$T/$1" commit -qm seed; }
mk a; mkdir -p "$T/a/scripts" "$T/a/keys"; printf '# list\nscripts/land-direct\nscripts/protected-paths.txt\n?*.pub\n' > "$T/a/scripts/protected-paths.txt"; : > "$T/a/scripts/land-direct"; : > "$T/a/keys/x.pub"; : > "$T/a/notes.md"; seal a
[ "$("$J" "$T/a")" = "scripts/land-direct:scripts/protected-paths.txt:keys/x.pub" ] && [ "$("$J" "$T/a" HEAD)" = "$("$J" "$T/a")" ] && ran_case || fail "a repository with scripts/protected-paths.txt: $("$J" "$T/a")"
mk b; mkdir -p "$T/b/scripts/land/bin" "$T/b/scripts/land.d"; : > "$T/b/scripts/land-direct"; : > "$T/b/scripts/land/bin/land-direct"; : > "$T/b/scripts/land.d/prepare"; : > "$T/b/scripts/land.signers"; : > "$T/b/README.md"
printf 'LAND_BASE=main\nLAND_PROTECTED=scripts/land.conf scripts/land.d/* scripts/land/* scripts/land-direct\n' > "$T/b/scripts/land.conf"; seal b
[ "$("$J" "$T/b" HEAD)" = "scripts/land.conf:scripts/land.d/prepare:scripts/land/bin/land-direct:scripts/land-direct:scripts/land.signers" ] && ran_case || fail "a vbm-land repository (LAND_PROTECTED and its signers): $("$J" "$T/b" HEAD)"
mk c; mkdir -p "$T/c/scripts"; : > "$T/c/scripts/land-direct"; : > "$T/c/scripts/tier1.sh"; seal c
[ "$("$J" "$T/c")" = "scripts/land-direct" ] && ran_case || fail "a repository with only scripts/land-direct: $("$J" "$T/c")"
mk d; : > "$T/d/README.md"; seal d
[ -z "$("$J" "$T/d")" ] && ran_case || fail "a repository with no lander has a protected set: $("$J" "$T/d")"
# the revision is read, not the working tree: a lander list the working tree loosened is still the revision's
printf 'LAND_PROTECTED=scripts/land.conf\n' > "$T/b/scripts/land.conf"
[ "$("$J" "$T/b" HEAD)" = "scripts/land.conf:scripts/land.d/prepare:scripts/land/bin/land-direct:scripts/land-direct:scripts/land.signers" ] && [ "$("$J" "$T/b")" = "scripts/land.conf:scripts/land.signers" ] && ran_case || fail "REV is not read from the revision"
ran_done test_protected_jail
echo "tier1: protected-jail: each repository's jail set is its own lander files and signing keys: ok"
