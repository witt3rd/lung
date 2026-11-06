#!/usr/bin/env bash
# The crew jail's read-only set for ONE repository: that repository's own lander files and signing keys, nothing else.
#   scripts/protected-jail.sh ROOT [REV]     prints the paths, colon-separated (LUNG_JAIL_PROTECT's form); REV: read the repository at that revision (git show / ls-tree), else its working tree
# Which list: ROOT's scripts/protected-paths.txt when it has one (lung's own form: one entry per line, "#" comments, "?" optional, a glob entry = the files that fit it);
# else the LAND_PROTECTED entries of its scripts/land.conf (the vbm-land lander's own list, space separated); else its scripts/land-direct alone. The last two add the signing keys (*.signers, *.pub).
# Used by scripts/task (the jail of a task, lung's or another repository's) and pool/enqueue (the refusal of an item that names a path no crew can write): one reading, two callers.
set -euo pipefail
root=${1:?usage: protected-jail.sh ROOT [REV]}; rev=${2:-}
show() { if [ -n "$rev" ]; then git -C "$root" show "$rev:$1" 2>/dev/null; else cat "$root/$1" 2>/dev/null; fi; }
files() { if [ -n "$rev" ]; then git -C "$root" ls-tree -r --name-only "$rev"; else git -C "$root" ls-files -co --exclude-standard; fi; }
entries=; own=   # own (set): the list is this repository's own file, whose plain entries are all there; another's lander list may name a file the repository lacks (the jail mounts only what exists)
if entries=$(show scripts/protected-paths.txt); then own=1
elif conf=$(show scripts/land.conf) && l=$(grep -E '^LAND_PROTECTED=' <<<"$conf" | tail -1) && [ -n "${l#LAND_PROTECTED=}" ]; then
  entries=$(tr -s ' \t' '\n\n' <<<"${l#LAND_PROTECTED=}"; printf '%s\n' '*.signers' '*.pub')
else entries=$(printf '%s\n' scripts/land-direct '*.signers' '*.pub'); fi
out=; mapfile -t all < <(files)
while IFS= read -r l || [ -n "$l" ]; do
  l=${l%%#*}; l=${l//[[:space:]]/}; l=${l#\?}; [ -n "$l" ] || continue
  case $l in
    *[*?[]*) for f in "${all[@]}"; do case $f in $l) out+="${out:+:}$f";; esac; done ;;   # $l is a shell glob, unquoted on purpose
    *) here=$own; for f in "${all[@]}"; do [ "$f" = "${l%/}" ] || [ "${f#"${l%/}"/}" != "$f" ] && { here=1; break; }; done
       [ -z "$here" ] || out+="${out:+:}${l%/}" ;;
  esac
done <<<"$entries"
printf '%s' "$out"
