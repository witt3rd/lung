#!/usr/bin/env bash
# Offline test of `pool/enqueue add`: an item whose `files:` names a path no crew can write (read-only in the crew jail, in the protected set, outside the repository) is refused BEFORE it is sent
# (no pool message, so no prebuild and no model call), with the path and what to do, by the delegation's own classification (LungSpec.Feasibility.judge, through `lung-check --item-files`);
# an item naming only writable files, or `discover`, is sent. The queue is a stub that records what it was sent.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: pool enqueue: $1" >&2; cat "$T/err" >&2; exit 1; }
printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$*" >> %s/sent\nexit 0\n' "$T" > "$T/q"; chmod +x "$T/q"
add() {  # add ID FILES: the brief of a lung item naming FILES
  printf 'intent: do the thing\ndone-when: it is done\nfiles: %s\n' "$2" > "$T/brief-$1"
  LUNG_Q="$T/q" LUNG_HOME="$T/home" pool/enqueue add "$1" --brief "$T/brief-$1" --no-backlog > "$T/out" 2> "$T/err" && return 0 || return 1
}
: > "$T/sent"; n=0
add a1 "docs/limits.md, impl/Lung/Http.lean, spec/LungSpec/Pool.lean, scripts/tier1.sh, AGENTS.md" && grep -q "^send pool a1 " "$T/sent" && ran_case || fail "an item naming writable files was not sent"
add a2 "discover" && grep -q "^send pool a2 " "$T/sent" && ran_case || fail "an item naming no files (discover) was not sent"
for c in "scripts/land-direct|readOnlyPath: scripts/land-direct" "docs/a.md, scripts/protected-set.sh|readOnlyPath: scripts/protected-set.sh" "keys/crew.pub|protectedPath: keys/crew.pub" "/etc/passwd|badPath: /etc/passwd"; do
  files=${c%%|*}; want=${c#*|}; n=$((n + 1))
  if add "r$n" "$files"; then fail "an item naming $files was sent"; fi
  grep -q "^enqueue: refused: the item names a path no crew can write ($want).*What to do: give the item to a human lane" "$T/err" && ! grep -q "^send pool r$n " "$T/sent" && ran_case \
    || fail "the refusal of $files does not name the path and what to do, or the item was sent"
done
ran_done test_pool_enqueue
echo "pool enqueue: an item naming a path no crew can write is refused with the path and what to do, before any send; the rest are sent: ok"
