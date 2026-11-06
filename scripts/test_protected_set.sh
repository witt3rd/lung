#!/usr/bin/env bash
# Tier 1: the protected-set gate can fail. In a scratch repo holding every entry of scripts/protected-paths.txt, a change that modifies, deletes,
# renames out of, or adds into any entry must exit 1 naming the path; a docs-only change and an empty change must pass; a change that loosens the
# list and touches a path it dropped is still judged by the base's list. And the real list (the lander's own files and the signing keys, nothing else) must cover those files and point at files that exist.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); gate=$root/scripts/protected-set.sh; list=$root/scripts/protected-paths.txt
fail() { echo "tier1: protected-set: $*" >&2; exit 1; }
# the owner's classes: each must be listed (dropping one from the list fails here)
required="scripts/land-direct scripts/land-revert scripts/protected-paths.txt scripts/protected-set.sh"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
entries=(); while IFS= read -r l; do l=${l%%#*}; l=${l//[[:space:]]/}; [ -n "$l" ] && entries+=("$l"); done < "$list"   # entries keep a leading "?" (may not exist yet)
clean_entries=(); for e in "${entries[@]}"; do clean_entries+=("${e#\?}"); done
# a pattern entry (shell glob) is exercised through a concrete representative (`*` -> `fixture`)
paths=(); for e in "${clean_entries[@]}"; do case $e in */) paths+=("${e}fixture.txt");; *[*?[]*) paths+=("${e//\*/fixture}");; *) paths+=("$e");; esac; done
# every required class is exercised by name below (modify, delete, rename out): a name the list does not protect, by exact entry, directory OR pattern, fails there
for r in $required; do case " ${paths[*]} " in *" $r "*) ;; *) paths+=("$r");; esac; done
# every entry names something that exists in this repository (a typo is a silent hole)
for e in "${entries[@]}"; do case $e in \?*) continue;; esac; [ -n "$(git ls-files -- "$e" | sed -n 1p)" ] || [ -n "$(git ls-files --others --exclude-standard -- "$e" | sed -n 1p)" ] && ran_case || fail "entry '$e' matches no file"; done
git init -q -b main "$T/r"; cd "$T/r"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
mkdir docs scripts; echo doc > docs/a.md; cp "$list" scripts/protected-paths.txt
for p in "${paths[@]}"; do mkdir -p "$(dirname "$p")"; [ -e "$p" ] || echo base > "$p"; done
git add -A; git commit -qm base; base=$(git rev-parse HEAD)
check() {  # <name> <expected: pass|<path>> ; the working tree is the candidate head
  git add -A; git commit -qm "$1" --allow-empty; out=$("$gate" "$base" HEAD 2>/dev/null) && rc=0 || rc=$?
  if [ "$2" = pass ]; then [ "$rc" = 0 ] && ran_case || fail "$1: a clean change was refused ($out)"
  else [ "$rc" = 1 ] && ran_case || fail "$1: expected exit 1, got $rc"; grep -qxF "$2" <<<"$out" && ran_case || fail "$1: '$2' not reported (got: $out)"; fi
  git reset -q --hard "$base"
}
check empty pass
echo more >> docs/a.md; echo n > docs/new.md; check docs-only pass
# the widened list is precise, not a blanket: ordinary impl and test files, and near-miss names, are not the owner's
mkdir -p impl/Lung; echo x > impl/Lung/Skeleton.lean; echo x > scripts/test_core.sh; echo x > scripts/task-notes.md; echo x > scripts/validate.md; echo x > .configs; check ordinary-impl-and-near-misses pass
n=0
for p in "${paths[@]}"; do
  n=$((n+1))
  echo edited >> "$p"; check "modify $p" "$p"
  git rm -qf "$p"; check "delete $p" "$p"
  git mv "$p" "docs/moved-$n"; check "rename out of $p" "$p"
  echo added > "docs/in-$n"; check "docs only after $n" pass
  # adding a new file under a protected directory (a rename into the set)
  case "${clean_entries[$((n-1))]:-}" in */) git mv docs/a.md "${clean_entries[$((n-1))]}renamed-in"; check "rename into ${clean_entries[$((n-1))]}" "${clean_entries[$((n-1))]}renamed-in";; esac
done
# loosening the list does not help: the list as of the base judges the change, and the list's own edit is reported
grep -v "^scripts/land-direct$" scripts/protected-paths.txt > l.tmp && mv l.tmp scripts/protected-paths.txt; echo x >> scripts/land-direct
git add -A; git commit -qm loosen; out=$("$gate" "$base" HEAD 2>/dev/null) && fail "loosening the list passed"
printf '%s\n' "$out" | grep -xF scripts/land-direct >/dev/null && ran_case || fail "loosened path not reported"; printf '%s\n' "$out" | grep -xF scripts/protected-paths.txt >/dev/null && ran_case || fail "the list's own change not reported"
git reset -q --hard "$base"
# an unreadable or empty list, or an unknown revision, fails closed (exit 2), never open
: > e.txt; rc=0; PROTECTED_PATHS_FILE=$PWD/e.txt "$gate" "$base" HEAD >/dev/null 2>&1 || rc=$?; [ "$rc" = 2 ] && ran_case || fail "an empty list did not fail closed (rc=$rc)"
rc=0; "$gate" "$base" nosuchrev >/dev/null 2>&1 || rc=$?; [ "$rc" != 0 ] && ran_case || fail "an unknown revision passed"
# the list may be rewritten as patterns, never narrowed: --superset (also run against the base's list: no entry of main's list may lose its protection)
printf 'spec/\nscripts/a.sh\nscripts/b-*\n?scripts/c.py\n' > old.txt
sup() { "$gate" --superset old.txt new.txt 2>/dev/null; }
printf 'spec/\nscripts/a.sh\nscripts/b-*\nscripts/c.py\n' > new.txt; sup >/dev/null && ran_case || fail "an unchanged list is not a superset"
printf 'spec/\nscripts/*.sh\nscripts/b-*\nscripts/c.*\nextra/\n' > new.txt; sup >/dev/null && ran_case || fail "a list rewritten as wider patterns is not a superset"
printf 'spec/\nscripts/b-*\nscripts/c.py\n' > new.txt; if sup >/dev/null; then fail "a dropped path (scripts/a.sh) passed --superset"; fi; [ "$(sup || true)" = scripts/a.sh ] && ran_case || fail "--superset did not name the dropped path"
printf 'scripts/a.sh\nscripts/b-*\nscripts/c.py\n' > new.txt; if sup >/dev/null; then fail "a dropped directory (spec/) passed --superset"; fi
printf 'spec/\nscripts/a.sh\nscripts/b-1\nscripts/c.py\n' > new.txt; if sup >/dev/null; then fail "a pattern narrowed to one name passed --superset"; fi
: > new.txt; if sup >/dev/null; then fail "an empty list passed --superset"; fi
ran_done test_protected_set
echo "protected-set: every protected class fails (modify, delete, rename out/in), docs-only passes, a loosened list does not help, bad input fails closed: ok"
