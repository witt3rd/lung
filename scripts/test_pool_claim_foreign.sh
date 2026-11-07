#!/usr/bin/env bash
# Tier 1: the pool runs items for ANY repository of ours, not only lung (pool/claim, pool/repo-cache, pool/enqueue). Mock worker, a local bare repository per project (LUNG_REPO_URL_BASE), the interim git queue on a local remote.
#  1. a project that is a witt3rd repository by name: the claim clones it into the host's clone cache on first use, makes the worktree from the freshly fetched origin/main (a commit made AFTER the clone is in it),
#     runs lung's own scripts/task against it, and the verified commit lands THROUGH THAT REPOSITORY'S OWN scripts/land-direct (a stand-in lander that pushes to the bare remote): the item ends `landed` with the sha on main, the
#     worktree and its branch are gone, and the file is on the repository's main;
#  2. a repository with no scripts/land-direct ends blocked(noLander): nothing is pushed by any other route (its main did not move), and the agent's commit stays on its branch;
#  3. the jail: the repository's own lander files are read-only to the crew (scripts/protected-jail.sh), tested in scripts/test_protected_jail.sh; here a project name that is not a repository name is blocked(badProject).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
fail() { echo "tier1: pool claim foreign: $*" >&2; [ ! -f "${T:-/x}/log" ] || tail -n 25 "$T/log" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export LUNG_HOME=$T/home LUNG_REPO_URL_BASE=$T/urls LUNG_WORKER=mock LUNG_HOST=h1 LUNG_Q=$(pwd)/pool/lung-q-git LUNG_QUEUE_REMOTE=$T/queue.git LUNG_QUEUE_BRANCH=q PYTHONDONTWRITEBYTECODE=1
mkdir -p "$T/urls" "$LUNG_HOME"
git init -q --bare "$T/queue.git"; pool/lung-q-git open pool >/dev/null
# two repositories of ours: `withlander` (its lander pushes to its bare remote, as vbm-land does) and `nolander`
mk() {  # mk NAME LANDER(yes|no)
  mkdir -p "$T/seed-$1/scripts" "$T/seed-$1/docs"; printf '# %s\n' "$1" > "$T/seed-$1/README.md"; printf '# scratch\n' > "$T/seed-$1/AGENTS.md"
  if [ "$2" = yes ]; then printf '#!/usr/bin/env bash\nset -euo pipefail\ngit fetch -q origin main && git rebase -q origin/main && git push -q origin HEAD:main\nprintf "{\\"sha\\":\\"%%s\\",\\"result\\":\\"landed\\",\\"exit\\":0}\\n" "$(git rev-parse HEAD)"\n' > "$T/seed-$1/scripts/land-direct"; chmod +x "$T/seed-$1/scripts/land-direct"; fi
  git init -q -b main "$T/seed-$1" && git -C "$T/seed-$1" add -A && git -C "$T/seed-$1" commit -qm seed && git clone -q --bare "$T/seed-$1" "$T/urls/$1.git"
}
mk withlander yes; mk nolander no
jq -n --arg root "$(pwd)" '{id:"h1",capacity:2,labels:["lean"],loadCeil:100000,diskFloorGB:0,memFloorGB:0,repos:{lung:$root},lung_bin:($root+"/.lake/build/bin/lung-agent"),wall_s:300,model:"mock",budget:100000,calls_per_hour:1000,verify_rounds:1}' > "$T/host.json"
export LUNG_HOST_PROFILE=$T/host.json
add() {  # add ID PROJECT
  printf 'project: %s\nintent: add a pilot page\ndone-when: docs/pilot-%s.md exists\nfiles: discover\nlabels: none\nmock: ok\n' "$2" "$1" > "$T/brief-$1"
  pool/enqueue add "$1" --brief "$T/brief-$1" --no-backlog >/dev/null || fail "enqueue of $1 failed"
}
tick() { timeout 300 pool/claim --run > "$T/log" 2>&1 || fail "the claim tick failed"; }
outcome() { pool/lung-q-git outcomes pool | jq -r --arg i "$1" 'select(.id==$i) | .body | [.outcome, .kind, (.landedSha // "")] | @tsv'; }
add a1 withlander
tick
[ "$(outcome a1 | cut -f1,2)" = "$(printf 'landed\tverified')" ] && ran_case || fail "a verified item of another repository did not end landed(verified): $(outcome a1)"
sha=$(outcome a1 | cut -f3); [ -n "$sha" ] && [ "$(git -C "$T/urls/withlander.git" rev-parse --short=7 main)" = "$sha" ] && ran_case || fail "the landed sha ($sha) is not the repository's main"
git -C "$T/urls/withlander.git" show main:docs/pilot-a1.md | grep -q 'made by h1 for a1' && ran_case || fail "the file is not on the repository's main"
[ -d "$LUNG_HOME/repos/withlander/.git" ] && ran_case || fail "the repository was not cloned into the host's cache"
[ ! -e "$LUNG_HOME/repos/withlander.wt/agent-a1" ] && ! git -C "$LUNG_HOME/repos/withlander" rev-parse --verify -q refs/heads/agent/a1 >/dev/null && [ -z "$(ls "$LUNG_HOME/runs")" ] && ran_case || fail "the worktree, branch or run record of a landed item is still there"
# the worktree starts from the FRESHLY fetched origin/main: a commit that reached the remote after the clone is in the next item's worktree
git clone -q "$T/urls/withlander.git" "$T/other" && echo later > "$T/other/later.txt" && git -C "$T/other" add -A && git -C "$T/other" commit -qm later && git -C "$T/other" push -q origin HEAD:main
add a2 withlander; tick
[ "$(outcome a2 | cut -f1)" = landed ] && git -C "$T/urls/withlander.git" show main:later.txt >/dev/null && git -C "$T/urls/withlander.git" show main:docs/pilot-a2.md >/dev/null && ran_case || fail "the second item did not start from the fresh origin/main (later.txt lost) or did not land"
# a repository without a lander: blocked(noLander), nothing pushed
before=$(git -C "$T/urls/nolander.git" rev-parse main)
add b1 nolander; tick
[ "$(outcome b1 | cut -f1,2)" = "$(printf 'blocked\tnoLander')" ] && ran_case || fail "an item of a repository with no lander did not end blocked(noLander): $(outcome b1)"
[ "$(git -C "$T/urls/nolander.git" rev-parse main)" = "$before" ] && git -C "$LUNG_HOME/repos/nolander" rev-parse --verify -q refs/heads/agent/b1 >/dev/null && ran_case || fail "the repository with no lander moved, or its agent branch was not kept"
# the host profile's per-project keys: a repository of ANOTHER organisation (repo_urls: a clone url the default witt3rd base does not give), its own lander command (landers), a setup run by the harness before the agent (prep) and a toolchain on PATH (tools)
mk altorg no; mv "$T/urls/altorg.git" "$T/elsewhere-altorg.git"; git clone -q "$T/elsewhere-altorg.git" "$T/alt-work"; mkdir -p "$T/tools/bin"; printf '#!/bin/sh\necho faketool-here\n' > "$T/tools/bin/faketool"; chmod +x "$T/tools/bin/faketool"
mkdir -p "$T/alt-work/scripts"; printf '#!/usr/bin/env bash\nset -euo pipefail\n[ "$1" = --go ] || exit 9\ngit fetch -q origin main && git rebase -q origin/main && git push -q origin HEAD:main\nprintf "{\\"sha\\":\\"%%s\\",\\"result\\":\\"landed\\",\\"exit\\":0}\\n" "$(git rev-parse HEAD)"\n' > "$T/alt-work/scripts/land-alt"; chmod +x "$T/alt-work/scripts/land-alt"
printf 'LAND_GATES_CMD=git diff --name-only "$LAND_BASE_REF" HEAD | grep -q "^docs/pilot-"\n' > "$T/alt-work/scripts/land.conf"   # a fast check that reads HEAD: green only if the agent's UNCOMMITTED page is seen (scripts/verify-committed, in the jail and out of it)
git -C "$T/alt-work" add -A && git -C "$T/alt-work" commit -qm lander && git -C "$T/alt-work" push -q origin HEAD:main
jq --arg u "$T/elsewhere-altorg.git" --arg t "$T/tools" '. + {repo_urls:{altorg:$u}, landers:{altorg:"scripts/land-alt --go"}, prep:{altorg:"echo prepped > .prep-marker; faketool > .prep-path"}, tools:{altorg:[$t]}}' "$T/host.json" > "$T/host2.json" && mv "$T/host2.json" "$T/host.json"
add d1 altorg; tick
[ "$(outcome d1 | cut -f1,2)" = "$(printf 'landed\tverified')" ] && [ -d "$LUNG_HOME/repos/altorg/.git" ] && ran_case || fail "a project with a repo_urls entry and its own lander did not land: $(outcome d1) $(tail -n 5 "$T/log")"
[ "$(git -C "$T/elsewhere-altorg.git" show main:.prep-marker)" = prepped ] && [ "$(git -C "$T/elsewhere-altorg.git" show main:.prep-path)" = faketool-here ] && ran_case || fail "the profile's prep did not run in the worktree with the project's tools on PATH"
git -C "$T/elsewhere-altorg.git" show main:docs/pilot-d1.md >/dev/null&& ran_case || fail "the file is not on the other organisation's main"
# a prep that fails: blocked(prepFailed), no agent, nothing pushed
jq '.prep.altorg = "exit 3"' "$T/host.json" > "$T/host2.json" && mv "$T/host2.json" "$T/host.json"; before=$(git -C "$T/elsewhere-altorg.git" rev-parse main)
add d2 altorg; tick
[ "$(outcome d2 | cut -f1,2)" = "$(printf 'blocked\tprepFailed')" ] && [ "$(git -C "$T/elsewhere-altorg.git" rev-parse main)" = "$before" ] && ran_case || fail "a failing prep did not end blocked(prepFailed): $(outcome d2)"
# a project that is not a repository name
printf '{"project":"x/../y","intent":"i","done_when":"d","files":"discover","needs":[],"mock":"ok"}' > "$T/bad.json"; pool/lung-q-git send pool c1 "$(cat "$T/bad.json")" >/dev/null
tick; [ "$(outcome c1 | cut -f1,2)" = "$(printf 'blocked\tbadProject')" ] && ran_case || fail "a project that is not a repository name was not blocked(badProject): $(outcome c1)"
# pool/task: ONE command enqueues a real task for any repository and reads its row back
export LUNG_Q=$(pwd)/pool/lung-q-git
id=$(pool/task withlander "Fix the   typo in docs" --done-when "docs/pilot-x.md exists" --files docs/x.md --priority 2 2>"$T/err") || fail "pool/task refused: $(cat "$T/err")"
[[ $id =~ ^withlander-fix-the-typo-in-docs-[0-9a-f]{6}$ ]] && [ "$(pool/lung-q-git snapshot pool | jq -r --arg i "$id" 'select(.body.id==$i) | [.body.project, .body.priority, .body.files, .body.keys[0]] | @tsv')" = "$(printf 'withlander\t2\tdocs/x.md\tfile:withlander:docs/x.md')" ] && ran_case || fail "pool/task did not mint the id from repo and intent, or enqueue the item: $id"
[ "$(pool/task --status "$id" | tail -n 1 | awk '{print $1, $2, $3, $4, $5, $6, $7}')" = "$id withlander pending - - - -" ] && ran_case || fail "the status of a waiting item: $(pool/task --status "$id")"
lb=$(pool/task withlander "needs a docker host" --done-when d --labels lean,docker) && [ "$(pool/lung-q-git snapshot pool | jq -r --arg i "$lb" 'select(.body.id==$i) | .body.needs | join(",")')" = lean,docker ] && ran_case || fail "--labels did not reach the item"
id2=$(pool/task withlander "Fix the   typo in docs" --done-when "docs/pilot-x.md exists") && [ "$id2" != "$id" ] && ran_case || fail "the same words asked twice are not two items"
if pool/task withlander "x" 2>"$T/err"; then fail "an item without --done-when was enqueued"; fi
if pool/task "../x" "x" --done-when d 2>"$T/err"; then fail "a repository name that is a path was enqueued"; fi
if pool/task withlander "x" --done-when d --files scripts/land-direct 2>"$T/err"; then fail "an item naming the repository's lander was enqueued"; fi
grep -q "no crew can write (readOnlyPath: scripts/land-direct)" "$T/err" && ran_case || fail "the refusal of the lander file is not told: $(cat "$T/err")"
row=$(pool/task --status a1 | tail -n 1)
[[ $row =~ ^a1\ +withlander\ +finished\ +[0-9]+\ +[0-9]+\ +landed\(verified\)\ +$sha\ +add\ a\ pilot\ page ]] && ran_case || fail "the status row of the landed item a1 (sha $sha): $row"
[ "$(pool/task --status | wc -l)" -ge 5 ] && ! pool/task --status nope 2>/dev/null && ran_case || fail "the status table, or an unknown id is not exit 1"
ran_done test_pool_claim_foreign
echo "tier1: pool claim foreign: a project is any repository by name: cloned to the cache, worktree from the fresh origin/main, landed by its own lander or blocked(noLander): ok"
