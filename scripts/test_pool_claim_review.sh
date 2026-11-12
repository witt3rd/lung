#!/usr/bin/env bash
# Tier 1: pool/claim's REVIEW contract (decision 0031: the pool feeds a reviewer's findings back whole and can enforce). Offline: no model, no database.
# The REAL `pool/claim --run` runs against a stub lung clone, a stub scripts/task (which commits one line and exits with a scripted code), a stub lander in the
# item's repository (which writes a scripted typed verdict to LUNG_REVIEW_OUT and exits with a scripted code) and a stub lung-agent (whose `outcome` verb types
# the run `done`). What that buys, all read back from the files the run itself wrote:
#   * the lander is ALWAYS given LUNG_REVIEW_OUT, a file in the run's scratch directory outside the worktree (so a verdict is never part of the change);
#   * review_enforce 0 (the default): the lander gets nothing about enforcement, an exit 12 is the non-repairable landRefused it is today (one round, no
#     verdict read, no review keys in the event);
#   * review_enforce 1, verdict blocked: ONE repair round whose prompt carries the verdict JSON VERBATIM (the findings whole) and the lander's COMPLETE
#     output, then the retry lands;
#   * review_enforce 1, verdict unreviewed: blocked(unableToReview) with NO repair round, the work kept as change.patch;
#   * review_enforce 1, verdict clean: landed, and the verdict reported TYPED in the item's outcome event;
#   * review_enforce 1 and an exit 12 that wrote NO verdict: blocked(landRefused) as today (no verdict is inferred from an absent file), and an exit 13 (Tier 1)
#     is repaired on its code whatever the reviewer wrote: only the hook's own refusal (12) is read as a verdict.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh       # ran_case counts each executed check, ran_done prints `ran: NAME: N cases`
. scripts/git-hermetic.sh  # hermetic git: no ambient config, explicit identity and branch
fail() { echo "tier1: pool claim review: $*" >&2; [ -f "${T:-/nonexistent}/last" ] && cat "$T/last" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

# ---- tools the run must find on PATH: a mise that just runs the command it wraps (no toolchain, no download), and the item's agent binary (whose
# `outcome` verb is how a run's typed end is read: this one types every run `done`)
mkdir -p "$T/bin"
printf '#!/bin/sh\n[ "$1" = exec ] || exit 0; shift; [ "$1" = -- ] && shift\nexec "$@"\n' > "$T/bin/mise"; chmod +x "$T/bin/mise"
printf '#!/bin/sh\n[ "$1" = outcome ] || exit 2\necho %s\n' "'{\"outcome\":\"done\"}'" > "$T/bin/lung-agent"; chmod +x "$T/bin/lung-agent"
export PATH="$T/bin:$PATH"

# ---- the item's repository (project other): one tracked file, the stub LANDER committed in it (as a project's own lander is), and a bare origin; the host's
# clone cache of it is the test's LUNG_HOME/repos/other, so the real pool/repo-cache finds it. pool/claim makes the worktree itself for another project
# (`git worktree add <repo>.wt/agent-<id>`), so what the lander is must be in the tree.
git init -q --bare -b main "$T/origin.git"; git init -q -b main "$T/src"
printf 'hello\n' > "$T/src/notes.txt"; printf '# scratch\n' > "$T/src/AGENTS.md"
mkdir -p "$T/src/scripts"
cat > "$T/src/scripts/land-stub" <<'STUB'
#!/usr/bin/env bash
# the STUB LANDER (what a project's lander does for this test). It records the review environment it was handed, says the one line a lander says, writes the
# scripted verdict for this attempt to LUNG_REVIEW_OUT and exits with that attempt's code.
set -uo pipefail
n=$(( $(ls "$REV_T_STUB"/lander.*.env 2>/dev/null | wc -l) + 1 ))
env | LC_ALL=C grep -E '^LUNG_REVIEW_[A-Z]+=' | LC_ALL=C sort > "$REV_T_STUB/lander.$n.env" || :
echo "stub lander: the post-tier1 hook refused this change (attempt $n)"   # to stdout: pool/claim keeps the lander's whole output in the run's land.log
[ ! -f "$REV_T_STUB/verdict.$n.json" ] || cp "$REV_T_STUB/verdict.$n.json" "$LUNG_REVIEW_OUT"
set -- ${REV_T_EXITS//:/ }
i=$(( n > $# ? $# : n ))
exit "${!i}"
STUB
chmod +x "$T/src/scripts/land-stub"
git -C "$T/src" add -A; git -C "$T/src" commit -qm init
git -C "$T/src" remote add origin "$T/origin.git"; git -C "$T/src" push -q origin main


# ---- the stub lung clone: the files of a lung clone that pool/claim runs (scripts/task, the lane's task entry, and scripts/mock_llm.py, which the mock worker
# starts). scripts/task is a stand-in: it records the prompt of its round (the feedback this test reads), commits one line in the item's worktree and exits
# with that round's scripted code.
L=$T/lung; mkdir -p "$L/scripts"
cp scripts/mock_llm.py "$L/scripts/mock_llm.py"
cat > "$L/scripts/task" <<'TASK'
#!/usr/bin/env bash
set -uo pipefail
n=$(( $(ls "$REV_T_DIR"/round.*.json 2>/dev/null | wc -l) + 1 ))
printf '%s' "$2" > "$REV_T_DIR/round.$n.json"          # the prompt of this round, VERBATIM: what the test reads
wt=$LUNG_TASK_REPO.wt/agent-$1
if [ -d "$wt" ]; then printf 'round %s\n' "$n" >> "$wt/notes.txt"; git -C "$wt" commit -qam "round $n" 2>/dev/null || :; fi
set -- ${REV_T_TASK_RC//:/ }
i=$(( n > $# ? $# : n ))
exit "${!i}"
TASK
chmod +x "$L/scripts/task"

# ---- one run: run DIR VERDICTS EXITS ENFORCE TASK_RCS. DIR/verdict.N.json are the lander's scripted verdicts (one per attempt); EXITS and TASK_RCS are
# colon lists (attempt N, round N). Leaves DIR/out (pool/claim's output), DIR/rc (its exit) and DIR/finished.json (the event it reported).
run() {
  local h=$1 rc=0 i=1 v
  mkdir -p "$h/pool" "$h/repos"
  git clone -q --no-checkout "$T/origin.git" "$h/repos/other"   # the host's clone cache of project other (repo-cache checks and fetches it)
  rm -f "$h"/verdict.*.json "$h"/round.*.json "$h"/lander.*.env
  local vs; IFS='|' read -r -a vs <<<"$2"   # one verdict JSON per attempt (no pipe: the counter must survive the loop)
  for v in ${vs[@]+"${vs[@]}"}; do [ -z "$v" ] || printf '%s' "$v" > "$h/verdict.$i.json"; i=$((i + 1)); done
  jq -nc --arg l "$L" --arg b "$T/bin/lung-agent" --argjson e "$4" \
    '{id:"h1", labels:["fast"], repos:{lung:$l}, landers:{other:"scripts/land-stub"}, lung_bin:$b, review_enforce:$e, wall_s:120,
      pressureCeil:1000, memCeil:1000, memFloorGB:0, diskFloorGB:0}' > "$h/host.json"   # a STUB host: the headroom guard's own reading of the machine is not this test's subject
  printf '%s\n' '{"msg_id":1,"gen":0,"visible":true,"exhausted":false,"host":null,"enq_at":0,"vt_at":0,"db_now":0,"body":{"id":"r1","project":"other","priority":3,"intent":"do the thing","done_when":"it is done"}}' > "$h/snap"
  : > "$h/outs"
  cat > "$h/pool/lung-q" <<Q
#!/usr/bin/env bash
case \$1 in
  snapshot) cat "$h/snap" ;;
  outcomes) cat "$h/outs" ;;
  claim) echo '{"msg_id":1,"gen":1,"body":{}}' ;;
  renew) exit 0 ;;
  finish) shift 4; printf '%s' "\$1" > "$h/finished.json"; exit 0 ;;   # finish QUEUE MSG GEN OUTCOME_JSON
  ping) exit 0 ;;
  *) exit 2 ;;
esac
Q
  chmod +x "$h/pool/lung-q"
  LUNG_WORKER=mock LUNG_HOME="$h" LUNG_HOST_PROFILE="$h/host.json" LUNG_Q="$h/pool/lung-q" LUNG_KEEP_RUN="$h/kept" TMPDIR="$T" \
    REV_T_STUB="$h" REV_T_EXITS="$3" REV_T_DIR="$h" REV_T_TASK_RC="$5" \
    timeout 300 pool/claim --run > "$h/out" 2>&1 || rc=$?
  echo "$rc" > "$h/rc"; cp "$h/out" "$T/last"
}
rounds() { ls "$1"/round.*.json 2>/dev/null | wc -l | tr -d ' '; }   # how many worker rounds the run made

# =============== A. the lander is always given LUNG_REVIEW_OUT, and with review_enforce 0 nothing about enforcement: an exit 12 is the non-repairable
# landRefused it is today (one round, no verdict read, no review keys in the event).
A=$T/a; run "$A" '{"verdict":"blocked","findings":[{"declaration":"d","severity":"fix","why":"w"}]}' 12 0 0
[ "$(cat "$A/rc")" = 0 ] || fail "pool/claim itself failed: exit $(cat "$A/rc")"
grep -q '^LUNG_REVIEW_OUT=' "$A/lander.1.env" && ran_case || fail "the lander was not given LUNG_REVIEW_OUT"
case $(sed -n 's/^LUNG_REVIEW_OUT=//p' "$A/lander.1.env") in
  */lung-run.*/review.json) ran_case ;; *) fail "LUNG_REVIEW_OUT is not a file in the run's scratch: $(sed -n 's/^LUNG_REVIEW_OUT=//p' "$A/lander.1.env")" ;;
esac
! grep -q '^LUNG_REVIEW_ENFORCE=' "$A/lander.1.env" && ran_case || fail "review_enforce 0 still exported LUNG_REVIEW_ENFORCE to the lander"
[ "$(rounds "$A")" = 1 ] && ran_case || fail "off, a lander exit 12 was repaired: $(rounds "$A") rounds (it is the non-repairable landRefused)"
[ "$(jq -r .outcome "$A/finished.json")/$(jq -r .kind "$A/finished.json")" = "blocked/landRefused" ] && ran_case || fail "off, the item did not end blocked(landRefused): $(cat "$A/finished.json")"
[ "$(jq -r '.review // "absent"' "$A/finished.json")" = absent ] && ran_case || fail "off, the event carried review keys: $(jq -c . "$A/finished.json")"
! jq -e 'has("reviewVerdict")' "$A/finished.json" >/dev/null && ran_case || fail "off, the event carried reviewVerdict: $(jq -c . "$A/finished.json")"
# ...and an ambient LUNG_REVIEW_ENFORCE in the caller's environment cannot turn enforcement on behind the profile's back: with the key 0 the lander does not see it
A2=$T/a2; export LUNG_REVIEW_ENFORCE=1
run "$A2" '{"verdict":"blocked","findings":[]}' 12 0 0
unset LUNG_REVIEW_ENFORCE
! grep -q '^LUNG_REVIEW_ENFORCE=' "$A2/lander.1.env" && ran_case || fail "an ambient LUNG_REVIEW_ENFORCE reached the lander with review_enforce 0"
[ "$(jq -r .kind "$A2/finished.json")" = landRefused ] && ran_case || fail "an ambient LUNG_REVIEW_ENFORCE changed the outcome with review_enforce 0: $(cat "$A2/finished.json")"

# =============== B. review_enforce 1, verdict blocked: ONE repair round fed the findings WHOLE and the lander's complete output, then the retry lands.
FIND='{"verdict":"blocked","findings":[{"declaration":"theorem_foo","severity":"fix","why":"its hypothesis cannot hold, so the theorem says nothing"},{"declaration":"doc_bar","severity":"note","why":"the docstring names a fallback the code does not have"}]}'
B=$T/b; run "$B" "$FIND|{\"verdict\":\"clean\",\"findings\":[]}" 12:0 1 0:0
[ "$(cat "$B/rc")" = 0 ] || fail "pool/claim itself failed: exit $(cat "$B/rc")"
grep -q '^LUNG_REVIEW_ENFORCE=1$' "$B/lander.1.env" && ran_case || fail "review_enforce 1 did not export LUNG_REVIEW_ENFORCE=1 to the lander"
[ "$(rounds "$B")" = 2 ] && ran_case || fail "a blocked verdict did not give exactly one repair round: $(rounds "$B") rounds"
grep -qF "$FIND" "$B/round.2.json" && ran_case || fail "the repair prompt does not carry the verdict JSON verbatim (the findings whole)"
grep -qF 'the docstring names a fallback the code does not have' "$B/round.2.json" && ran_case || fail "the repair prompt lost a finding (the note)"
grep -qF 'stub lander: the post-tier1 hook refused this change (attempt 1)' "$B/round.2.json" && ran_case || fail "the repair prompt does not carry the lander's complete output (from the run's land.log)"
grep -q 'ROUND 2 of' "$B/round.2.json" && ran_case || fail "the repair prompt is not a repair round"
[ "$(jq -r .outcome "$B/finished.json")/$(jq -r .kind "$B/finished.json")" = "landed/verified" ] && ran_case || fail "the retry did not land: $(cat "$B/finished.json")"
[ "$(jq -r .reviewVerdict "$B/finished.json")" = clean ] && ran_case || fail "the landing's verdict is not in the event, typed: $(jq -c . "$B/finished.json")"
[ -f "$B/kept/r1/review.json" ] && ran_case || fail "the reviewer's verdict was not kept with the item's evidence"

# =============== C. review_enforce 1, verdict unreviewed: blocked(unableToReview), NEVER repaired, the work kept as change.patch
C=$T/c; run "$C" '{"verdict":"unreviewed","findings":[]}' 12 1 0
[ "$(cat "$C/rc")" = 0 ] || fail "pool/claim itself failed: exit $(cat "$C/rc")"
[ "$(rounds "$C")" = 1 ] && ran_case || fail "an unreviewed verdict was repaired: $(rounds "$C") rounds (nothing in the worker's work is wrong)"
[ "$(jq -r .outcome "$C/finished.json")/$(jq -r .kind "$C/finished.json")" = "blocked/unableToReview" ] && ran_case || fail "the item did not end blocked(unableToReview): $(cat "$C/finished.json")"
[ "$(jq -r .reviewVerdict "$C/finished.json")" = unreviewed ] && ran_case || fail "the event does not record the verdict, typed: $(jq -c . "$C/finished.json")"
[ -s "$C/kept/r1/change.patch" ] && ran_case || fail "an unreviewed item's work was not kept as change.patch"

# =============== D. review_enforce 1, verdict clean: the landing proceeds, and the verdict is recorded typed
D=$T/d; run "$D" '{"verdict":"clean","findings":[]}' 0 1 0
[ "$(cat "$D/rc")" = 0 ] || fail "pool/claim itself failed: exit $(cat "$D/rc")"
[ "$(rounds "$D")" = 1 ] && ran_case || fail "a clean verdict made a repair round: $(rounds "$D") rounds"
[ "$(jq -r .outcome "$D/finished.json")/$(jq -r .kind "$D/finished.json")" = "landed/verified" ] && ran_case || fail "a clean verdict did not land: $(cat "$D/finished.json")"
[ "$(jq -r .reviewVerdict "$D/finished.json")" = clean ] && ran_case || fail "the clean verdict is not recorded in the event: $(jq -c . "$D/finished.json")"

# =============== E. review_enforce 1 and an exit 12 that wrote NO verdict (another post-tier1 hook refused, or no reviewer runs here): nothing is decoded from
# the lander's words and no verdict is inferred from an absent file, so the refusal keeps the meaning it has today: blocked(landRefused), one round.
E=$T/e; run "$E" '' 12 1 0
[ "$(rounds "$E")" = 1 ] && ran_case || fail "a refusal with no verdict was repaired: $(rounds "$E") rounds"
[ "$(jq -r .kind "$E/finished.json")" = landRefused ] && ran_case || fail "an exit 12 with no verdict did not stay blocked(landRefused): $(cat "$E/finished.json")"
[ "$(jq -r '.review // "absent"' "$E/finished.json")" = absent ] && ran_case || fail "an absent verdict was recorded as one: $(jq -c . "$E/finished.json")"

# =============== F. review_enforce 1 and exit 13 (Tier 1 failed): Tier 1 is not a hook's verdict, so the failure is repaired on its code exactly as today,
# even though the lander wrote a blocked verdict on its way out.
F=$T/f; run "$F" '{"verdict":"blocked","findings":[{"declaration":"x","severity":"fix","why":"y"}]}|{"verdict":"blocked","findings":[]}' 13:0 1 0:0
[ "$(rounds "$F")" = 2 ] && ran_case || fail "a Tier 1 failure (13) was not repaired on its code: $(rounds "$F") rounds"
[ "$(jq -r .outcome "$F/finished.json")/$(jq -r .kind "$F/finished.json")" = "landed/verified" ] && ran_case || fail "the round after a Tier 1 failure did not land: $(cat "$F/finished.json")"
grep -q 'ROUND 2 of' "$F/round.2.json" && ran_case || fail "the round after a Tier 1 failure is not a repair round"
grep -q 'its checks failed' "$F/round.2.json" && ran_case || fail "the round after a Tier 1 failure was fed as a review refusal, not as Tier 1"
[ "$(jq -r .reviewVerdict "$F/finished.json")" = blocked ] && ran_case || fail "the landing's verdict is not recorded, typed: $(jq -c . "$F/finished.json")"

ran_done test_pool_claim_review
echo "tier1: pool claim review: ok"
