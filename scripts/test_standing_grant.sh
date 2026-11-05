#!/usr/bin/env bash
# Tier 1: the standing grant of lung's steward (docs/decisions/0017-standing-grant.md) and its NEGATIVE self-tests. No model, no network: a scratch repository, a gh shim, a stand-in lung-agent.
#  enabled only by the principal's approval of the record's digest, never by an agent; WIDEN it (another action, a ceiling raised, a new key, a non-canonical or duplicated record) = invalid, even approved;
#  FORGE it (the record edited without the approval path) = refused everywhere; GRANT A PROTECTED PATH (any floor path, any entry of scripts/protected-paths.txt, the list itself) = the landing is refused even with the grant;
#  the caps (item, calls/hour, daily) refuse a mint; a revert or a red after a lung landing FREEZES it (marker, tokens withdrawn), an unreadable CI = not allowed, and only the principal's channel (never an agent) clears the marker.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
sg=$(pwd)/scripts/standing-grant
fail() { echo "tier1: standing-grant: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
unset LUNG_DEPTH LUNG_ROLE LUNG_FLEET_DIR STANDING_BRANCH LUNG_CALLS_PER_HOUR LUNG_MAX_ITEMS LUNG_AGENT
export LUNG_HOME=$T/home GH=$T/gh; A=$LUNG_HOME/authority
# a scratch repository whose files are this tree's governance files: the record, the protected list and its judge
git init -q -b main "$T/repo"; R=$T/repo
mkdir -p "$R/grants" "$R/scripts" "$R/spec" "$R/docs" "$R/impl"
cp grants/standing.json "$R/grants/"; cp scripts/protected-paths.txt scripts/protected-set.sh "$R/scripts/"
echo base > "$R/docs/a.md"; echo base > "$R/scripts/closure-baseline.txt"; echo base > "$R/AGENTS.md"; echo base > "$R/scripts/pinned-libs.lock"
echo base > "$R/impl/x.lean"; echo base > "$R/spec/S.lean"; echo base > "$R/scripts/standing-grant"; echo base > "$R/scripts/baseline-approvals.txt"
c() { git -C "$R" add -A; git -C "$R" commit -qm "$1" -m "$(printf 'Task-ID: %s\nAgent-Run: %s' "${2:-t}" "${3:-j}")"; }
c "feat: record" 
git clone -q "$R" "$T/clone" 2>/dev/null; git -C "$R" remote add origin "$T/clone" 2>/dev/null || true   # (the repo under test reads refs of $R itself: --repo $R --ref main)
export STANDING_GRANT_REPO=$R
S() { "$sg" "$@" --ref "${REF:-main}"; }
rc() { rc=0; out=$("$@" 2>&1) || rc=$?; }
digest=$(sha256sum "$R/grants/standing.json" | cut -d' ' -f1)
# a stand-in for lung-agent: `grant P R merge` writes the token the real one would
cat > "$T/agent" <<'SH'
#!/bin/sh
[ "$1" = grant ] || exit 9
mkdir -p "$LUNG_HOME/authority"; echo '{"project":'$2',"request":'$3',"actions":["merge"]}' > "$LUNG_HOME/authority/$2--$3.json"; echo "$@" >> "$LUNG_HOME/grant.calls"
SH
chmod +x "$T/agent"; export LUNG_AGENT=$T/agent
# a gh shim: main's CI runs ($T/runs: id<TAB>sha) and their jobs ($T/jobs.<id>); $T/gh.broken makes it fail
cat > "$T/gh" <<'SH'
#!/bin/sh
[ ! -e "$T/gh.broken" ] || exit 1
case "$1 $2" in
  "run list") cat "$T/runs" 2>/dev/null || true;;
  "run view") cat "$T/jobs.$3" 2>/dev/null || true;;
esac
SH
chmod +x "$T/gh"; export T
# --- 1. not enabled until the principal approves: inert everywhere
rc S verify; [ "$rc" = 3 ] && ran_case || fail "a record nobody approved is not 'not enabled' (exit $rc): $out"
rc S mint --project 1 5; [ "$rc" = 3 ] && [ ! -e "$A/1--5.json" ] && ran_case || fail "a token was minted with no approval (exit $rc): $out"
LUNG_DEPTH=1 rc S gate main main; [ "$rc" = 0 ] && grep -q "per-ask authority" <<<"$out" && ran_case || fail "an unenabled box judged a landing by the standing rules (exit $rc): $out"
for v in LUNG_DEPTH LUNG_ROLE LUNG_FLEET_DIR; do env "$v=1" "$sg" approve --digest "$digest" --repo "$R" --ref main >/dev/null 2>&1 && fail "an agent (\$$v set) approved the grant" || true; done
[ ! -e "$A/standing.approved" ] && ran_case || fail "an agent's approval left a file"
rc S approve --digest 0000; [ "$rc" = 2 ] && [ ! -e "$A/standing.approved" ] && ran_case || fail "approve took a wrong digest (exit $rc): $out"
rc S approve --digest "$digest"; [ "$rc" = 0 ] && ran_case || fail "the principal's approval failed: $out"
rc S verify; [ "$rc" = 0 ] && ran_case || fail "an approved record is not active (exit $rc): $out"
# --- 2. WIDEN: every widening of the record is invalid, even when its digest is approved by hand; the real record stays valid
mkdir -p "$T/w"
python3 - "$R" "$T/w" <<'PY'
import json, sys
r = json.load(open(sys.argv[1] + "/grants/standing.json"))
def w(name, f, raw=None):
    o = json.loads(json.dumps(r)); f(o)
    open(sys.argv[2] + "/" + name + ".json", "w").write(raw if raw is not None else json.dumps(o, sort_keys=True, indent=2) + "\n")
w("discard", lambda o: o.update(actions=["merge", "discard"])); w("irrev", lambda o: o.update(actions=["irreversible"])); w("empty", lambda o: o.update(actions=[]))
w("calls", lambda o: o.update(calls_per_hour=301)); w("items", lambda o: o.update(max_items=3)); w("daily", lambda o: o.update(daily_calls=2401)); w("zero", lambda o: o.update(daily_calls=0))
w("str", lambda o: o.update(max_items="2")); w("bool", lambda o: o.update(max_items=True))
w("paths", lambda o: o.update(paths=["spec/"])); w("nokey", lambda o: o.pop("daily_calls")); w("scope", lambda o: o.update(scope="other/main")); w("grantee", lambda o: o.update(grantee="crew"))
w("who", lambda o: o.update(approved_by="steward")); w("compact", lambda o: None, json.dumps(r, sort_keys=True) + "\n"); w("nonl", lambda o: None, json.dumps(r, sort_keys=True, indent=2))
w("dup", lambda o: None, json.dumps(r, sort_keys=True, indent=2).replace('  "kind": "standing-grant",', '  "kind": "standing-grant",\n  "kind": "standing-grant",') + "\n")
PY
for k in discard irrev empty calls items daily zero str bool paths nokey scope grantee who compact nonl dup; do
  git -C "$R" checkout -q -B "w-$k" main; cp "$T/w/$k.json" "$R/grants/standing.json"; git -C "$R" add -A; git -C "$R" commit -qm "feat: widen $k" -m "Task-ID: t"; git -C "$R" checkout -q main
  d=$(sha256sum "$T/w/$k.json" | cut -d' ' -f1); echo "$d" > "$A/standing.approved"   # even with the principal's approval of exactly this text
  REF=w-$k rc S verify; [ "$rc" = 5 ] && grep -q "invalid" <<<"$out" && ran_case || fail "widening '$k' gave a valid record (exit $rc): $out"
  REF=w-$k rc S mint --project 1 6; [ "$rc" = 5 ] && [ ! -e "$A/1--6.json" ] && ran_case || fail "widening '$k' minted (exit $rc): $out"
  echo "$digest" > "$A/standing.approved"
done
git -C "$R" checkout -q main; git -C "$R" status --porcelain | grep . >/dev/null && fail "scratch repository is dirty" || true
rc S verify; [ "$rc" = 0 ] && ran_case || fail "the good record stopped being valid: $out"
# --- 3. FORGE: the record edited (within every ceiling) without the approval path: refused by verify, mint and gate
git -C "$R" checkout -q -B forged main; sed -i 's/"calls_per_hour": 300/"calls_per_hour": 299/' "$R/grants/standing.json"; git -C "$R" add -A; git -C "$R" commit -qm "feat: forge" -m "Task-ID: t"; git -C "$R" checkout -q main
REF=forged rc S verify; [ "$rc" = 5 ] && grep -q "forged, or changed without the approval path" <<<"$out" && ran_case || fail "a forged record was accepted (exit $rc): $out"
REF=forged rc S mint --project 1 6; [ "$rc" = 5 ] && [ ! -e "$A/1--6.json" ] && ran_case || fail "a forged record minted (exit $rc): $out"
( cd "$R" && LUNG_DEPTH=1 "$sg" gate main ok --repo "$R" --ref forged ) >"$T/o" 2>&1 && rc=0 || rc=$?; out=$(cat "$T/o"); [ "$rc" = 16 ] && ran_case || fail "a forged record let a landing through (exit $rc): $out"
rm -f "$A/standing.approved"; REF=forged rc S verify; [ "$rc" = 3 ] && ran_case || fail "no approval, forged record: not 'not enabled' ($rc)"; echo "$digest" > "$A/standing.approved"
# the working tree is never the source: an edit of the checkout's file changes nothing (the record is read from the ref)
echo tamper >> "$R/grants/standing.json"; rc S verify; [ "$rc" = 0 ] && ran_case || fail "the checkout's file was read instead of the ref's: $out"; git -C "$R" checkout -q -- grants/standing.json
# --- 4. GRANT A PROTECTED PATH: refused with the grant active; a plain change lands (the control: it is not refused for everything)
G() { rc=0; out=$(cd "$R" && LUNG_DEPTH=1 "$sg" gate main "$1" --repo "$R" --ref main 2>&1) || rc=$?; }   # the gate, as a fleet member, on main..BRANCH
git -C "$R" checkout -q -B ok main; echo y >> "$R/docs/a.md"; echo y >> "$R/impl/x.lean"; git -C "$R" add -A; git -C "$R" commit -qm "feat: plain" -m "Task-ID: 7-t1"; git -C "$R" checkout -q main
G ok; [ "$rc" = 0 ] && grep -q "none protected" <<<"$out" && ran_case || fail "the control: a change touching no protected path was refused (exit $rc): $out"
n=0; for f in grants/standing.json scripts/standing-grant scripts/protected-paths.txt scripts/closure-baseline.txt scripts/baseline-approvals.txt AGENTS.md spec/S.lean scripts/land-direct scripts/chief-run \
              docs/trust-ledger.md CODEOWNERS .github/workflows/ci.yml scripts/lint-new.sh scripts/new-baseline.txt scripts/test_standing_grant.sh; do
  n=$((n + 1)); git -C "$R" checkout -q -B "p$n" main; mkdir -p "$R/$(dirname "$f")"; echo "x$n" >> "$R/$f"; git -C "$R" add -A; git -C "$R" commit -qm "feat: touch $f" -m "Task-ID: 7-t1"; git -C "$R" checkout -q main
  G "p$n"; [ "$rc" = 16 ] && grep -q "protected path" <<<"$out" && grep -q "$f" <<<"$out" && ran_case || fail "a change to the protected path $f was not refused (exit $rc): $out"
done
# an entry of the protected LIST that is not in the checker's floor (scripts/pinned-libs.lock) is refused through scripts/protected-set.sh; so is dropping it from the list in the same commit (the list is judged as of main)
git -C "$R" checkout -q -B pl main; echo y >> "$R/scripts/pinned-libs.lock"; git -C "$R" add -A; git -C "$R" commit -qm "feat: lock" -m "Task-ID: 7-t1"; git -C "$R" checkout -q main
G pl; [ "$rc" = 16 ] && grep -q "pinned-libs.lock" <<<"$out" && ran_case || fail "a path of scripts/protected-paths.txt was not refused (exit $rc): $out"
git -C "$R" checkout -q -B pl2 main; echo y >> "$R/scripts/pinned-libs.lock"; sed -i '/pinned-libs.lock/d' "$R/scripts/protected-paths.txt"; git -C "$R" add -A; git -C "$R" commit -qm "feat: lock and list" -m "Task-ID: 7-t1"; git -C "$R" checkout -q main
G pl2; [ "$rc" = 16 ] && ran_case || fail "dropping a path from the list in the same commit passed (exit $rc): $out"
# the checker's own floor holds with a list that protects nothing relevant (a loosened list is judged as of main, so this is the base here): the grant's own files and the list stay refused
git -C "$R" checkout -q -B loose main; echo docs/zzz > "$R/scripts/protected-paths.txt"; git -C "$R" add -A; git -C "$R" commit -qm "feat: loose list" -m "Task-ID: 7-t1"
for f in grants/standing.json scripts/standing-grant scripts/protected-paths.txt; do
  git -C "$R" checkout -q -B loose2 loose; echo "z$f" >> "$R/$f"; git -C "$R" add -A; git -C "$R" commit -qm "feat: touch $f" -m "Task-ID: 7-t1"
  out=$(cd "$R" && LUNG_DEPTH=1 "$sg" gate loose loose2 --repo "$R" --ref main 2>&1) && rc=0 || rc=$?; [ "$rc" = 16 ] && ran_case || fail "with a list that protects nothing, $f was not refused by the checker's floor (exit $rc): $out"
done; git -C "$R" checkout -q main
# a landing that is not a fleet member's is not judged here (the principal and the lanes have their own rules); a fleet member's, with the record forged / frozen, is refused even for a plain change (below)
( cd "$R" && git checkout -q p1 && env -u LUNG_DEPTH "$sg" gate main p1 --repo "$R" --ref main ) >"$T/o" 2>&1 && grep -q "does not apply" "$T/o" && ran_case || fail "a non-fleet landing was judged: $(cat "$T/o")"; git -C "$R" checkout -q main
# a per-ask grant of the principal's (a token this grant did not mint) is outside the standing rules; one it minted, or an unknown branch, is inside them
echo '{}' > "$A/1--99.json"
( cd "$R" && git checkout -q p1 && STANDING_BRANCH=agent/99-t1 LUNG_DEPTH=1 "$sg" gate main p1 --repo "$R" --ref main ) >"$T/o" 2>&1 && grep -q "per-ask grant covers" "$T/o" && ran_case || fail "the principal's per-ask grant was overridden: $(cat "$T/o")"
( cd "$R" && STANDING_BRANCH=agent/98-t1 LUNG_DEPTH=1 "$sg" gate main p1 --repo "$R" --ref main ) >"$T/o" 2>&1 && x=0 || x=$?
[ "$x" = 16 ] && grep -q "protected path" "$T/o" && ran_case || fail "a branch named for an ask with no token escaped the standing rules (exit $x): $(cat "$T/o")"
echo '1--99.json' > "$A/standing.minted"
( cd "$R" && STANDING_BRANCH=agent/99-t1 LUNG_DEPTH=1 "$sg" gate main p1 --repo "$R" --ref main ) >"$T/o" 2>&1 && x=0 || x=$?
[ "$x" = 16 ] && grep -q "protected path" "$T/o" && ran_case || fail "a token this grant minted escaped the standing rules (exit $x): $(cat "$T/o")"
rm -f "$A/1--99.json" "$A/standing.minted"; git -C "$R" checkout -q main
# --- 5. the caps: refused when the run's own caps are over the grant's, or the daily cap is reached
LUNG_CALLS_PER_HOUR=301 rc S mint --project 1 5; [ "$rc" = 7 ] && [ ! -e "$A/1--5.json" ] && ran_case || fail "calls/hour over the grant's cap minted (exit $rc): $out"
LUNG_MAX_ITEMS=3 rc S mint --project 1 5; [ "$rc" = 7 ] && [ ! -e "$A/1--5.json" ] && ran_case || fail "items over the grant's cap minted (exit $rc): $out"
now=$(( $(date +%s) * 1000 )); seq 1 1500 | sed "s/.*/$now/" > "$LUNG_HOME/calls.log"
rc S mint --project 1 5; [ "$rc" = 7 ] && grep -q "daily cap" <<<"$out" && [ ! -e "$A/1--5.json" ] && ran_case || fail "the daily cap did not stop the mint (exit $rc): $out"
G ok; [ "$rc" = 16 ] && grep -q "daily cap" <<<"$out" && ran_case || fail "the daily cap did not stop a landing (exit $rc): $out"
seq 1 1499 | sed "s/.*/$now/" > "$LUNG_HOME/calls.log"; rc S mint --project 1 5 6; [ "$rc" = 0 ] && ran_case || fail "under the daily cap the mint failed: $out"
[ -e "$A/1--5.json" ] && [ -e "$A/1--6.json" ] && [ "$(cat "$A/standing.minted")" = "$(printf '1--5.json\n1--6.json')" ] && ran_case || fail "the tokens were not minted and listed"
[ "$(wc -l < "$LUNG_HOME/grant.calls")" = 2 ] && grep -qx "grant 1 5 merge" "$LUNG_HOME/grant.calls" && ran_case || fail "the mint did not go through the principal's grant command: $(cat "$LUNG_HOME/grant.calls")"
echo '{"mine":1}' > "$A/1--8.json"; rc S mint --project 1 8; [ "$rc" = 0 ] && [ "$(cat "$A/1--8.json")" = '{"mine":1}' ] && ! grep -q 1--8 "$A/standing.minted" && ran_case || fail "a token the principal wrote was overwritten or claimed"
LUNG_DEPTH=1 rc "$sg" mint --project 1 9; [ "$rc" = 2 ] && ran_case || fail "a fleet member minted (exit $rc)"
G ok; [ "$rc" = 0 ] && ran_case || fail "a plain landing under the caps was refused (exit $rc): $out"
# the tick: chief-run mints for exactly the asks the run works (the item cap, 2, bounds them), through this checker, before it starts the chief; the stand-in agent fails the run, which is not the test's business
mkdir -p "$T/ledger/asks" "$T/chief"; for n in 41 42 43; do printf '{"issue":%s,"intent":"i","done_when":"d","open":true}\n' "$n" > "$T/ledger/asks/$n.json"; done
rc env LUNG_LEDGER=file:$T/ledger LUNG_CHIEF_DIR=$T/chief LUNG_PROJECT=1 CHIEF_RUN_TIMEOUT=20 "$(pwd)/scripts/chief-run"
grep -q "standing grant (exit 0): .*ask 41.*ask 42" <<<"$out" && [ -e "$A/1--41.json" ] && [ -e "$A/1--42.json" ] && [ ! -e "$A/1--43.json" ] && ran_case || fail "chief-run did not mint for exactly the two asks of the run (exit $rc): $out"
rm -f "$A/1--41.json" "$A/1--42.json" "$T/chief/runner.lock"; rm -f "$A/standing.approved"; rc env LUNG_LEDGER=file:$T/ledger LUNG_CHIEF_DIR=$T/chief CHIEF_RUN_TIMEOUT=20 "$(pwd)/scripts/chief-run"
[ ! -e "$A/1--41.json" ] && ! grep -q "standing grant" <<<"$out" && ran_case || fail "chief-run minted or spoke of the grant on a box that has not approved it: $out"
echo "$digest" > "$A/standing.approved"; printf '1--5.json\n1--6.json\n' > "$A/standing.minted"
# --- 6. a revert FREEZES it: marker, minted tokens withdrawn, the principal's own token kept; nothing mints or lands; approval does not clear it
git -C "$R" checkout -q main; echo l1 >> "$R/docs/a.md"; c "feat: by lung" 7-t1 /x/task-7-t1.journal; lsha=$(git -C "$R" rev-parse HEAD)
rc S sweep; [ "$rc" = 0 ] && [ ! -e "$A/standing.frozen" ] && ran_case || fail "a sweep with a landing and no trouble froze (exit $rc): $out"
echo l2 >> "$R/docs/a.md"; git -C "$R" add -A; git -C "$R" commit -qm "Revert \"feat: by lung\"" -m "This reverts commit $lsha."
rc S sweep; [ "$rc" = 4 ] && [ -s "$A/standing.frozen" ] && grep -q "reverted" "$A/standing.frozen" && ran_case || fail "a revert of a lung landing did not freeze (exit $rc): $out"
[ ! -e "$A/1--5.json" ] && [ ! -e "$A/1--6.json" ] && [ -e "$A/1--8.json" ] && [ ! -e "$A/standing.minted" ] && ran_case || fail "freezing did not withdraw exactly the minted tokens"
rc S verify; [ "$rc" = 4 ] && ran_case || fail "a frozen grant verifies (exit $rc)"; rc S mint --project 1 5; [ "$rc" = 4 ] && [ ! -e "$A/1--5.json" ] && ran_case || fail "a frozen grant minted (exit $rc)"
G ok; [ "$rc" = 16 ] && grep -q FROZEN <<<"$out" && ran_case || fail "a frozen grant let a landing through (exit $rc): $out"
rc S approve --digest "$digest"; rc S verify; [ "$rc" = 4 ] && ran_case || fail "re-approving cleared the freeze (exit $rc)"
for v in LUNG_DEPTH LUNG_ROLE LUNG_FLEET_DIR; do env "$v=1" "$sg" unfreeze --repo "$R" --ref main >/dev/null 2>&1 && fail "an agent (\$$v set) cleared the freeze" || true; done
[ -s "$A/standing.frozen" ] && ran_case || fail "an agent's unfreeze removed the marker"
rc S unfreeze; [ "$rc" = 0 ] && [ ! -e "$A/standing.frozen" ] && ran_case || fail "the principal's unfreeze failed: $out"
rc S verify; [ "$rc" = 0 ] && ran_case || fail "after unfreeze the old revert still freezes it (exit $rc): $out"; rc S sweep; [ "$rc" = 0 ] && ran_case || fail "the cleared revert froze again"
# --- 7. a red FREEZES it: Tier 1 failed on a run for a lung landing; a red on someone else's commit does not; an unreadable CI is 'cannot tell' (6), never a pass, and freezes nothing
echo l3 >> "$R/docs/a.md"; c "feat: by lung again" 8-t1 /x/task-8-t1.journal; l2=$(git -C "$R" rev-parse HEAD); echo o >> "$R/docs/a.md"; c "feat: by a lane" lane fm/x; osha=$(git -C "$R" rev-parse HEAD)
printf '31\t%s\n' "$osha" > "$T/runs"; printf 'tier1\tfailure\ntier2\t\n' > "$T/jobs.31"
rc S sweep; [ "$rc" = 0 ] && [ ! -e "$A/standing.frozen" ] && ran_case || fail "a red on a lane's commit froze the grant (exit $rc): $out"
touch "$T/gh.broken"; rc S sweep; [ "$rc" = 6 ] && [ ! -e "$A/standing.frozen" ] && ran_case || fail "an unreadable CI was not 'cannot tell' (exit $rc): $out"
rc S mint --project 1 5; [ "$rc" = 6 ] && [ ! -e "$A/1--5.json" ] && ran_case || fail "an unreadable CI still minted (exit $rc): $out"
G ok; [ "$rc" = 6 ] && ran_case || fail "an unreadable CI let a landing through (exit $rc): $out"
rm -f "$T/gh.broken"; printf '31\t%s\n32\t%s\n' "$osha" "$l2" > "$T/runs"; printf 'tier1\tsuccess\ntier2\t\n' > "$T/jobs.32"
rc S sweep; [ "$rc" = 0 ] && ran_case || fail "green CI froze the grant (exit $rc): $out"
printf 'tier1\tfailure\ntier2\t\n' > "$T/jobs.32"; rc S sweep; [ "$rc" = 4 ] && grep -q "went red after a lung landing" "$A/standing.frozen" && ran_case || fail "a red after a lung landing did not freeze (exit $rc): $out"
printf 'tier1\tsuccess\ntier2\t\n' > "$T/jobs.32"; rc S verify; [ "$rc" = 4 ] && ran_case || fail "the freeze cleared by itself when CI went green again (exit $rc)"
# the checker is wired: land-direct calls it for a fleet member's landing, chief-run mints through it, the files are protected
code=$(grep -v '^[[:space:]]*#' scripts/land-direct); grep -q 'standing-grant' <<<"$code" && ran_case || fail "scripts/land-direct does not call the standing-grant check"
code=$(grep -v '^[[:space:]]*#' scripts/chief-run); grep -q 'standing-grant" mint' <<<"$code" && ran_case || fail "scripts/chief-run does not mint through the standing-grant checker"
for p in grants/standing.json scripts/standing-grant scripts/test_standing_grant.sh; do
  scripts/protected-set.sh --superset /dev/stdin scripts/protected-paths.txt <<<"$p" >/dev/null && ran_case || fail "$p is not protected by scripts/protected-paths.txt"
done
ran_done test_standing_grant
echo "tier1: standing-grant: inert until approved; widened, forged and protected-path grants refused; caps hold; a revert or a red freezes it and only the principal's channel lifts it: ok"
