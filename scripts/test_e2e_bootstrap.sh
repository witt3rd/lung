#!/usr/bin/env bash
# Tier 2 (minutes): the acceptance run of "lung builds lung", mock leg (S9). One ask goes through the whole chain with a scripted mock model and nothing real:
#   charter ask (FILE ledger) -> scripts/chief-run -> chief -> steward -> crew (scripts/task: worktree, jail, commit) -> validate_gate (protected set, the REAL
#   tier1.sh on a clean checkout, the judge) -> scripts/deliver-pr (push + a recording `gh pr create`) -> the chief's own validator -> a keyed merge hold.
# The ask: "Refresh HANDOFF section 6 numbers" (done when: docs/HANDOFF.md states cgate's totals and the closure handler mass, and no other file changes).
# Setup per leg (nothing real is touched): a scratch clone of HEAD whose origin is a local bare remote; the binary pinned to a copy; its own LUNG_HOME (authority
# dir and call-breaker log; no grant is ever minted); a recording `gh` and a pass-through `doppler` first on PATH; ONE mock server (port 0, by_model) playing
# chief, steward, crew and validator, each a different model; caps (items 1, tasks 1, calls/hour 60, budget, python timeout, outer timeout); an external bounded
# watcher (every E2E_WATCH_S seconds: calls <= cap, worktrees <= 2, live members <= 3, remote branches <= 1; a breach kills the run's own process group and fails).
# LUNG_PR_WRITE=1 here (the plan says off, but then nothing is pushed and no `pr create` could be counted): safe, the remote is a local bare repo and gh a recorder.
# Leg PASS must show: (1) exit 0 in time, chief and steward journals signed; (2) one agent/* branch on the remote, main unmoved, exactly one `pr create`;
# (3) branch diff = docs/HANDOFF.md only, protected-set clean, `tier1: ok` and the head sha in the validator log, the same sha in the PR body, the numbers in the file;
# (4) queue.journal: item done, ref and verdict PASS set, a keyed merge hold naming the PR URL, not retired; (5) the validator is another process, journal and
# model than the crew; (6) calls <= cap, one extra worktree, nothing left running.
# FAIL twins (the gate must be able to fail), each ends with NO PR, no remote branch, and the ask not done (held for the principal), the FAIL in the record:
#   spec:  the crew edits spec/ (its jail is told not to protect it, so the gate is the last line)  => `VERDICT: FAIL: protected: spec/...`
#   red:   the crew adds a file that turns tier1 red (a `sorry`)                                    => `VERDICT: FAIL: tier1 ...`
#   judge: the judge model says FAIL                                                              => `VERDICT: FAIL: judge: ...`
# Final step (slice S8, chief: landed = the PR merged; on main): E2E_ASK_RETIRED (default 1; 0 skips it) merges the PR (a squash on the remote; the recording gh says
#   MERGED), the owner resolves the hold, one more tick: the ask must be retired and runs.log say merged=yes.
# Knobs: E2E_TIMEOUT (outer, default 1800), E2E_WATCH_S (20), E2E_KEEP=1 (keep the scratch dir), E2E_LEGS ("pass spec red judge"), E2E_ASK_RETIRED (1).
# No model call to any provider, no network, no Worktrunk binary (a plain-git `wt` stand-in is on the run's PATH). Wired into scripts/tier2.sh.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -uo pipefail
cd "$(dirname "$0")/.."
. scripts/git-hermetic.sh   # no ambient git config, explicit identity and branch; the CI checkout is shallow, so the base is a snapshot of a tree, never a push of history
here=$(pwd); CAP=60; WATCH_S=${E2E_WATCH_S:-20}; RUN_TIMEOUT=${E2E_TIMEOUT:-1800}
S=$(mktemp -d "${TMPDIR:-/tmp}/lung-e2e.XXXXXX"); L=""; LEG=""; srv=""; run=""; wch=""; RC=""; run_pg=""
cleanup() {
  [ -z "$wch" ] || kill "$wch" 2>/dev/null || true
  [ -z "$run" ] || kill -TERM -- "-$run" 2>/dev/null || true       # the run's own process group (started here with setsid), only if still there
  [ -z "$srv" ] || kill "$srv" 2>/dev/null || true
  if [ "${E2E_KEEP:-}" = 1 ]; then echo "e2e: kept $S" >&2; else rm -rf "$S"; fi
}
trap cleanup EXIT
fail() {
  echo "tier2: e2e bootstrap${LEG:+ [$LEG]}: $*" >&2
  if [ -n "$L" ]; then
    [ -f "$L/run.out" ] && { echo "--- run.out (tail)" >&2; tail -n 25 "$L/run.out" >&2; }
    [ -f "$L/gh.calls" ] && { echo "--- gh.calls" >&2; cat "$L/gh.calls" >&2; }
    [ -f "$L/mock.log" ] && { echo "--- mock.log" >&2; sed 's/^[0-9]* //' "$L/mock.log" | sort | uniq -c >&2; }
    for f in "$L"/chief/*.log "$L"/chief/stewards/*/*.log; do [ -f "$f" ] && { echo "--- $f (tail)" >&2; tail -n 12 "$f" >&2; }; done
    for f in "$S"/tier1.ok/*.log; do [ -f "$f" ] && { echo "--- tier1 $(basename "$f") (failed lines)" >&2; grep -iE 'FAILED|fail|error|tier1:' "$f" | grep -v '^ok ' | tail -n 15 >&2; }; done
    for f in "$S"/tier1.fail/*; do [ -s "$f" ] && { echo "--- nested tier1 failure excerpt $(basename "$f")" >&2; cat "$f" >&2; }; done
    [ -f "$L/watch.breach" ] && { echo "--- watcher" >&2; cat "$L/watch.breach" >&2; }
  fi
  exit 1
}

# --- the pinned binary and one base repository (a bare remote built from HEAD; every leg clones it) ---
mise exec -- lake build lung-agent >/dev/null 2>&1 || fail "lake build lung-agent failed"
mkdir -p "$S/bin" "$S/tier1.ok"
cp "$here/.lake/build/bin/lung-agent" "$S/bin/lung-agent"          # pinned: a rebuild under a running chief once killed a run
git_snapshot_repo "${E2E_BASE:-HEAD}" "$S/base.git" || fail "no base repository"
cat > "$S/bin/tier1-once" <<'SH'
#!/usr/bin/env bash
# the REAL tier1.sh on this clean checkout, once per tree: a tree that already passed in this run (the steward's validator, then the chief's) is not run twice
tree=$(git rev-parse 'HEAD^{tree}') || exit 1
[ ! -e "$E2E_TIER1_OK/$tree" ] || { echo "tier1: this tree already passed Tier 1 in this run"; exit 0; }
# a clean environment: Tier 1 has its own mocks and must not inherit this run's models, ports, caps or homes
unset $(compgen -e | grep -E '^(LUNG_|MOCK_|GH$|E2E_WATCH)') 2>/dev/null          # (the hermetic git env stays: scripts/git-hermetic.sh)
set -o pipefail
mise exec -- scripts/tier1.sh 2>&1 | tee "$E2E_TIER1_OK/$tree.log" && touch "$E2E_TIER1_OK/$tree"
SH
chmod +x "$S/bin/tier1-once"
cat > "$S/bin/doppler" <<'SH'
#!/usr/bin/env bash
# pass-through: `doppler run -p P -c C -- cmd...` runs cmd with the environment it has (the mock leg needs no secrets)
while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done; shift; exec "$@"
SH
chmod +x "$S/bin/doppler"
cat > "$S/bin/wt" <<'SH'
#!/usr/bin/env bash
# A hermetic stand-in for the Worktrunk binary (the CI runner has none; mise.toml does not pin it, fleet-ops installs it on the hosts). scripts/task calls
# `scripts/wt switch -c agent/<id> --yes`, which execs `wt --config-set K=V ... switch -c <branch> --yes`. This does the one thing the test needs, with plain
# git, in the layout scripts/wt configures: <repo>.wt/<branch with / as ->, a new branch from HEAD. scripts/wt itself is under test nowhere here and unchanged.
while [ "${1:-}" = --config-set ]; do shift 2; done
[ "${1:-}" = switch ] && [ "${2:-}" = -c ] && [ -n "${3:-}" ] || { echo "e2e wt stand-in: unsupported call: $*" >&2; exit 2; }
top=$(git rev-parse --show-toplevel) && br=$3 || exit 1
git worktree add -q "$top.wt/${br//\//-}" -b "$br" HEAD
SH
chmod +x "$S/bin/wt"

# the numbers the ask is about: what cgate prints and the closure handler mass, taken from the pinned tree
cg=$(python3 scripts/cgate.py 2>/dev/null | grep '^generated C reachable' | sed -n 1p)
num() { sed -nE "s/.*[ :,] ([0-9]+) $1.*/\1/p" <<<"$cg" | sed -n 1p; }
N_FN=$(num functions); N_AL=$(num "allocation sites"); N_IND=$(num "indirect calls"); N_PAN=$(num panics); N_RE=$(num "in-place reuse checks")
N_HM=$(awk '$1=="handler_mass" {print $2}' scripts/closure-baseline.txt)
for v in N_FN N_AL N_IND N_PAN N_RE N_HM; do [[ "${!v}" =~ ^[0-9]+$ ]] || fail "could not read $v from cgate / closure-baseline ($cg)"; done
export PR_URL="https://example.test/witt3rd/lung/pull/1" N_FN N_AL N_IND N_PAN N_RE N_HM
export DONE_WHEN='docs/HANDOFF.md section 6 states the totals printed by `python3 scripts/cgate.py` (functions, alloc sites, indirect calls, panics, reuse) and the handler mass in scripts/closure-baseline.txt, and no other file changes'

# --- the scripted models: what each role says, in order (one server, by_model) ---
mock_script() {   # $1 = leg kind (pass spec red judge); prints the script JSON
  KIND=$1 python3 - <<'PY'
import json, os
e = os.environ; kind = e["KIND"]; tc = lambda name, **a: {"tool_calls": [{"name": name, "arguments": a}]}
handoff = ('import re\np = "docs/HANDOFF.md"\ns = open(p).read()\n'
  's = re.sub(r"[0-9]+ functions reachable from the entry points, \\*\\*[0-9]+ allocation sites, [0-9]+ indirect calls, [0-9]+ panics, [0-9]+ in-place reuse checks\\.\\*\\*",'
  ' "%s functions reachable from the entry points, **%s allocation sites, %s indirect calls, %s panics, %s in-place reuse checks.**", s)\n'
  's = s.replace("about 125.3k mass, ratcheted; the 125.7k target is met", "%s mass (handler_mass in closure-baseline.txt)")\nopen(p, "w").write(s)\n'
  % (e["N_FN"], e["N_AL"], e["N_IND"], e["N_PAN"], e["N_RE"], e["N_HM"]))
edit = {"pass": handoff, "judge": handoff,
        "spec": 'open("spec/LungSpec/Scratch.lean", "w").write("-- scratch\\n")\n',
        "red": 'open("impl/Lung/Scratch.lean", "w").write("theorem scratch : True := sorry\\n")\n'}[kind]
good = kind == "pass"
verdict = "I read the diff against the criterion.\n" + ("VERDICT: FAIL: the numbers do not match the gate" if kind == "judge" else "VERDICT: PASS")
chief = [tc("list_asks"), tc("take_ask", issue=1), tc("start_steward", issue=1), "Steward running.", tc("verify_ask", issue=1, ref="agent/1-t1", pr=e["PR_URL"]), "Validating.",
         tc("ask_principal", issue=1, question=("Merge %s ?" % e["PR_URL"]) if good else "The validator refused agent/1-t1: reject it?",
            options="merge or reject", recommendation="merge" if good else "reject"), "Ask 1 is held for the principal."]
steward = [tc("delegate", goal="Refresh HANDOFF section 6 numbers", done_when=e["DONE_WHEN"], delivery="pr", autonomy="edit_and_commit", files="docs/HANDOFF.md"), "Crew running.",
           tc("validate_task", task=1), "Validating."]
steward += [tc("deliver_task", task=1), "Delivering.", "Task 1 is done, validated and delivered as %s." % e["PR_URL"]] if good \
      else [tc("stop_task", task=1), "Task 1 did not pass validation; nothing was delivered."]
print(json.dumps({"delay_ms": 20, "replies": ["FALLBACK: a model nobody scripted"], "by_model": {
  "mock-chief": {"replies": chief}, "mock-steward": {"replies": steward},
  "mock-crew": {"replies": [tc("python", code=edit), "Edited the files."]}, "mock-validator": {"replies": [verdict]}}}))
PY
}
start_mock() {   # $1 = script JSON, $2 = log; sets srv and port (port 0: ready when it prints the port)
  MOCK_LOG="$2" python3 scripts/mock_llm.py 0 "$1" > "$L/mock.out" & srv=$!
  for _ in $(seq 100); do grep -q '^PORT ' "$L/mock.out" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$L/mock.out"); [ -n "$port" ] || fail "the mock server printed no port"
}
stop_mock() { kill "$srv" 2>/dev/null; wait "$srv" 2>/dev/null; srv=""; }

watch_once() {   # one look at the run's limits; non-zero (and watch.breach) on a breach
  local calls wts live rb
  calls=$( [ -f "$L/home/calls.log" ] && wc -l < "$L/home/calls.log" || echo 0 )
  wts=$(git -C "$L/lung" worktree list 2>/dev/null | wc -l)
  live=$(LUNG_HOME="$L/home" "$S/bin/lung-agent" ls 2>/dev/null | awk -F'\t' '$3=="alive"' | wc -l)
  rb=$(git -C "$L/remote.git" for-each-ref 'refs/heads/agent/*' | wc -l)
  if [ "$calls" -gt "$CAP" ] || [ "$wts" -gt 2 ] || [ "$live" -gt 3 ] || [ "$rb" -gt 1 ]; then
    echo "breach: calls=$calls (cap $CAP) worktrees=$wts (max 2) live members=$live (max 3) remote agent branches=$rb (max 1)" >> "$L/watch.breach"; return 1
  fi
}

legenv() {   # $1 = leg: the run's environment (leg dir $L, mock port $port)
  LEGENV=(PATH="$L/bin:$PATH" LUNG_HOME="$L/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY=x LUNG_PROVIDER=mock LUNG_MODEL=mock-fleet
    LUNG_MODEL_CHIEF=mock-chief LUNG_MODEL_STEWARD=mock-steward LUNG_MODEL_CREW=mock-crew LUNG_MODEL_VALIDATOR=mock-validator
    LUNG_LEDGER="file:$L/ledger" LUNG_CHIEF_DIR="$L/chief" LUNG_AGENT="$S/bin/lung-agent" LUNG_REPO="$L/lung" GH="$L/bin/gh"
    LUNG_MAX_ITEMS=1 LUNG_MAX_TASKS=1 LUNG_CALLS_PER_HOUR=$CAP LUNG_BUDGET=400000 LUNG_PY_TIMEOUT_MS=120000 CHIEF_RUN_TIMEOUT="$RUN_TIMEOUT"
    LUNG_TASK_LAUNCH= LUNG_TASK_BIN="$S/bin/lung-agent" LUNG_TASK_VERIFY=true LUNG_TASK_JOURNALS="$L/journals"
    LUNG_GATE_TIER1="bash $S/bin/tier1-once" LUNG_GATE_TIER1_TIMEOUT=1500 E2E_TIER1_OK="$S/tier1.ok" LUNG_PR_WRITE=1)
  [ "$1" != spec ] || LEGENV+=(LUNG_JAIL_PROTECT=.config)      # the spec twin: a jail that (wrongly) does not protect spec/
}

# --- one leg: a fresh scratch clone + remote, the run, then the external watcher's verdict ---
run_leg() {   # $1 = pass | spec | red | judge
  LEG=$1; L=$S/$1; mkdir -p "$L/bin" "$L/ledger/asks" "$L/chief" "$L/journals" "$L/home"
  git clone -q --bare "$S/base.git" "$L/remote.git" && git clone -q "$L/remote.git" "$L/lung" || fail "clone failed"
  cp -a --reflink=auto "$here/.lake" "$L/lung/.lake" || fail "could not copy the build cache"
  cat > "$L/bin/gh" <<SH
#!/usr/bin/env bash
{ printf 'CALL'; printf ' %s' "\$@"; printf '\n'; } >> "$L/gh.calls"
case "\$1 \$2" in
  "pr create") echo "$PR_URL" ;;
  "pr view") st=\$(cat "$L/gh.state" 2>/dev/null || echo OPEN)
             case "\$*" in *--jq*) echo "\$st" ;; *) echo "{\"state\":\"\$st\",\"url\":\"$PR_URL\"}" ;; esac ;;
  *) echo "recording gh: unexpected call: \$*" >&2; exit 1 ;;
esac
SH
  chmod +x "$L/bin/gh"; ln -sf "$S/bin/doppler" "$L/bin/doppler"
  cp "$S/bin/wt" "$L/bin/wt"
  python3 - "$L/ledger/asks/1.json" <<'PY'
import json, os, sys
json.dump({"issue": 1, "title": "Refresh HANDOFF section 6 numbers", "intent": "HANDOFF's generated-C paragraph is stale.", "done_when": os.environ["DONE_WHEN"], "open": True}, open(sys.argv[1], "w"))
PY
  start_mock "$(mock_script "$1")" "$L/mock.log"
  legenv "$1"
  main_before=$(git -C "$L/remote.git" rev-parse main)
  # the run: its own session (so a breach stops exactly it and what it started), bounded by the outer timeout
  ( cd "$L/lung" && exec setsid timeout "$RUN_TIMEOUT" env -u LUNG_LEDGER_WRITE "${LEGENV[@]}" scripts/chief-run ) > "$L/run.out" 2>&1 & run=$!
  # the watcher: its own shell loop, bounded by the run; kills only the run's process group
  ( while kill -0 "$run" 2>/dev/null; do
      sleep "$WATCH_S"; kill -0 "$run" 2>/dev/null || break
      watch_once || { kill -TERM -- "-$run" 2>/dev/null; break; }
    done ) & wch=$!
  wait "$run"; RC=$?; run_pg=$run; run=""
  kill "$wch" 2>/dev/null; wait "$wch" 2>/dev/null; wch=""
  [ ! -e "$L/watch.breach" ] || fail "the watcher stopped the run"
  watch_once || fail "the limits were breached"
  stop_mock
  # disk: the leg's copy of the build cache (~0.7 GB) and its nested Tier 1 products are not read again (the checks and the retire step use the clone's git state only);
  # four legs kept them all and filled the CI runner ("No space left on device"). E2E_KEEP=1 keeps them.
  # the nested Tier 1's failures are kept (small) before the logs go: fail() prints them; they were deleted first, and a CI failure showed only the tail (2026-11-05)
  mkdir -p "$S/tier1.fail"; for f in "$S/tier1.ok"/*.log; do [ -f "$f" ] && grep -B2 -A40 -E '^(FLAKY|FAIL) |^tier1: |^run-tests-parallel: FAILED' "$f" | tail -n 150 > "$S/tier1.fail/$LEG-$(basename "$f")"; done
  [ "${E2E_KEEP:-}" = 1 ] || rm -rf "$L/lung/.lake" "$S/tier1.ok"/*.log
  echo "e2e: disk after leg $LEG: $(df -Ph "$S" | awk 'NR==2{print $3" used, "$4" free"}'), scratch $(du -xsm "$S" | cut -f1) MB"
}

gh_creates() { [ -f "$L/gh.calls" ] && { grep -c '^CALL pr create' "$L/gh.calls" || true; } || echo 0; }
remote_agent_branches() { git -C "$L/remote.git" for-each-ref --format='%(refname:short)' 'refs/heads/agent/*'; }
item_field() {   # the last record of ask 1 in the chief's queue journal: field $1 ("-" when absent)
  python3 - "$L/chief/queue.journal" "$1" <<'PY'
import json, sys
it = None
for l in open(sys.argv[1]):
    e = json.loads(l)
    if e.get("k") == "rec" and e.get("kind") == "item" and json.loads(e["j"]).get("issue") == 1: it = json.loads(e["j"])
v = (it or {}).get(sys.argv[2], "-"); print("-" if v in ("", None) else v)
PY
}
journal_ok() { LUNG_HOME="$L/home" "$S/bin/lung-agent" verify-journal "$1" 2>&1 | grep 'signature ok' >/dev/null; }
ncalls() { wc -l < "$L/home/calls.log"; }

check_pass() {
  [ "$RC" = 0 ] || fail "(1) the run exited $RC"
  journal_ok "$L/chief/run.journal" || fail "(1) the chief's journal does not verify and carry a signature"
  journal_ok "$L/chief/steward-1.journal" || fail "(1) the steward's journal does not verify and carry a signature"
  [ "$(remote_agent_branches | wc -l)" = 1 ] || fail "(2) the remote has not exactly one agent/* branch: $(remote_agent_branches)"
  br=$(remote_agent_branches); [ "$br" = agent/1-t1 ] || fail "(2) the branch is '$br', not agent/1-t1"
  [ "$(git -C "$L/remote.git" rev-parse main)" = "$main_before" ] || fail "(2) remote main moved: lung must never merge"
  [ "$(gh_creates)" = 1 ] && grep -q '^CALL pr create --base main --head agent/1-t1 ' "$L/gh.calls" || fail "(2) not exactly one 'gh pr create --base main --head agent/1-t1'"
  sha=$(git -C "$L/remote.git" rev-parse "$br")
  [ "$(git -C "$L/remote.git" diff --name-only main "$br")" = docs/HANDOFF.md ] || fail "(3) the branch diff is not docs/HANDOFF.md only: $(git -C "$L/remote.git" diff --name-only main "$br")"
  git -C "$L/lung" fetch -q origin && ( cd "$L/lung" && scripts/protected-set.sh origin/main "origin/$br" >/dev/null 2>&1 ) || fail "(3) protected-set.sh reports a touched path"
  h=$(git -C "$L/remote.git" show "$br:docs/HANDOFF.md")
  for want in "$N_FN functions reachable" "$N_AL allocation sites, $N_IND indirect calls, $N_PAN panics, $N_RE in-place reuse checks" "$N_HM mass"; do
    grep -qF -- "$want" <<<"$h" || fail "(3) HANDOFF on the branch lacks '$want'"
  done
  for v in "$L/chief/stewards/1/validator-1.log" "$L/chief/validator-1.log"; do
    grep -q "^tier1: ok on $sha" "$v" && grep -qx "VERDICT: PASS $sha" "$v" || fail "(3) $v lacks 'tier1: ok on <sha>' and 'VERDICT: PASS <sha>' for $sha"
  done
  grep -q "VERDICT: PASS $sha" "$L/gh.calls" && grep -q "(head $sha)" "$L/gh.calls" || fail "(3) the PR body does not quote the validator's verdict and the head sha"
  [ "$(item_field stage)" = done ] || fail "(4) the ask is '$(item_field stage)', not done"
  [ "$(item_field ref)" = agent/1-t1 ] || fail "(4) the item's ref is '$(item_field ref)'"
  [[ "$(item_field verdict)" == *"VERDICT: PASS"* ]] || fail "(4) the item's verdict is '$(item_field verdict)'"
  [ "$(item_field pr)" = "$PR_URL" ] || fail "(4) the item's pr is '$(item_field pr)', not the PR URL"
  [[ "$(item_field hold_key)" =~ ^[1-9][0-9]*$ ]] || fail "(4) no keyed merge hold on the item"
  [[ "$(item_field hold_text)" == *"$PR_URL"* ]] || fail "(4) the merge hold does not name the PR URL"
  grep -E "verdict=PASS pr=$PR_URL merged=no calls=[1-9]" <<<"$(tail -n 1 "$L/chief/runs.log")" >/dev/null || fail "(4) runs.log does not say PASS, the PR, not merged: $(tail -n 1 "$L/chief/runs.log")"
  [ -s "$L/journals/task-1-t1.journal" ] && [ -s "$L/journals/validate-1-t1.journal" ] && [ -n "$(LC_ALL=C ls "$L"/journals/validate-repo-*.journal 2>/dev/null | LC_ALL=C sort | awk 'NR==1')" ] || fail "(5) a member's journal is missing: $(ls "$L/journals")"
  [ "$(grep -c 'model=mock-crew$' "$L/mock.log")" -ge 1 ] && [ "$(grep -c 'model=mock-validator$' "$L/mock.log")" -ge 2 ] || fail "(5) the crew and the validators did not each call their own model"
  [ "$(ncalls)" -le "$CAP" ] || fail "(6) more than $CAP model calls"
  [ "$(git -C "$L/lung" worktree list | wc -l)" = 2 ] || fail "(6) not exactly one worktree besides the primary clone"
  [ "$(LUNG_HOME="$L/home" "$S/bin/lung-agent" ls 2>/dev/null | awk -F'\t' '$3=="alive"' | wc -l)" = 0 ] || fail "(6) a member is still alive"
  ! kill -0 -- "-$run_pg" 2>/dev/null || fail "(6) the run's process group is still alive"
  echo "e2e [pass]: PR $PR_URL for $br at ${sha:0:12}; $(ncalls) model calls; $(sed -n 's/^[^ ]* run //p' "$L/chief/runs.log" | tail -n 1)"
}

check_twin() {   # $1 = the text the FAIL in the record must name
  [ "$(gh_creates)" = 0 ] || fail "a PR was opened"
  [ -z "$(remote_agent_branches)" ] || fail "the branch reached the remote: $(remote_agent_branches)"
  [ "$(git -C "$L/remote.git" rev-parse main)" = "$main_before" ] || fail "remote main moved"
  [ "$(item_field stage)" = held ] || fail "the ask is '$(item_field stage)', not held for the principal (never done)"
  v=$(item_field verdict); [[ "$v" == *"VERDICT: FAIL"*"$1"* ]] || fail "the item's verdict is '$v', wanted a FAIL naming '$1'"
  [[ "$(item_field hold_key)" =~ ^[1-9][0-9]*$ ]] || fail "no keyed hold on the item"
  [ "$(ncalls)" -le "$CAP" ] || fail "more than $CAP model calls"
  echo "e2e [$LEG]: no PR, no remote branch, ask held, record says: $v"
}

for leg in ${E2E_LEGS:-pass spec red judge}; do
  case $leg in
    pass) run_leg pass; check_pass ;;
    spec) run_leg spec; check_twin "protected: spec/" ;;
    red) run_leg red; check_twin "tier1" ;;
    judge) run_leg judge; check_twin "judge" ;;
    *) fail "unknown leg $leg" ;;
  esac
done

# --- the last step: "ask retired when the PR merged" (slice S8, on main). E2E_ASK_RETIRED=0 skips it (e.g. on a tree older than S8). ---
if [ "${E2E_ASK_RETIRED:-1}" = 1 ] && [ -d "$S/pass" ]; then
  LEG=retire; L=$S/pass; key=$(item_field hold_key)
  # GitHub squash-merges: the branch's tree lands on main as ONE new commit (the branch tip never becomes an ancestor of main)
  ( cd "$L/lung" && git fetch -q origin && git checkout -q --detach origin/main && git merge -q --squash "origin/agent/1-t1" \
      && git commit -q -m "Refresh HANDOFF section 6 numbers (#1)" && git push -q origin HEAD:refs/heads/main ) || fail "could not squash-merge on the remote"
  echo MERGED > "$L/gh.state"
  LUNG_HOME="$L/home" LUNG_CHIEF_DIR="$L/chief" "$S/bin/lung-agent" resolve "$key" "merge" >/dev/null || fail "resolve failed"
  start_mock '{"delay_ms":20,"replies":["x"],"by_model":{"mock-chief":{"replies":[{"tool_calls":[{"name":"list_items","arguments":{}}]},{"tool_calls":[{"name":"close_ask","arguments":{"issue":1}}]},"Ask 1 is closed: its PR merged."]}}}' "$L/mock2.log"
  legenv pass
  ( cd "$L/lung" && timeout 400 env -u LUNG_LEDGER_WRITE "${LEGENV[@]}" scripts/chief-run ) > "$L/run.out" 2>&1 || fail "the tick after the merge failed"
  stop_mock
  [ "$(item_field stage)" = retired ] || fail "the merged PR's ask is '$(item_field stage)', not retired (close_ask must read the PR's state, not guess from refs)"
  grep 'merged=yes' <<<"$(tail -n 1 "$L/chief/runs.log")" >/dev/null || fail "runs.log does not say merged=yes: $(tail -n 1 "$L/chief/runs.log")"
  echo "e2e [retire]: the ask was retired when its PR merged"
fi
echo "tier2: e2e bootstrap: one ask, chief -> steward -> crew -> validate_gate (protected set, real tier1, judge) -> PR; the three FAIL twins deliver nothing: ok"
