#!/usr/bin/env bash
# Offline test (mock model, stub crew) of the feasibility check at delegation (LungSpec.Feasibility; the unproductive-calls report, root cause 2, fix (c)).
# A steward that delegates a task whose EVERY named path is one the crew cannot write is refused BEFORE any member starts: the refusal is typed blocked(kind: paths), says why and what to do in
# plain words, and no crew runs (so no model call is made for it). The #91 shape: a task editing only scripts/*.sh is refused. Naming NO file (discover mode, the normal case) and a MIXED set
# are assigned (the mixed one names what it excludes); a directory is not refused for what it holds. A red base (a probe once per base; a refused task never costs a probe) refuses a
# task that edits; a green base and a read-only task are admitted; the default jail set is the one scripts/task mounts. The first-write stop is scripts/test_write_stop.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
. scripts/git-hermetic.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
mkdir -p "$T/repo/scripts" "$T/fleet"
cp scripts/protected-paths.txt "$T/repo/scripts/protected-paths.txt"
git -C "$T/repo" init -q -b main && git -C "$T/repo" add -A && git -C "$T/repo" commit -q -m base
printf '#!/usr/bin/env bash\necho "$1" >> %s/crew.ids\necho "committed on agent/t1"\n' "$T" > "$T/crew"; chmod +x "$T/crew"
fail() { echo "tier1: feasibility: $1" >&2; cat "$T/out" >&2; exit 1; }
# the default jail set of the spec is the one scripts/task mounts read-only
want=$(sed -n 's/^  protect=${LUNG_JAIL_PROTECT:-\(spec:[^}]*\)}$/\1/p' scripts/task)
got=$(sed -n 's/^def defaultJailReadOnly : List String := \[\(.*\)\]$/\1/p' spec/LungSpec/Feasibility.lean | tr -d '" ' | tr ',' ':')
[ -n "$want" ] && [ "$want" = "$got" ] && ran_case || fail "the spec's default jail set ($got) is not scripts/task's ($want)"
dg() { printf '{"tool_calls":[{"name":"delegate","arguments":{"goal":"g","done_when":"d","delivery":"branch","autonomy":"%s","files":"%s"}}]}' "$1" "$2"; }
run() {  # run NAME PROBE REPLIES-JSON: a steward on the mock; PROBE is the LUNG_BASE_PROBE command ("" = none)
  local name=$1 probe=$2 R=$3
  stopmock; rm -rf "$T/fleet-$name"; mkdir -p "$T/fleet-$name"
  MOCK_LOG="$T/mock-$name.log" mock_serve "$R"
  env LUNG_ROLE=steward LUNG_FLEET_DIR="$T/fleet-$name" LUNG_REPO="$T/repo" LUNG_PROJECT=1 LUNG_REQUEST=1 LUNG_CREW_CMD="$T/crew" LUNG_HOME="$T/home" ${probe:+"LUNG_BASE_PROBE=$probe"} ${JAILENV:+"LUNG_JAIL_PROTECT=$JAILENV"} \
    LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j-$name" LUNG_CALLS_PER_HOUR=1000 \
    timeout 90 .lake/build/bin/lung-agent "Do the tasks." > "$T/out" 2>&1 || true
}
# A: the #91 shape, the protected set, a bad path, a dodged spelling: refused; NAMING NOTHING (discover) and a MIXED set: assigned (the mixed one names what it excludes)
R="{\"delay_ms\":200,\"replies\":[
 $(dg edit_and_commit 'scripts/cgate.py, scripts/fbip.py, scripts/tier1.sh'),
 $(dg edit 'impl/Lung/Fleet.lean'),
 $(dg edit '/etc/passwd'),
 $(dg edit './scripts//lint-x.sh'),
 $(dg edit ''),
 $(dg edit 'docs/limits.md, scripts/tier1.sh'),
 $(dg edit 'impl/Lung, docs'),
 {\"tool_calls\":[{\"name\":\"list_tasks\"}]},
 \"Done.\"]}"
run A "" "$R"
grep -q "\[fleet\] delegate -> \[blocked(readOnlyPath: scripts/cgate.py, scripts/fbip.py, scripts/tier1.sh): the crew cannot do this task" "$T/out" && ran_case || fail "the #91 shape (scripts/*) was not refused as blocked(readOnlyPath ...), naming its paths"
grep -aq "read-only in the crew's jail.*No crew was started and no model call was made. What to do: name the files the crew can write; split the task so each part names its own; or declare it read_only" "$T/j-A" && ran_case || fail "the refusal does not say why and what to do in plain words"
grep -q "\[fleet\] delegate -> \[blocked(protectedPath: impl/Lung/Fleet.lean): the crew cannot do this task" "$T/out" && ran_case || fail "a protected file was not refused as blocked(protectedPath ...)"
grep -q "\[fleet\] delegate -> \[blocked(badPath: /etc/passwd): the crew cannot do this task" "$T/out" && ran_case || fail "a bad path was not refused"
grep -q "\[fleet\] delegate -> \[blocked(readOnlyPath: scripts/lint-x.sh)" "$T/out" && ran_case || fail "a dodged spelling (./scripts//lint-x.sh) was not refused as scripts/lint-x.sh"
grep -q "\[fleet\] delegate -> \[task 1 assigned" "$T/out" && ran_case || fail "a task naming no file (discover mode) was refused or not assigned"
grep -aq "task 2 assigned to crew coder #[0-9]*; it runs in its own worktree. Its result arrives as a message. Not included: blocked(readOnlyPath: scripts/tier1.sh); a crew cannot write that path and stops at its first write there" "$T/j-A" && ran_case || fail "a mixed set was not assigned with its bad path named as excluded"
grep -q "\[fleet\] delegate -> \[task 3 assigned" "$T/out" && ran_case || fail "a task naming directories (one holding protected files) was refused"
for _ in $(seq 200); do [ -f "$T/crew.ids" ] && [ "$(wc -l < "$T/crew.ids")" -ge 3 ] && break; sleep 0.05; done
[ "$(wc -l < "$T/crew.ids")" = 3 ] && ran_case || fail "exactly the three admitted tasks must start a crew (got: $(cat "$T/crew.ids" 2>/dev/null))"
advice() { grep -aq "$1" "$T/j-A" && ran_case || fail "a refusal does not say what to do (name the files, split the task, or declare it read_only): $1"; }
advice 'blocked(protectedPath: impl/Lung/Fleet.lean).*in the protected set.*What to do: name the files the crew can write; split the task'
advice 'blocked(badPath: /etc/passwd).*not a path inside the repository.*What to do: name the files the crew can write; split the task'
# B: a red base: the probe runs once per base, only for a task nothing static refuses (named or discover); the refusal names the check
printf '#!/usr/bin/env bash\necho probe >> %s/probe.count\necho "tier1: lake build failed (the gate is red on main)"\nexit 1\n' "$T" > "$T/probe-red"; chmod +x "$T/probe-red"
rm -f "$T/crew.ids"
R="{\"delay_ms\":200,\"replies\":[
 $(dg edit 'scripts/tier1.sh'),
 $(dg edit 'docs/limits.md'),
 $(dg edit ''),
 $(dg edit 'docs/limits.md, impl/Lung/Other.lean'),
 \"Base is red.\"]}"
run B "$T/probe-red" "$R"
grep -aq "blocked(redBase: tier1: lake build failed (the gate is red on main)): the finish gate is red on the base" "$T/j-B" && ran_case || fail "a red base did not refuse a feasible task, naming the failing check"
[ "$(grep -c "\[fleet\] delegate -> \[blocked(redBase" "$T/out")" = 3 ] && ran_case || fail "the delegations on the red base (named, discover, named) were not all refused"
[ "$(wc -l < "$T/probe.count")" = 1 ] && ran_case || fail "the probe ran $(wc -l < "$T/probe.count") times: once per base, and never for a refused task"
[ ! -e "$T/crew.ids" ] && ran_case || fail "a crew was started on a red base"
# C: a green base, and a read-only task: both admitted, the crew runs once for each
printf '#!/usr/bin/env bash\necho probe >> %s/probe-green.count\nexit 0\n' "$T" > "$T/probe-green"; chmod +x "$T/probe-green"
R="{\"delay_ms\":500,\"replies\":[
 $(dg edit 'docs/limits.md'),
 $(dg read_only ''),
 {\"tool_calls\":[{\"name\":\"list_tasks\"}]},
 \"Both running.\"]}"
run C "$T/probe-green" "$R"
grep -q "\[fleet\] delegate -> \[task 1 assigned" "$T/out" && ran_case || fail "a feasible task on a green base was not assigned"
grep -q "\[fleet\] delegate -> \[task 2 assigned" "$T/out" && ran_case || fail "a read_only task naming no file was not assigned"
for _ in $(seq 200); do [ -f "$T/crew.ids" ] && [ "$(wc -l < "$T/crew.ids")" -ge 2 ] && break; sleep 0.05; done
[ "$(wc -l < "$T/crew.ids")" = 2 ] && ran_case || fail "the crews of the two admitted tasks did not both start"
[ "$(wc -l < "$T/probe-green.count")" = 1 ] && ran_case || fail "the green probe ran more than once, or not at all"
# D: the protected classification IS THE LANDER'S: for a corpus of paths, the ones the steward excludes as protectedPath are exactly the ones scripts/protected-approvals.sh (the real gate) says touch the
# protected set (the jail set is emptied so only the protected list speaks)
ROOT=$PWD; S=$T/scratch; mkdir -p "$S/scripts" && git -C "$S" init -q -b main && cp scripts/protected-paths.txt "$S/scripts/protected-paths.txt" && git -C "$S" add -A && git -C "$S" commit -q -m base
cands="spec/LungSpec/Foo.lean substrate/x.c docs/trust-boundary.md docs/trust-ledger.md lean-toolchain lakefile.lean mise.toml AGENTS.md CODEOWNERS grants/a.json impl/Lung/Fleet.lean impl/Lung/Footprint.lean impl/Lung/guest.py impl/Lung/Other.lean docs/limits.md README.md specs/x scripts/tier1.sh scripts/lint-new.sh scripts/NewGate.lean scripts/new-baseline.txt scripts/gen-new.sh scripts/test_new.sh scripts/task .github/workflows/ci.yml .config/x"   # select: data
for f in $cands; do mkdir -p "$S/$(dirname "$f")"; echo x > "$S/$f"; done
git -C "$S" add -A && git -C "$S" commit -q -m cands
want=$( cd "$S" && "$ROOT/scripts/protected-approvals.sh" --touched HEAD~1 HEAD | LC_ALL=C sort )
[ -n "$want" ] && ran_case || fail "D: the lander's own check named no protected path (the oracle did not run)"
files=$(echo $cands | tr ' ' ','); rm -f "$T/crew.ids"
R="{\"delay_ms\":200,\"replies\":[$(dg edit "$files"),\"Done.\"]}"
JAILENV=zzz run D "" "$R"
got=$(grep -aom1 'Not included: blocked(protectedPath: [^)]*)' "$T/j-D" | sed 's/.*protectedPath: //; s/)$//' | tr ',' '\n' | sed 's/^ //' | LC_ALL=C sort)
[ "$got" = "$want" ] && ran_case || { echo "tier1: feasibility: D: the steward's protected set differs from the lander's" >&2; diff <(echo "$want") <(echo "$got") >&2; exit 1; }
ran_done test_feasibility
echo "feasibility: a delegation that names only paths a crew cannot write, or whose base is red, is refused before any crew starts, in plain words; naming nothing, a mixed set and directories are assigned: ok"
