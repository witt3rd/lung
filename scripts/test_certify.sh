#!/usr/bin/env bash
# Tier 1: scripts/certify.py (the base certificate and the delta evaluator) can act and can stop. In a scratch repo with a local bare remote:
#  emit writes a certificate with every field (head, base = merge-base with main, sha256 of the diff, the files touched, one entry per suite in the log, the gate numbers)
#  under the git common dir, and prints its sha256; a dirty tree, a log with no suite line and a head that is not on a branch of main are refused.
#  check: no certificate = 11; main has not moved = 0 ("delta empty"); each of a tampered diff_hash, a tampered affected_contracts, a FAIL status, a missing suite,
#  a base that is not an ancestor of the head and a base that is not on main is REFUSED (1); a delta that touches a file the submission touched, any global file
#  (scripts/, lakefile, a baseline), a generated path, or a Lean module on the other's import closure (either direction) is an OVERLAP (10, run the full Tier 1);
#  a delta in Lean modules disjoint from the submission's closure is valid (0). `run` writes no certificate when the Tier 1 command fails.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
cert=$(pwd)/scripts/certify.py
fail() { echo "tier1: certify: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
git init -q --bare -b main "$T/remote.git"; git clone -q "$T/remote.git" "$T/w" 2>/dev/null; cd "$T/w"
git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
mkdir -p impl/Lung spec/LungSpec scripts; printf 'scripts/base.txt\n' > scripts/generated-paths.txt; echo 1 > scripts/base.txt
for m in A B C D; do echo "def x := 1" > impl/Lung/$m.lean; done; printf 'import Lung.B\ndef y := 1\n' > impl/Lung/A.lean   # A imports B; C and D stand alone
printf 'import Lung.D\n' > impl/Lung.lean; echo x > scripts/other.sh
git add -A; git commit -qm base; git push -q origin HEAD:main; git fetch -q origin
M0=$(git rev-parse HEAD)
LOG="$T/log"; printf 'closure gate: spec 4 | total 14 | specified share 25.28%% (floor 25.00%%)\ntrust ledger: 23 entries\nok   scripts/test_a.sh (3 s)\nok   scripts/test_b.sh (7 s)\nrun-tests-parallel: 2 scripts passed\n' > "$LOG"
emit() { python3 "$cert" emit --log "$LOG" --seconds 12 --id "${1:-pr1}" 2>/dev/null; }
check() { rc=0; out=$(python3 "$cert" check --head "$(git rev-parse HEAD)" --main origin/main 2>&1) || rc=$?; }
want() { [ "$rc" = "$1" ] && grep -q "$2" <<<"$out" && ran_case || fail "$3: wanted exit $1 and '$2', got exit $rc: $out"; }
common=$(git rev-parse --path-format=absolute --git-common-dir)
sub() { git checkout -q -B "$1" origin/main; }          # a submission branch off main
move() { git checkout -q -B mv origin/main; "$@"; git add -A; git commit -qm mv; git push -q -f origin mv:main; git fetch -q origin; git checkout -q -; }   # main moves: run the edit, push to main
# --- emit
sub s1; echo 2 >> impl/Lung/C.lean; git commit -qam s1
h=$(git rev-parse HEAD); sha=$(emit | tail -1); f=$common/certificates/$h.json
[ -f "$f" ] && [ "$sha" = "$(sha256sum "$f" | cut -d' ' -f1)" ] && ran_case || fail "emit: no certificate at $f or its printed sha256 is not the file's"
jq -e --arg h "$h" --arg b "$M0" --arg d "$(git diff --binary --no-ext-diff --no-renames --full-index "$M0" "$h" | sha256sum | cut -d' ' -f1)" \
  '.head_sha==$h and .base_sha==$b and .diff_hash==$d and .submission_id=="pr1" and .suite_status=="PASS" and .affected_contracts==["impl/Lung/C.lean"]
   and .suites["scripts/test_a.sh"]=={status:"pass",seconds:3} and .suites["scripts/test_b.sh"].seconds==7 and .gates.tier1_seconds==12 and .gates.trust_ledger_entries==23
   and (.gates.closure|startswith("closure gate: spec 4"))' "$f" >/dev/null && ran_case || fail "emit: the certificate lacks a field or one is wrong: $(cat "$f")"
echo dirty >> impl/Lung/C.lean; rc=0; emit pr1 >/dev/null 2>&1 || rc=$?; [ "$rc" != 0 ] && ran_case || fail "emit certified a dirty tree"; git checkout -q impl/Lung/C.lean
printf 'trust ledger: 1 entries\n' > "$T/empty"; rc=0; python3 "$cert" emit --log "$T/empty" --seconds 1 --id x >/dev/null 2>&1 || rc=$?; [ "$rc" != 0 ] && ran_case || fail "emit certified a log with no suites"
# --- check
check; want 0 "delta empty: certificate valid" "main has not moved"
git checkout -q --detach; rc=0; out=$(python3 "$cert" check --head "$h" --main origin/main 2>&1) || rc=$?; [ "$rc" = 0 ] && ran_case || fail "check by head sha failed: $out"; git checkout -q s1
tamper() { cp "$f" "$T/orig"; jq "$1" "$T/orig" > "$f"; check; cp "$T/orig" "$f"; }
tamper '.diff_hash=("0"*64)'; want 1 "tampered" "diff_hash"
tamper '.affected_contracts=[]'; want 1 "tampered" "affected_contracts"
tamper '.suite_status="FAIL"'; want 1 "not PASS" "FAIL status"
tamper '.suites={}'; want 1 "no suite" "no suites"
tamper '.suites["scripts/test_a.sh"].status="fail"'; want 1 "not PASS" "a failed suite"
tamper '.base_sha=("1"*40)'; want 1 "base" "an unknown base"
tamper '.head_sha=("2"*40)'; want 1 "head" "another head"
other=$(git commit-tree -m other "$(git rev-parse HEAD^{tree})"); tamper ".base_sha=\"$other\""; want 1 "base" "a base that is not an ancestor of the head"
rm "$f"; check; want 11 "no certificate" "no certificate"; emit >/dev/null
# --- stale certificates: main moves under the submission
move sh -c 'echo 3 > impl/Lung/D.lean'; check; want 0 "no overlap" "Lean modules disjoint from the submission's closure"
move sh -c 'echo 3 >> impl/Lung/C.lean'; check; want 10 "overlap" "the same file"
sub s2; echo 4 >> impl/Lung/A.lean; git commit -qam s2; emit pr2 >/dev/null; check; want 0 "delta empty" "s2 certified on current main"
move sh -c 'echo 5 > impl/Lung/B.lean'; check; want 10 "overlap" "main changed a module the submission imports"
sub s3; echo 6 >> impl/Lung/B.lean; git commit -qam s3; emit pr3 >/dev/null
move sh -c 'echo 7 > impl/Lung/A.lean'; check; want 10 "overlap" "main changed a module that imports the submission's"
sub s4; echo 8 >> impl/Lung/D.lean; git commit -qam s4; emit pr4 >/dev/null
move sh -c 'echo 9 > impl/Lung.lean'; check; want 10 "overlap" "main changed the umbrella, which imports the submission's module"
sub s5; echo 8 >> impl/Lung/C.lean; git commit -qam s5; emit pr5 >/dev/null
move sh -c 'echo 9 > scripts/other.sh'; check; want 10 "global" "main changed a script"
sub s6; echo 8 >> impl/Lung/C.lean; git commit -qam s6; emit pr6 >/dev/null
move sh -c 'echo 9 > scripts/base.txt'; check; want 10 "generated" "main changed a generated path"
sub s7; echo 8 >> scripts/other.sh; git commit -qam s7; emit pr7 >/dev/null
move sh -c 'echo 9 >> impl/Lung/C.lean'; check; want 10 "global" "the submission changed a script"
sub s8; echo 8 >> impl/Lung/C.lean; git commit -qam s8; emit pr8 >/dev/null   # a base that is not on main: main is reset to a commit that does not contain it
git checkout -q -B detached "$M0"; git commit -q --allow-empty -m side; git push -q -f origin detached:main; git fetch -q origin; git checkout -q s8; check; want 1 "history" "a base that main's history no longer contains"
# --- run: a failing Tier 1 writes no certificate; a passing one does
git push -q -f origin "$M0:main"; git fetch -q origin; sub s9; echo 8 >> impl/Lung/C.lean; git commit -qam s9; h9=$(git rev-parse HEAD)
rc=0; TIER1_CMD="echo 'ok   scripts/x.sh (1 s)'; exit 7" python3 "$cert" run --id pr9 >/dev/null 2>&1 || rc=$?
[ "$rc" != 0 ] && [ ! -e "$common/certificates/$h9.json" ] && ran_case || fail "run certified a failing Tier 1 (exit $rc)"
TIER1_CMD="echo 'ok   scripts/x.sh (1 s)'" python3 "$cert" run --id pr9 >/dev/null 2>&1 && jq -e '.suites|keys==["scripts/x.sh"]' "$common/certificates/$h9.json" >/dev/null && ran_case || fail "run did not certify a passing Tier 1"
ran_done test_certify
echo "certify: a certificate has every field; tampering, a failed suite, a foreign base and every overlap class are refused or sent to the full Tier 1; a disjoint delta is valid; a failing Tier 1 makes none: ok"
