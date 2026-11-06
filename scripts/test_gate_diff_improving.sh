#!/usr/bin/env bash
# Tier 1: scripts/gate-diff-improving.sh can fail. In a scratch repo seeded with the real gate files, each mutation of the head is judged against the base:
# a raised handler mass / unverified module / alloc / rc / fresh / open, a fallen proved or reuse or specified share, a target moved up or removed, an unknown key,
# a removed or changed tier1 line, a weakened tier1 line, a changed list, a changed gate source and a hand-edited generated file FAIL (exit 1, naming the line);
# the matching improvements, an added tier1 test line and a re-rendered ledger PASS (exit 0); an unrelated file is not judged.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
root=$(pwd); gate=$root/scripts/gate-diff-improving.sh
fail() { echo "tier1: gate-diff-improving: $*" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git init -q -b main "$T/r"; cd "$T/r"; git config user.email t@t; git config user.name t; git config core.hooksPath /dev/null
mkdir -p scripts docs spec/LungSpec
files="scripts/closure-baseline.txt scripts/cgate-baseline.txt scripts/fbip-baseline.txt scripts/ledger-baseline.txt scripts/footprint-baseline.txt scripts/tier1.sh scripts/closure-handlers.txt
scripts/closure-refined.txt scripts/protected-paths.txt scripts/generated-paths.txt scripts/ClosureGate.lean scripts/LedgerGate.lean scripts/cgate.py scripts/fbip.py docs/proof-ledger.md"
for f in $files; do cp "$root/$f" "$f"; done
echo "-- ledger" > spec/LungSpec/Ledger.lean; echo unrelated > docs/other.md
# the approvals ON THE BASE (the owner's word): one exact rise of the handler mass, one of a target (never honoured), one of an unverified module, one of an allocation (a named-field file)
H=$(awk '$1=="handler_mass"{print $2}' scripts/closure-baseline.txt); TG=$(awk '$1=="handler_mass_target"{print $2}' scripts/closure-baseline.txt)
F4=$(awk '$1=="m4_allocs_turn0"{print $2}' scripts/footprint-baseline.txt); F5=$(awk '$1=="m5_faults"{print $2}' scripts/footprint-baseline.txt)
AL=$(grep -m1 '^LungSpec/Agent ' scripts/cgate-baseline.txt | sed -E 's/.* alloc=([0-9]+).*/\1/')
cat > scripts/baseline-approvals.txt <<EOT
# approvals (test)
closure-baseline.txt | handler_mass | $H | $((H + 7)) | the approved rise | 2026-11-05
closure-baseline.txt | handler_mass_target | $TG | $((TG + 1)) | a target rise: never honoured | 2026-11-05
closure-baseline.txt | Lung.CopilotNet | 7 | 9 | an approved module rise | 2026-11-05
cgate-baseline.txt | LungSpec/Agent alloc | $AL | $((AL + 3)) | an approved allocation rise | 2026-11-05
footprint-baseline.txt | m4_allocs_turn0 | $F4 | $((F4 + 306)) | an approved footprint rise (a key-value file: the bare key) | 2026-11-05
footprint-baseline.txt | m5_faults | $F5 | $((F5 + 14)) | a second approved footprint rise, used twice below | 2026-11-05
footprint-baseline.txt | m9_target | - | 5 | a footprint target: never honoured | 2026-11-05
EOT
git add -A; git commit -qm base; base=$(git rev-parse HEAD)
# mut <name> <expected: pass|fail> <needle expected in the output> <command that mutates the tree>
mut() {
  local name=$1 want=$2 needle=$3; shift 3
  "$@"; git add -A; git commit -qm "$name" --allow-empty
  out=$("$gate" ${GDI_FLAGS:-} "$base" HEAD 2>&1) && rc=0 || rc=$?
  if [ "$want" = pass ]; then [ "$rc" = 0 ] && grep -qx PASS <<<"$out" && ran_case || fail "$name: an improving change was refused ($out)"
  else [ "$rc" = 1 ] && grep -qx FAIL <<<"$out" && ran_case || fail "$name: expected FAIL, got rc=$rc ($out)"; fi
  if [ -n "$needle" ] && ! grep -qF -- "$needle" <<<"$out"; then fail "$name: '$needle' not in the output ($out)"; fi
  git reset -q --hard "$base"
}
num() { sed -i -E "$1" "$2"; }
mut "no change"                pass ""                       true
mut "unrelated file"           pass ""                       eval 'echo x >> docs/other.md'
mut "handler mass raised"      fail "handler_mass"           num 's/^handler_mass ([0-9]+)/echo "handler_mass $((\1+1))"/e' scripts/closure-baseline.txt
mut "handler mass lowered"     pass "closure-baseline"       num 's/^handler_mass ([0-9]+)/echo "handler_mass $((\1-1))"/e;s/^handler_mass_target ([0-9]+)/echo "handler_mass_target $((\1-1))"/e' scripts/closure-baseline.txt
mut "target raised"            fail "handler_mass_target"    num 's/^handler_mass_target ([0-9]+)/echo "handler_mass_target $((\1+1))"/e' scripts/closure-baseline.txt
mut "target removed"           fail "removed"                num '/^handler_mass_target/d' scripts/closure-baseline.txt
mut "alloc target removed"     fail "alloc_target"           num '/^alloc_target/d' scripts/cgate-baseline.txt
mut "unverified module raised" fail "Lung.CopilotNet"        num 's/^(Lung.CopilotNet) 7/\1 8/' scripts/closure-baseline.txt
mut "unverified module lowered" pass "closure-baseline"      num 's/^(Lung.CopilotNet) 7/\1 6/' scripts/closure-baseline.txt
mut "new unverified module"    fail "Lung.New"               eval 'echo "Lung.New 1" >> scripts/closure-baseline.txt'
mut "specified share fell"     fail "specified_share"        num 's/^specified_share ([0-9]+) /specified_share 1 /' scripts/closure-baseline.txt
mut "specified share rose"     pass "closure-baseline"       num 's/^specified_share ([0-9]+) /echo "specified_share $((\1+1)) "/e' scripts/closure-baseline.txt
mut "unknown closure key"      fail "unknown key"            eval 'echo "free_lunch 0" >> scripts/closure-baseline.txt'
mut "alloc raised"             fail "alloc"                  num '0,/^(LungSpec\/Agent .*alloc=)[0-9]+/s//\199/' scripts/cgate-baseline.txt
mut "alloc lowered"            pass "cgate-baseline"         num '0,/^(LungSpec\/Agent .*alloc=)[0-9]+/s//\11/' scripts/cgate-baseline.txt
mut "rc raised"                fail "rc"                     num '0,/^(LungSpec\/Agent .*rc=)[0-9]+/s//\1999/' scripts/cgate-baseline.txt
mut "alloc target raised"      fail "alloc_target"           num 's/^alloc_target ([0-9]+)/echo "alloc_target $((\1+1))"/e' scripts/cgate-baseline.txt
mut "alloc target lowered"     pass "cgate-baseline"         num 's/^alloc_target ([0-9]+)/echo "alloc_target $((\1-1))"/e' scripts/cgate-baseline.txt
mut "unknown cgate field"      fail "unknown field"          num '0,/^(LungSpec\/Agent .*)/s//\1 extra=1/' scripts/cgate-baseline.txt
mut "cgate module dropped"     fail "removed"                num '/^LungSpec\/Agent /d' scripts/cgate-baseline.txt
mut "fbip fresh raised"        fail "fresh"                  num '0,/^(lp_lung_LungSpec_Agent_issue .*fresh=)[0-9]+/s//\199/' scripts/fbip-baseline.txt
mut "fbip reuse fell"          fail "reuse"                  num '0,/^(lp_lung_LungSpec_System_turnStep .*reuse=)[0-9]+/s//\10/' scripts/fbip-baseline.txt
mut "fbip fresh lowered"       pass "fbip-baseline"          num '0,/^(lp_lung_LungSpec_Agent_issue .*fresh=)[0-9]+/s//\11/' scripts/fbip-baseline.txt
mut "ledger proved fell"       fail "proved"                 num 's/^proved ([0-9]+)/echo "proved $((\1-1))"/e' scripts/ledger-baseline.txt
mut "ledger open rose"         fail "open"                   num 's/^open ([0-9]+)/echo "open $((\1+1))"/e' scripts/ledger-baseline.txt
mut "ledger improved + md"     pass "proof-ledger"           eval 'sed -i -E "s/^proved ([0-9]+)/echo \"proved \$((\1+1))\"/e" scripts/ledger-baseline.txt; echo x >> docs/proof-ledger.md'
mut "ledger md hand edit"      fail "proof-ledger"           eval 'echo x >> docs/proof-ledger.md'
mut "ledger md re-rendered"    pass "proof-ledger"           eval 'echo "-- ledger2" > spec/LungSpec/Ledger.lean; echo x >> docs/proof-ledger.md'
mut "baseline deleted"         fail "disappears"             git rm -q scripts/fbip-baseline.txt
mut "tier1 line added"         pass "only added lines"       eval 'sed -i "/^scripts\/trust-ledger-check.sh/a par scripts\/test_new.sh" scripts/tier1.sh'
mut "tier1 line removed"       fail "removed/changed"        eval 'sed -i "/^scripts\/trust-ledger-check.sh/d" scripts/tier1.sh'
mut "tier1 line changed"      fail "removed/changed"        eval 'sed -i "s/^scripts\/trust-ledger-check.sh/scripts\/trust-ledger-check.sh x/" scripts/tier1.sh'
mut "tier1 || true added"     fail "weakening"              eval 'sed -i "/^scripts\/trust-ledger-check.sh/a scripts/test_new.sh || true" scripts/tier1.sh'
mut "tier1 exit 0 added"      fail "weakening"              eval 'sed -i "/^scripts\/trust-ledger-check.sh/a exit 0" scripts/tier1.sh'
mut "tier1 joined line"       fail "joins"                  eval 'sed -i "/^denied=/i echo x \\\\" scripts/tier1.sh'
for f in scripts/closure-handlers.txt scripts/closure-refined.txt scripts/protected-paths.txt scripts/generated-paths.txt; do
  mut "list $f changed"       fail "$f"                     eval "echo '# x' >> $f"
done
for f in scripts/ClosureGate.lean scripts/LedgerGate.lean scripts/cgate.py scripts/fbip.py; do
  mut "gate source $f changed" fail "$f"                    eval "echo '# x' >> $f"
done
mut "a gate source added"      fail "scripts/AxiomGate.lean" eval 'echo x > scripts/AxiomGate.lean'
# APPROVED RISES (scripts/baseline-approvals.txt on the base): exact, one-time, never a target, never edited by the change that uses it
hm() { sed -i -E "s/^handler_mass ([0-9]+)/handler_mass $1/" scripts/closure-baseline.txt; }
mut "approved: the exact rise"            pass "approved on the base"   hm $((H + 7))
mut "approved: a module, exactly"         pass "approved on the base"   num 's/^(Lung.CopilotNet) 7/\1 9/' scripts/closure-baseline.txt
mut "approved: a named-field rise"        pass "approved on the base"   num "0,/^(LungSpec\/Agent .*alloc=)[0-9]+/s//\1$((AL + 3))/" scripts/cgate-baseline.txt
mut "approved: bigger than approved"      fail "not approved"           hm $((H + 8))
mut "approved: smaller than approved"     fail "not approved"           hm $((H + 6))
mut "approved: another metric"            fail "no approval line"       num 's/^(Lung.CopilotNet) 7/\1 10/' scripts/closure-baseline.txt
mut "approved: another file's metric"     fail "alloc"                  num '0,/^(LungSpec\/Agent .*alloc=)[0-9]+/s//\1999/' scripts/cgate-baseline.txt
mut "approved: a forged approval in the same change" fail "edits the approvals file" eval "hm $((H + 9)); echo \"closure-baseline.txt | handler_mass | $H | $((H + 9)) | forged | 2099-01-01\" >> scripts/baseline-approvals.txt"
mut "approved: the real rise with the approvals file touched" fail "edits the approvals file" eval "hm $((H + 7)); echo '# x' >> scripts/baseline-approvals.txt"
mut "approved: a target rise, though a line names it" fail "target"       num 's/^handler_mass_target ([0-9]+)/echo "handler_mass_target $((\1+1))"/e' scripts/closure-baseline.txt
mut "approved: no line for a new key"     fail "no approval line"       eval 'echo "Lung.New 1" >> scripts/closure-baseline.txt'
# THE FOOTPRINT BASELINE (`key value` rows, scripts/fgate.sh): any number may only fall; a rise is approvable EXACTLY like the other positional files (the bare key, on the base, one time, never a target, never by the change itself)
fp() { sed -i -E "s/^($1) [0-9]+/\1 $2/" scripts/footprint-baseline.txt; }
mut "footprint: a fall"                       pass "footprint-baseline"    fp m1_bytes_per_agent 500
mut "footprint: an approved rise"             pass "approved on the base"  fp m4_allocs_turn0 $((F4 + 306))
mut "footprint: two approved rises"           pass "approved on the base"  eval "fp m4_allocs_turn0 $((F4 + 306)); fp m5_faults $((F5 + 14))"
mut "footprint: the same rise, no line"       fail "no approval line"      fp m3_allocs_d0 99999
mut "footprint: a key the line does not name" fail "no approval line"      fp m4_alloc_slope 99999
mut "footprint: bigger than approved"         fail "no approval line"      fp m4_allocs_turn0 $((F4 + 307))
mut "footprint: smaller than approved"        fail "no approval line"      fp m4_allocs_turn0 $((F4 + 305))
mut "footprint: a key removed"                fail "removed"               eval "sed -i '/^m1_bytes_per_agent /d' scripts/footprint-baseline.txt"
mut "footprint: a forged line in the same change" fail "edits the approvals file" eval "fp m3_allocs_d50 99999; echo 'footprint-baseline.txt | m3_allocs_d50 | 356 | 99999 | forged | 2099-01-01' >> scripts/baseline-approvals.txt"
mut "footprint: the real rise with the approvals file touched" fail "edits the approvals file" eval "fp m4_allocs_turn0 $((F4 + 306)); echo '# x' >> scripts/baseline-approvals.txt"
mut "footprint: a target, though a line names it" fail "target"            eval "echo 'm9_target 5' >> scripts/footprint-baseline.txt"
mut "footprint: a new key, no line"           fail "no approval line"      eval "echo 'm8_new 5' >> scripts/footprint-baseline.txt"
# ONE TIME: the approved footprint rise lands, the number falls back, the same rise again is "already used"
fp m5_faults $((F5 + 14)); git add -A; git commit -qm "the approved footprint rise lands"; fp m5_faults "$F5"; git add -A; git commit -qm "the faults fall back"; base3=$(git rev-parse HEAD)
fp m5_faults $((F5 + 14)); git add -A; git commit -qm "the same footprint rise again"
out=$("$gate" "$base3" HEAD 2>&1) && rc=0 || rc=$?
[ "$rc" = 1 ] && grep -qF "already used" <<<"$out" && ran_case || fail "a footprint approval was used twice ($out)"
git reset -q --hard "$base"
# ONE TIME: after the approved rise landed and the mass fell back, the same line does not authorize the same rise again
hm $((H + 7)); git add -A; git commit -qm "the approved rise lands"; hm "$H"; git add -A; git commit -qm "the mass falls back"; base2=$(git rev-parse HEAD)
hm $((H + 7)); git add -A; git commit -qm "the same rise again"
out=$("$gate" "$base2" HEAD 2>&1) && rc=0 || rc=$?
[ "$rc" = 1 ] && grep -qF "already used" <<<"$out" && ran_case || fail "an approval was used twice ($out)"
git reset -q --hard "$base"
# the approved rise lands once: judged against the base before the landing it passes, judged again against a base that has it (the baseline already at the rise) it is no change
hm $((H + 7)); git add -A; git commit -qm "landed"; landed=$(git rev-parse HEAD); echo y >> docs/other.md; git add -A; git commit -qm "later unrelated"
out=$("$gate" "$landed" HEAD 2>&1) && rc=0 || rc=$?
[ "$rc" = 0 ] && ran_case || fail "a change after the landed rise was refused ($out)"
git reset -q --hard "$base"
# --suite-judged (what scripts/land runs): lists and gate source are judged by the relabel-attack suite and baseline-monotone, not refused outright; everything else is judged as before
export GDI_FLAGS=--suite-judged
mut "suite: a list changed"            pass "judged by the relabel-attack suite" eval "echo '# x' >> scripts/closure-handlers.txt"
mut "suite: gate source changed"       pass "judged by the relabel-attack suite" eval "echo '# x' >> scripts/ClosureGate.lean"
mut "suite: baseline raise still fails" fail "handler_mass"     num 's/^handler_mass ([0-9]+)/echo "handler_mass $((\1+1))"/e' scripts/closure-baseline.txt
mut "suite: protected entry dropped"   fail "drops protection"  eval "sed -i '/^spec\\//d' scripts/protected-paths.txt"
mut "suite: protected entry narrowed"  fail "drops protection"  eval "sed -i 's|^spec/\$|spec/LungSpec/Agent.lean|' scripts/protected-paths.txt"
mut "suite: protected entry added"     pass "still protected"   eval "echo newdir/ >> scripts/protected-paths.txt"
mut "suite: tier1 guard added"         pass "only added lines"  eval "sed -i '/^scripts\/trust-ledger-check.sh/a [ -n \"\$x\" ] || { echo \"tier1: x\" >\&2; exit 1; }' scripts/tier1.sh"
tier1_add() { printf '%s\n' "$1" > l.tmp; sed -i '/^scripts\/trust-ledger-check.sh/r l.tmp' scripts/tier1.sh; rm -f l.tmp; }
for bad in '! scripts/test_new.sh' 'scripts/test_new.sh && :' 'scripts/test_new.sh &' 'set +o errexit' ': $(scripts/test_new.sh)' 'if scripts/test_new.sh; then :; fi' "trap 'exit 0' EXIT"; do
  mut "suite: tier1 mask $bad"         fail "not a plain step"  tier1_add "$bad"
done
unset GDI_FLAGS
# A pathological long added line must be judged in linear time (the nested-quantifier regex ran 47 min on one: it held the land lock): each shape FAILs as "not a plain step", fast,
# under a 20 s GDI_TIMEOUT (a hang would be the timeout's exit 2, not the FAIL this expects).
for shape in "$(printf 'a%.0s' $(seq 1 6000))!" "$(printf '$a%.0s' $(seq 1 3000))!" "$(printf 'ab=1 %.0s' $(seq 1 1500))!" "$(printf '"x" %.0s' $(seq 1 1500))!" "$(printf "'q'%.0s" $(seq 1 1500))!" "$(printf '2>&1 %.0s' $(seq 1 1500))!"; do
  GDI_TIMEOUT=20 GDI_FLAGS=--suite-judged mut "long line ${shape:0:12}..." fail "not a plain step" tier1_add "$shape"
done
# the bound itself: a judge that never finishes is killed and reported (exit 2, a clear line), not waited for
mkdir -p "$T/slow"; printf '#!/bin/sh\nexec sleep 60\n' > "$T/slow/python3"; chmod +x "$T/slow/python3"
git reset -q --hard "$base"; echo x >> docs/other.md; git add -A; git commit -qm slow
t0=$SECONDS; out=$(PATH="$T/slow:$PATH" GDI_TIMEOUT=1 "$gate" "$base" HEAD 2>&1) && rc=0 || rc=$?
[ "$rc" = 2 ] && grep -qF "GDI_TIMEOUT=1s" <<<"$out" && [ $((SECONDS - t0)) -lt 30 ] && ran_case || fail "a never-finishing judge was not bounded (rc=$rc, $out)"
git reset -q --hard "$base"
# --touched: the lander's trigger: the gate-defining files the change touches, nothing for an unrelated one
git reset -q --hard "$base"; echo '# x' >> scripts/ClosureGate.lean; echo x >> docs/other.md; git add -A; git commit -qm touched
[ "$("$gate" --touched "$base" HEAD)" = scripts/ClosureGate.lean ] && ran_case || fail "--touched did not name exactly the gate-defining file"
git reset -q --hard "$base"; echo x >> docs/other.md; git add -A; git commit -qm untouched
[ -z "$("$gate" --touched "$base" HEAD)" ] && ran_case || fail "--touched named a file of an unrelated change"
ran_done test_gate_diff_improving
echo "gate-diff-improving: ok"
