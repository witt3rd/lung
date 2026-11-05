#!/usr/bin/env bash
# Tier 1: scripts/ci-test-jobs.sh derives the CI test parallelism from the runner's quota: min(cpus/2, memGB/2), at least 1 (the fleet runner: 13G slice => 6, not nproc's 20),
# and the tier2 job of .github/workflows/ci.yml passes it to the batch as TEST_JOBS.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
fail() { echo "tier1: ci-test-jobs: $*" >&2; exit 1; }
j() { CI_CPUS=$1 CI_MEM_KB=$(( $2 * 1024 * 1024 )) scripts/ci-test-jobs.sh; }
[ "$(j 20 13)" = 6 ] && ran_case || fail "20 cpus / 13G did not give 6 (the memory slice caps it): $(j 20 13)"
[ "$(j 8 62)" = 4 ] && ran_case || fail "8 cpus / 62G did not give 4: $(j 8 62)"
[ "$(j 20 62)" = 10 ] && ran_case || fail "20 cpus / 62G did not give 10"
[ "$(j 1 1)" = 1 ] && [ "$(j 2 0)" = 1 ] && ran_case || fail "the floor is 1"
n=$(scripts/ci-test-jobs.sh); [[ $n =~ ^[1-9][0-9]*$ ]] && [ "$n" -le "$(nproc)" ] && ran_case || fail "the live value is not an integer within nproc: $n"
grep -qE 'scripts/ci-test-jobs.sh' .github/workflows/ci.yml && ran_case || fail "ci.yml does not use scripts/ci-test-jobs.sh"
ran_done test_ci_test_jobs
echo "ci-test-jobs: ok"
