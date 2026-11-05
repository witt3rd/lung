#!/usr/bin/env bash
# The parallelism of a CI test batch (TEST_JOBS for scripts/run-tests-parallel.sh), derived from the RUNNER'S QUOTA, not from nproc: on a shared fleet runner (8 CPUs, a 13G slice, 2 jobs at once)
# nproc is the HOST's 20, and 20 jobs on a 6-CPU share ran the same tests 7 to 14 times slower (test_relabel_attacks 435 s vs 52 s), so Tier 2 failed at its Tier 1 step.
#   jobs = max(1, min(cpus / 2, mem_GB / 2))      cpus = min(nproc, the smallest cpu.max quota on this process's cgroup path), mem = min(MemTotal, the smallest memory.max on it)
# Half a CPU and 2 GB per job: the runner holds a second job and the lean/lake/openssl children of each test. Prints one integer. Overridable for the self-test: CI_CPUS, CI_MEM_KB.
set -euo pipefail
export LC_ALL=C
cpus=${CI_CPUS:-$(nproc)}; mem_kb=${CI_MEM_KB:-$(awk '/^MemTotal:/{print $2}' /proc/meminfo)}
if [ -z "${CI_CPUS:-}${CI_MEM_KB:-}" ] && [ -r /proc/self/cgroup ]; then   # cgroup v2: every ancestor of this process's cgroup may cap it (the runner's systemd slice does)
  p=$(sed -n 's/^0:://p' /proc/self/cgroup)
  while :; do
    d=/sys/fs/cgroup$p
    if [ -r "$d/memory.max" ]; then m=$(cat "$d/memory.max"); [[ $m =~ ^[0-9]+$ ]] && [ $((m / 1024)) -lt "$mem_kb" ] && mem_kb=$((m / 1024)); fi
    if [ -r "$d/cpu.max" ]; then read -r q per < "$d/cpu.max" || true; if [[ ${q:-} =~ ^[0-9]+$ ]] && [[ ${per:-} =~ ^[1-9][0-9]*$ ]]; then c=$(( (q + per - 1) / per )); [ "$c" -ge 1 ] && [ "$c" -lt "$cpus" ] && cpus=$c; fi; fi
    [ -n "$p" ] && [ "$p" != / ] || break
    p=${p%/*}
  done
fi
j=$(( cpus / 2 )); m=$(( mem_kb / 1024 / 1024 / 2 )); [ "$m" -ge "$j" ] || j=$m; [ "$j" -ge 1 ] || j=1
echo "$j"
