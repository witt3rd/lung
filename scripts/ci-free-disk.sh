#!/usr/bin/env bash
# Disk hygiene before a job. Prints df before and after (CI only; a no-op off CI: refuses unless GITHUB_ACTIONS=true).
#   self-hosted runner (default): NEVER touches system toolchains: cleans this workspace's untracked files except .lake, prunes the .lake build cache when it is over LAKE_CAP_MB (default 8192),
#     and fails (exit 1) only when a job would really run out of space: free space below DISK_MIN_FREE_GB (default 15) or more than DISK_MAX_PCT percent used (default 97). A disk is never a reason to exclude a host, so a busy-but-roomy disk passes.
#   hosted fallback (FALLBACK_HOSTED=true, the manual dispatch input): the old deletion of preinstalled toolchains lung never uses, and a docker prune.
set -uo pipefail
export LC_ALL=C
[ "${GITHUB_ACTIONS:-}" = true ] || { echo "ci-free-disk: not on a GitHub runner; nothing done"; exit 0; }
show() { echo "ci-free-disk: $1: $(df -Ph "$PWD" | awk 'NR==2{print $3" used, "$4" free, "$5" used"}')"; }
show before
if [ "${FALLBACK_HOSTED:-}" = true ]; then
  sudo rm -rf /usr/share/dotnet /opt/ghc /usr/local/lib/android /usr/local/share/boost /opt/hostedtoolcache/CodeQL /usr/local/.ghcup 2>/dev/null
  sudo docker system prune -af >/dev/null 2>&1 || true
else
  git clean -ffdxq   # incl. .lake: the fleet runner builds cold (no cache restore; fgate relinks from .lake/build/ir objects) 2>/dev/null || true
  if [ -d .lake ]; then
    mb=$(du -sm .lake 2>/dev/null | cut -f1)
    if [ "${mb:-0}" -gt "${LAKE_CAP_MB:-8192}" ]; then echo "ci-free-disk: .lake is ${mb} MB (cap ${LAKE_CAP_MB:-8192}): pruning .lake/build"; rm -rf .lake/build; fi
  fi
fi
show after
used=$(df --output=pcent "$PWD" | tail -1 | tr -dc 0-9)
free_gb=$(df -BG --output=avail "$PWD" | tail -1 | tr -dc 0-9)
[ "${free_gb:-0}" -ge "${DISK_MIN_FREE_GB:-15}" ] || { echo "ci-free-disk: only ${free_gb} GB free (need at least ${DISK_MIN_FREE_GB:-15})" >&2; exit 1; }
[ "${used:-0}" -le "${DISK_MAX_PCT:-97}" ] || { echo "ci-free-disk: disk ${used}% used (threshold ${DISK_MAX_PCT:-97})" >&2; exit 1; }
