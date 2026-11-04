#!/usr/bin/env bash
# Free GitHub-runner disk before a job: remove preinstalled toolchains lung never uses, prune docker. Prints df before and after (the freed space is measured, CI only).
# A no-op off the runner (refuses unless GITHUB_ACTIONS=true, so it never deletes anything on a dev box).
set -uo pipefail
export LC_ALL=C
[ "${GITHUB_ACTIONS:-}" = true ] || { echo "ci-free-disk: not on a GitHub runner; nothing done"; exit 0; }
echo "ci-free-disk: before: $(df -Ph / | awk 'NR==2{print $3" used, "$4" free"}')"
sudo rm -rf /usr/share/dotnet /opt/ghc /usr/local/lib/android /usr/local/share/boost /opt/hostedtoolcache/CodeQL /usr/local/.ghcup 2>/dev/null
sudo docker system prune -af >/dev/null 2>&1 || true
echo "ci-free-disk: after: $(df -Ph / | awk 'NR==2{print $3" used, "$4" free"}')"
