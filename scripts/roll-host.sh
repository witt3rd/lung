#!/usr/bin/env bash
# scripts/roll-host.sh [--profile-jq FILTER] [--dry-run]
# Roll this lung host in one command (docs/fleet-operations.md §2): (a) build origin/main in a throwaway worktree,
# (b) check built binaries, (c) drain and wait for lung-work processes (no timeout), (d) install atomically keeping
# NAME.prev, (e) apply --profile-jq keeping host.json.prev, (f) restart lung-pool-loop, lift drain, print verification.
export LC_ALL=C
set -euo pipefail
clone=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
lung_home=${LUNG_HOME:-$HOME/.lung/pgmq}
profile=${LUNG_HOST_PROFILE:-$HOME/.lung/host.json}
pool_bin=${LUNG_POOL_BIN:-$HOME/.lung/pool/bin}
unit=${LUNG_LOOP_UNIT:-lung-pool-loop}
bins=(lung-serve lung-dispatch lung-work lung-orchestrate lung-agent lung-queue lung-steward lung-protected lung-telemetry)
filter=; dry=0
while [ $# -gt 0 ]; do
  case $1 in
    --profile-jq) [ $# -ge 2 ] && [ -n "$2" ] || { echo "usage: roll-host.sh [--profile-jq FILTER] [--dry-run]" >&2; exit 2; }; filter=$2; shift 2;;
    --dry-run) dry=1; shift;;
    *) echo "usage: roll-host.sh [--profile-jq FILTER] [--dry-run]" >&2; exit 2;;
  esac
done
wt_dir=; set_drain=0; wait_pid=
cleanup() {
  local rc=$?
  [ -z "$wait_pid" ] || kill "$wait_pid" 2>/dev/null || true
  [ -z "$wt_dir" ] || [ ! -d "$wt_dir" ] || { git -C "$clone" worktree remove --force "$wt_dir" >/dev/null 2>&1 || rm -rf "$wt_dir"; }
  [ "$set_drain" = 0 ] || rm -f "$lung_home/pool.off"
  exit "$rc"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM HUP
if [ "$dry" = 1 ]; then
  echo "dry-run: (a) fetch origin/main in $clone, create throwaway worktree, run scripts/build-all.sh"
  echo "dry-run: (b) check binaries in .lake/build/bin: ${bins[*]}"
  echo "dry-run: (b3) verify/pull pinned Docker images from pool/PGIMAGE and pool/PGIMAGE.plain on docker hosts"
  echo "dry-run: (c) request drain with $lung_home/pool.off, wait for exclusive tick barrier and no lung-work"
  echo "dry-run: (d) install ${bins[*]} into $pool_bin atomically (keeping NAME.prev)"
  [ -n "$filter" ] && echo "dry-run: (e) apply jq ($filter) to copy of $profile, validate, keep ${profile}.prev, rename" || echo "dry-run: (e) profile $profile unchanged"
  echo "dry-run: (f) systemctl --user restart $unit, lift $lung_home/pool.off if created here, print verification"
  exit 0
fi
# (a) build origin/main in a separate throwaway worktree (never the host's working clone)
git -C "$clone" fetch -q origin main
wt_dir=$(mktemp -d "${TMPDIR:-/tmp}/lung-roll.XXXXXX"); rmdir "$wt_dir"
git -C "$clone" worktree add -q --detach "$wt_dir" origin/main
[ ! -d "$clone/.lake" ] || cp -a --reflink=auto "$clone/.lake" "$wt_dir/.lake" 2>/dev/null || true
( cd "$wt_dir" && if command -v mise >/dev/null 2>&1; then mise exec -- scripts/build-all.sh; else scripts/build-all.sh; fi )
sha=$(git -C "$wt_dir" rev-parse HEAD)
# (b) check every binary we will install exists and runs
for b in "${bins[@]}"; do [ -x "$wt_dir/.lake/build/bin/$b" ] || { echo "roll-host: missing built binary: $b" >&2; exit 1; }; done
"$wt_dir/.lake/build/bin/lung-agent" --version >/dev/null
# (b2) optional schema migration step on the designated migration runner (LUNG_ROLL_MIGRATE=1 + pgroll installed)
if [ "${LUNG_ROLL_MIGRATE:-0}" = "1" ] && command -v pgroll >/dev/null 2>&1 && [ -n "${LUNG_MIGRATE_URL:-}" ]; then
  pgroll migrate "$wt_dir/pool/migrations" --postgres-url "$LUNG_MIGRATE_URL" --schema lung --complete
fi
# (b3) verify and pull pinned Docker images from pool/PGIMAGE and pool/PGIMAGE.plain on docker hosts
if command -v docker >/dev/null 2>&1 && docker info >/dev/null 2>&1; then
  for img_file in "$wt_dir/pool/PGIMAGE" "$wt_dir/pool/PGIMAGE.plain"; do
    [ -f "$img_file" ] || continue
    img=$(tr -d '[:space:]' < "$img_file")
    [ -n "$img" ] || continue
    if ! docker image inspect "$img" >/dev/null 2>&1; then
      echo "roll-host: pulling pinned image $img"
      docker pull -q "$img" >/dev/null || { echo "roll-host: failed to pull pinned image: $img" >&2; exit 1; }
    fi
  done
elif [ -f "$profile" ] && jq -e '.labels // [] | index("docker") != null' "$profile" >/dev/null 2>&1; then
  echo "roll-host: docker daemon not reachable on docker-labeled host" >&2
  exit 1
fi
# (c) drain and wait until no lung-work process runs (exact name, no timeout); validate --profile-jq copy before mutating binaries
mkdir -p "$lung_home"
if [ ! -e "$lung_home/pool.off" ]; then touch "$lung_home/pool.off"; set_drain=1; fi
# A process count alone cannot see a tick between selection and launch.
# Wait for all shared tick holders, then exclude new ones through restart.
exec {barrier}<"$lung_home"
flock --exclusive "$barrier" & wait_pid=$!
wait "$wait_pid"; wait_pid=
while pgrep -x lung-work >/dev/null 2>&1; do
  sleep "${LUNG_ROLL_POLL_S:-20}" & wait_pid=$!; wait "$wait_pid"; wait_pid=
done
ptmp=
if [ -n "$filter" ]; then
  [ -f "$profile" ] || { echo "roll-host: missing profile: $profile" >&2; exit 1; }
  ptmp="${profile}.new.$$"
  jq "$filter" "$profile" > "$ptmp"
  jq -e 'type == "object"' "$ptmp" >/dev/null || { rm -f "$ptmp"; echo "roll-host: invalid profile JSON after jq" >&2; exit 1; }
fi
# (d) install each binary atomically, keeping the previous one as NAME.prev
mkdir -p "$pool_bin"
for b in "${bins[@]}"; do
  [ ! -e "$pool_bin/$b" ] || cp -pf "$pool_bin/$b" "$pool_bin/$b.prev"
  install -m 0755 "$wt_dir/.lake/build/bin/$b" "$pool_bin/.$b.new.$$"
  mv -f "$pool_bin/.$b.new.$$" "$pool_bin/$b"
  [ -x "$pool_bin/$b" ] || { echo "roll-host: installed binary not executable: $pool_bin/$b" >&2; exit 1; }
done
"$pool_bin/lung-agent" --version >/dev/null
# (e) keep the old profile as host.json.prev and rename the validated copy into place
if [ -n "$ptmp" ]; then cp -pf "$profile" "${profile}.prev"; mv -f "$ptmp" "$profile"; fi
# (f) restart the loop unit, lift the drain we created, print verification and rollback hint
systemctl --user restart "$unit"
if [ "$set_drain" = 1 ]; then rm -f "$lung_home/pool.off"; set_drain=0; fi
echo "rolled $sha into $pool_bin"
echo "verify: systemctl --user is-active $unit && tail -n 20 $lung_home/loop.log"
echo "rollback: touch $lung_home/pool.off && for b in ${bins[*]}; do [ -e $pool_bin/\$b.prev ] && mv -f $pool_bin/\$b.prev $pool_bin/\$b; done && systemctl --user restart $unit"
