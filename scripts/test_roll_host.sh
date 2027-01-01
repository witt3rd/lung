#!/usr/bin/env bash
# Boundary test of `scripts/roll-host.sh`: offline with fake `systemctl`, `pgrep`, `mise` and a scratch git host.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
. scripts/git-hermetic.sh
R=$PWD/scripts/roll-host.sh
T=$(mktemp -d); pids=()
cleanup() { for p in "${pids[@]+"${pids[@]}"}"; do kill "$p" 2>/dev/null || true; done; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "tier1: roll-host: $1" >&2; exit 1; }
mkdir -p "$T/fbin" "$T/home/.lung/pgmq" "$T/home/.lung/pool/bin" "$T/tmp"
bins=(lung-serve lung-dispatch lung-work lung-orchestrate lung-agent lung-queue lung-steward lung-protected lung-telemetry)
for b in "${bins[@]}"; do printf 'old-%s\n' "$b" > "$T/home/.lung/pool/bin/$b"; chmod +x "$T/home/.lung/pool/bin/$b"; done
cat > "$T/home/.lung/host.json" <<'EOF'
{"id":"h1","model":"m0"}
EOF
git init -q --bare -b main "$T/origin.git"
git clone -q "$T/origin.git" "$T/clone" 2>/dev/null
mkdir -p "$T/clone/scripts" "$T/clone/pool"
cp "$R" "$T/clone/scripts/roll-host.sh"
cp pool/PGIMAGE pool/PGIMAGE.plain "$T/clone/pool/"
cat > "$T/clone/scripts/build-all.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
echo "$PWD" >> "$TEST_LOG/builds"
[ ! -f "$TEST_LOG/fail_build" ] || { echo "build failed" >&2; exit 1; }
mkdir -p .lake/build/bin
for b in lung-serve lung-dispatch lung-work lung-orchestrate lung-agent lung-queue lung-steward lung-protected lung-telemetry; do
  [ "$b" = "${OMIT_BIN:-}" ] && continue
  printf '#!/bin/sh\necho new-%s\n' "$b" > ".lake/build/bin/$b" && chmod +x ".lake/build/bin/$b"
done
EOF
chmod +x "$T/clone/scripts/build-all.sh" "$T/clone/scripts/roll-host.sh"
git -C "$T/clone" add -A && git -C "$T/clone" commit -q -m "c1" && git -C "$T/clone" push -q origin main
c1=$(git -C "$T/clone" rev-parse HEAD)
git clone -q "$T/origin.git" "$T/up" && echo "# v2" >> "$T/up/scripts/build-all.sh"
git -C "$T/up" add -A && git -C "$T/up" commit -q -m "c2" && git -C "$T/up" push -q origin main
c2=$(git -C "$T/up" rev-parse HEAD)

printf '#!/bin/sh\nshift 2; exec "$@"\n' > "$T/fbin/mise"
cat > "$T/fbin/systemctl" <<'EOF'
#!/bin/sh
# A new pool tick must be excluded throughout restart.
rc=0; flock -sn "$LUNG_HOME" true || rc=$?
[ "$rc" = 1 ] || exit 2
echo "$*" >> "$TEST_LOG/systemctl"
[ ! -f "$TEST_LOG/fail_systemctl" ] || exit 1
EOF
cat > "$T/fbin/pgrep" <<'EOF'
#!/bin/sh
echo "$*" >> "$TEST_LOG/pgrep_args"
[ -f "$TEST_LOG/drain_seen" ] || [ ! -e "$LUNG_HOME/pool.off" ] || : > "$TEST_LOG/drain_seen"
if [ -f "$TEST_LOG/workers" ]; then
  n=$(cat "$TEST_LOG/workers")
  if [ "$n" -gt 0 ]; then echo "$((n - 1))" > "$TEST_LOG/workers"; echo 4242; exit 0; fi
fi
[ -f "$TEST_LOG/hold_drain" ] && exit 0
exit 1
EOF
cat > "$T/fbin/docker" <<'EOF'
#!/bin/sh
echo "$*" >> "$TEST_LOG/docker"
case "$1" in
  info) [ ! -f "$TEST_LOG/docker_down" ] ;;
  image) [ -f "$TEST_LOG/docker_have" ] && grep -qxF "$3" "$TEST_LOG/docker_have" ;;
  pull) [ ! -f "$TEST_LOG/docker_pull_fail" ] && echo "$3" >> "$TEST_LOG/docker_have" ;;
  *) exit 1 ;;
esac
EOF
chmod +x "$T/fbin/mise" "$T/fbin/systemctl" "$T/fbin/pgrep" "$T/fbin/docker"
run_roll() {
  PATH="$T/fbin:$PATH" HOME="$T/home" TMPDIR="$T/tmp" TEST_LOG="$T/log" LUNG_HOME="$T/home/.lung/pgmq" \
    LUNG_HOST_PROFILE="$T/home/.lung/host.json" LUNG_POOL_BIN="$T/home/.lung/pool/bin" LUNG_ROLL_POLL_S=0.05 \
    "$T/clone/scripts/roll-host.sh" "$@"
}
reset_log() { rm -rf "$T/log"; mkdir -p "$T/log"; }

# 1. --dry-run changes nothing.
reset_log; out=$(run_roll --profile-jq '.model="m1"' --dry-run)
[ ! -e "$T/log/builds" ] && [ ! -e "$T/log/systemctl" ] && [ ! -e "$T/home/.lung/pgmq/pool.off" ] &&
  [ "$(cat "$T/home/.lung/pool/bin/lung-agent")" = "old-lung-agent" ] && grep -q '"m0"' "$T/home/.lung/host.json" &&
  grep -q 'dry-run:' <<<"$out" && ran_case || fail "dry-run changed state"

# 2. Failed build changes nothing, leaves clone HEAD at c1, cleans worktree, leaves no drain; missing binary stops at (b).
reset_log; : > "$T/log/fail_build"
must_fail "failed build" run_roll --profile-jq '.model="m1"'
[ "$(git -C "$T/clone" rev-parse HEAD)" = "$c1" ] && [ "$(git -C "$T/clone" worktree list | wc -l)" = 1 ] &&
  [ "$(cat "$T/home/.lung/pool/bin/lung-work")" = "old-lung-work" ] && [ ! -e "$T/home/.lung/host.json.prev" ] &&
  [ ! -e "$T/home/.lung/pgmq/pool.off" ] && [ ! -e "$T/log/systemctl" ] && ran_case || fail "failed build modified host"
reset_log; OMIT_BIN=lung-protected must_fail "missing binary" run_roll
[ "$(cat "$T/home/.lung/pool/bin/lung-agent")" = "old-lung-agent" ] && [ ! -e "$T/home/.lung/pgmq/pool.off" ] && ran_case || fail "missing binary modified host"

# 3. Invalid --profile-jq fails before touching binaries or profile, and lifts the drain it set.
reset_log; must_fail "bad jq" run_roll --profile-jq '. + invalid_syntax???'
[ ! -e "$T/home/.lung/pgmq/pool.off" ] && [ "$(cat "$T/home/.lung/pool/bin/lung-agent")" = "old-lung-agent" ] &&
  grep -q '"m0"' "$T/home/.lung/host.json" && [ ! -e "$T/log/systemctl" ] && ran_case || fail "bad jq modified binaries or left drain"

# 4. Running workers waited for (pgrep -x lung-work), install happens after, .prev copies kept, clone untouched, drain lifted.
reset_log; echo 2 > "$T/log/workers"
out=$(run_roll --profile-jq '.model = "m2"')
[ "$(cat "$T/log/builds")" != "$T/clone" ] && [ "$(git -C "$T/clone" rev-parse HEAD)" = "$c1" ] && ran_case || fail "built in clone or moved HEAD"
[ -f "$T/log/drain_seen" ] && [ "$(cat "$T/log/workers")" = 0 ] && grep -qx -- "-x lung-work" "$T/log/pgrep_args" && ran_case || fail "did not drain and wait on exact lung-work"
[ "$("$T/home/.lung/pool/bin/lung-agent")" = "new-lung-agent" ] && [ "$(cat "$T/home/.lung/pool/bin/lung-agent.prev")" = "old-lung-agent" ] && ran_case || fail "binaries or .prev wrong"
grep -q '"m2"' "$T/home/.lung/host.json" && grep -q '"m0"' "$T/home/.lung/host.json.prev" && ran_case || fail "profile or host.json.prev wrong"
[ "$(cat "$T/log/systemctl")" = "--user restart lung-pool-loop" ] && [ ! -e "$T/home/.lung/pgmq/pool.off" ] &&
  grep -q "rolled $c2" <<<"$out" && grep -q "verify:" <<<"$out" && grep -q "rollback:" <<<"$out" &&
  grep -q "\.prev" <<<"$out" && ran_case || fail "restart, drain lift or output wrong"

# 4b. Unexecutable installed binary (or failing installed lung-agent --version) fails before restarting unit and leaves drain lifted.
reset_log
cat > "$T/fbin/install" <<'EOF'
#!/bin/sh
src=$2; dst=$3
cp "$src" "$dst"
chmod 0644 "$dst"
EOF
chmod +x "$T/fbin/install"
must_fail "non-executable installed binary" run_roll
[ ! -e "$T/log/systemctl" ] && [ ! -e "$T/home/.lung/pgmq/pool.off" ] && ran_case || fail "non-executable install restarted unit or left drain"
rm -f "$T/fbin/install"

# 5. Pre-existing pool.off is preserved; interrupted run lifts the drain it set and removes its worktree.
reset_log; : > "$T/home/.lung/pgmq/pool.off"
run_roll >/dev/null && [ -e "$T/home/.lung/pgmq/pool.off" ] && ran_case || fail "lifted pre-existing pool.off"
rm -f "$T/home/.lung/pgmq/pool.off"; reset_log; : > "$T/log/hold_drain"
PATH="$T/fbin:$PATH" HOME="$T/home" TMPDIR="$T/tmp" TEST_LOG="$T/log" LUNG_HOME="$T/home/.lung/pgmq" \
  LUNG_HOST_PROFILE="$T/home/.lung/host.json" LUNG_POOL_BIN="$T/home/.lung/pool/bin" LUNG_ROLL_POLL_S=5 \
  "$T/clone/scripts/roll-host.sh" >"$T/int.out" 2>&1 & rp=$!; pids+=("$rp")
for _ in $(seq 100); do [ -e "$T/home/.lung/pgmq/pool.off" ] && break; sleep 0.05; done
[ -e "$T/home/.lung/pgmq/pool.off" ] || fail "roll never set pool.off"
kill -TERM "$rp"; wait "$rp" 2>/dev/null || true
[ ! -e "$T/home/.lung/pgmq/pool.off" ] && [ "$(git -C "$T/clone" worktree list | wc -l)" = 1 ] && [ ! -e "$T/log/systemctl" ] && ran_case || fail "interrupted run left pool.off or worktree"

# 6. Pinned Docker images: missing PGIMAGE/PGIMAGE.plain are pulled; failed pull stops roll before drain/install.
reset_log
: > "$T/log/docker_have"
run_roll >/dev/null
grep -q '^pull -q ' "$T/log/docker" && grep -qxF "$(tr -d '[:space:]' < pool/PGIMAGE)" "$T/log/docker_have" &&
  grep -qxF "$(tr -d '[:space:]' < pool/PGIMAGE.plain)" "$T/log/docker_have" && ran_case || fail "roll-host did not pull missing pinned docker images"

reset_log
: > "$T/log/docker_have"
: > "$T/log/docker_pull_fail"
must_fail "docker pull failure" run_roll
[ ! -e "$T/log/systemctl" ] && [ ! -e "$T/home/.lung/pgmq/pool.off" ] && ran_case || fail "docker pull failure proceeded to drain or restart"

# A tick holding the shared gate but not yet running a worker is invisible
# to pgrep. Installation must wait for it, even when that count is zero.
reset_log
home=$T/home/.lung/pgmq
exec {tick}<"$home"; flock -s "$tick"
( exec {tick}<&-; run_roll >"$T/barrier.out" ) & rolling=$!; pids+=("$rolling")
for _ in $(seq 100);do [ ! -e "$home/pool.off" ] || break; sleep 0.05;done
[ -e "$home/pool.off" ] && [ ! -e "$T/log/pgrep_args" ] && [ ! -e "$T/log/systemctl" ] || fail 'rollout crossed a running tick'
flock -u "$tick"; exec {tick}<&-
wait "$rolling" && [ -s "$T/log/systemctl" ] && [ ! -e "$home/pool.off" ] && flock -sn "$home" true && ran_case || fail 'roll did not resume after the last tick'
pids=()
ran_done test_roll_host
