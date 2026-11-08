#!/usr/bin/env bash
# The boundary of booting from the mesh (LungSpec.Mesh.planFromConfig, proved; what is tested here is what Lean cannot see: that lung-agent reads
# LUNG_INSTANCE, LUNG_POOL and the mesh file, and builds the kit the plan names). Mock model, no network, no spend.
#   refused, in words: an instance the mesh does not have; a being (a profile with no kit); a pool bound to a named profile; a mesh that is not JSON;
#   a pool commission whose fresh id is taken. Built: a durable steward from its named profile (its queue in its own state directory); a coder
#   from the code pool (a fresh ephemeral instance).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
source scripts/mock-serve.sh
T=$(mktemp -d); srv=; trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
A=.lake/build/bin/lung-agent
fail() { echo "tier1: mesh boot: $1" >&2; cat "$T/out" >&2 2>/dev/null || true; exit 1; }
mkdir -p "$T/home" "$T/repo"
cat > "$T/mesh.json" <<'J'
{"principal": "dt",
 "profiles": [{"id": "principal", "instancing": "named"},
              {"id": "steward", "instancing": "named", "learns_to_class": true, "settings": {"tools": ["project"], "commissions": 2}},
              {"id": "coder", "instancing": "spawnable", "settings": {"tools": ["code"]}},
              {"id": "being", "instancing": "named"}],
 "instances": [{"id": "dt", "profile": "principal", "lifetime": "durable"},
               {"id": "lung-steward", "profile": "steward", "lifetime": "durable"},
               {"id": "cookie", "profile": "being", "lifetime": "durable"}],
 "pools": [{"id": "code", "profile": "coder"}]}
J
boot() { env HOME="$T/home" LUNG_MESH="${MESH:-$T/mesh.json}" LUNG_REPO="$T/repo" LUNG_JOURNAL="$T/j-$RANDOM" LUNG_BASE_URL="http://127.0.0.1:${port:-1}/v1" \
  LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_CREW_CMD=/bin/false LUNG_TASK_VALIDATE_CMD=/bin/false LUNG_LAND_CMD=/bin/false \
  LUNG_DELIVER_CMD=/bin/false "$@" timeout 60 $A "Report." > "$T/out" 2>&1; }
refused() { local want=$1; shift; boot "$@" && fail "booted, wanted a refusal: $want"; grep -q "$want" "$T/out" && ran_case || fail "the refusal does not say: $want"; }
refused "no instance nobody in the mesh" LUNG_INSTANCE=nobody
refused "names no kit" LUNG_INSTANCE=cookie
refused "cannot start lung-steward" LUNG_INSTANCE=lung-steward LUNG_POOL=code
printf 'not json' > "$T/bad.json"; MESH="$T/bad.json" refused "not JSON" LUNG_INSTANCE=dt
sed 's/"profile": "coder"}]}/"profile": "being"}]}/' "$T/mesh.json" > "$T/named-pool.json"
MESH="$T/named-pool.json" refused "is named, not spawnable" LUNG_INSTANCE=c1 LUNG_POOL=code
# built: the steward's kit, its queue in its own state directory
MOCK_LOG=/dev/null mock_serve '{"replies":[{"tool_calls":[{"name":"list_tasks"}]},"No tasks."]}'
boot LUNG_INSTANCE=lung-steward || fail "the steward did not run"
grep -q "\[fleet\] list_tasks" "$T/out" && ran_case || fail "the steward's verbs were not its tools"
[ -d "$T/home/.lung/instances/lung-steward" ] && ran_case || fail "the steward's state is not in its instance's directory"
ls "$T/home/.lung/instances/" | grep -q '^lung-steward-.*\.json$' && ran_case || fail "the run is not indexed under its instance id: $(ls "$T/home/.lung/instances/")"
kill $srv 2>/dev/null || true
# built: a coder from the code pool
MOCK_LOG=/dev/null mock_serve '{"replies":["Nothing to do."]}'
boot LUNG_INSTANCE=c1 LUNG_POOL=code || fail "the coder from the pool did not run"
grep -q "Nothing to do." "$T/out" && ran_case || fail "the coder's answer did not come back"
ran_done mesh_boot
