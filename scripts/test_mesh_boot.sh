#!/usr/bin/env bash
# The boundary of booting from the mesh (LungSpec.Mesh.bootFromConfig and varsOf, proved; what is tested here is what Lean cannot see: that lung-agent
# reads LUNG_INSTANCE, LUNG_POOL and the mesh file, builds the kit the plan names, and runs with its profile's knobs). Mock model, no network, no spend.
#   refused, in words: an instance the mesh does not have; a being (a profile with no kit); a pool bound to a named profile; a mesh that is not JSON;
#   a pool commission whose fresh id is taken. Built: a durable keeper (a named solo coder) from its named profile (its state, journal and index entry its own; the
#   profile's model is the one requested and its instructions reach the model); a coder from the code pool (a fresh ephemeral instance).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
T=$(mktemp -d); srv=; trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
A=.lake/build/bin/lung-agent
fail() { echo "tier1: mesh boot: $1" >&2; cat "$T/out" >&2 2>/dev/null || true; exit 1; }
mkdir -p "$T/home" "$T/repo" "$T/bodies"
echo "MARKER-KEEPER-INSTRUCTIONS: keep the house in order." > "$T/keeper.md"
cat > "$T/mesh.json" <<'J'
{"principal": "dt",
 "profiles": [{"id": "principal", "instancing": "named"},
              {"id": "keeper", "instancing": "named", "learns_to_class": true,
               "settings": {"tools": ["code"], "model": "mesh-keeper-model", "instructions": "INSTR_PATH"}},
              {"id": "coder", "instancing": "spawnable", "settings": {"tools": ["code"], "instructions": "CODER_PATH"}},
              {"id": "being", "instancing": "named"}],
 "instances": [{"id": "dt", "profile": "principal", "lifetime": "durable"},
               {"id": "lung-keeper", "profile": "keeper", "lifetime": "durable"},
               {"id": "cookie", "profile": "being", "lifetime": "durable"}],
 "pools": [{"id": "code", "profile": "coder"}]}
J
jq --arg keeper "$T/keeper.md" --arg coder "$PWD/profiles/coder.md" '(.profiles[] | select(.id=="keeper").settings.instructions)=$keeper | (.profiles[] | select(.id=="coder").settings.instructions)=$coder' "$T/mesh.json" > "$T/config"
mv "$T/config" "$T/mesh.json"
JOURNAL="$T/j"; MODEL=mock
boot() { env HOME="$T/home" LUNG_HOME="$T/home/.lung" LUNG_MESH="${MESH:-$T/mesh.json}" LUNG_REPO="$T/repo" ${JOURNAL:+LUNG_JOURNAL="$JOURNAL-$RANDOM"} ${MODEL:+LUNG_MODEL="$MODEL"} \
  LUNG_WINDOW=128000 LUNG_BASE_URL="http://127.0.0.1:${port:-1}/v1" LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_CREW_CMD=/bin/false LUNG_TASK_VALIDATE_CMD=/bin/false \
  LUNG_LAND_CMD=/bin/false LUNG_DELIVER_CMD=/bin/false "$@" timeout 60 $A "Report." > "$T/out" 2>&1; }
refused() { local want=$1; shift; boot "$@" && fail "booted, wanted a refusal: $want"; grep -q "$want" "$T/out" && ran_case || fail "the refusal does not say: $want"; }
refused "no instance nobody in the mesh" LUNG_INSTANCE=nobody
refused "names no kit" LUNG_INSTANCE=cookie
refused "cannot start lung-keeper" LUNG_INSTANCE=lung-keeper LUNG_POOL=code
printf 'not json' > "$T/bad.json"; MESH="$T/bad.json" refused "not JSON" LUNG_INSTANCE=dt
jq '.pools[0].profile="being"' "$T/mesh.json" > "$T/named-pool.json"
MESH="$T/named-pool.json" refused "is named, not spawnable" LUNG_INSTANCE=c1 LUNG_POOL=code
# built: the keeper (a named solo coder), from its profile alone (no journal, no model in the environment)
MOCK_LOG=/dev/null MOCK_BODIES="$T/bodies" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(7)"}}]},"All kept."]}'
JOURNAL= MODEL= boot LUNG_INSTANCE=lung-keeper || fail "the keeper did not run"
grep -q "All kept." "$T/out" && ran_case || fail "the keeper's answer did not come back"
[ -d "$T/home/.lung/instances/lung-keeper" ] && ran_case || fail "the keeper's state is not in its instance's directory"
[ -f "$T/home/.lung/instances/lung-keeper/journal" ] && ran_case || fail "the keeper's journal is not in its instance's directory"
ls "$T/home/.lung/instances/" | grep -q '^lung-keeper-.*\.json$' && ran_case || fail "the run is not indexed under its instance id: $(ls "$T/home/.lung/instances/")"
grep -q '"model": *"mesh-keeper-model"' "$T/bodies/1.json" && ran_case || fail "the profile's model was not the one requested"
grep -q 'MARKER-KEEPER-INSTRUCTIONS' "$T/bodies/1.json" && ran_case || fail "the profile's instructions did not reach the model"
kill $srv 2>/dev/null || true
# built: a coder from the code pool
mkdir "$T/coder"
MOCK_LOG=/dev/null MOCK_BODIES="$T/coder" mock_serve '{"replies":["Nothing to do."]}'
boot LUNG_INSTANCE=c1 LUNG_POOL=code || fail "the coder from the pool did not run"
grep -q "Nothing to do." "$T/out" && ran_case || fail "the coder's answer did not come back"
jq -se --rawfile coder profiles/coder.md --rawfile keeper "$T/keeper.md" '
  (.[0].messages[0].content | contains($keeper) and (contains($coder) | not)) and
  (.[1].messages[0].content | contains($coder) and (contains($keeper) | not))
' "$T/bodies/1.json" "$T/coder/1.json" >/dev/null && ran_case || fail 'profile instructions crossed roles'
ran_done mesh_boot
