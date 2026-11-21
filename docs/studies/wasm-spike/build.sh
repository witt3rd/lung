#!/usr/bin/env bash
# build.sh OUT_DIR: the wasm spike (scratch; everything built in a temp dir that is removed). Needs `lake build` of the repository (generated C of LungSpec.Flow and of vbm-json under .lake/build/ir)
# and the toolchain's `lean`, `clang`, `ld.lld` (the Lean release tarball pinned in mise.toml ships all three; no emscripten is needed: see README).
# The native reference is compiled with the HOST_CC (default /usr/bin/clang: the toolchain's own clang ships no libc headers) and linked by the toolchain's leanc against its libleanrt, libInit, libleancpp.
# Output: OUT_DIR/view.wasm (freestanding wasm32, no imports) and OUT_DIR/view-native (the same generated C against the toolchain's real runtime).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd); out=${1:?out dir}; mkdir -p "$out"
tc=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$root/.lake/build/lib/lean:$root/vendor/vbm-json/.lake/build/lib/lean:$tc/lib/lean"
lean -R "$here" -c "$tmp/WasmSpike.c" "$here/WasmSpike.lean"
J="$root/vendor/vbm-json"; rt="$J/runtime"
srcs=("$tmp/WasmSpike.c" "$root/.lake/build/ir/LungSpec/Flow.c" "$root/.lake/build/ir/LungSpec/Pace.c" "$root/.lake/build/ir/LungSpec/SortCore.c")
for f in Value Policy Grammar Reference Print Parse Tape PrintBytes; do srcs+=("$J/.lake/build/ir/LeanJson/$f.c"); done
# The four Init modules the freestanding runtime of vbm-json does not carry (List.mergeSort, Nat.toDigits, List.getD, List.get?): the generated C of Init itself, from the toolchain's source
initsrcs=()
for m in Init/Data/List/Sort/Impl Init/Data/Repr Init/Data/List/BasicAux Init/GetElem; do
  f="$tmp/init_$(echo "$m" | tr / _).c"; lean -R "$tc/src/lean" -c "$f" "$tc/src/lean/$m.lean"; initsrcs+=("$f")
done
cf=(--target=wasm32 -nostdlib -O2 -ffreestanding -nostdlibinc -mbulk-memory -DNDEBUG -I"$rt/include" -I"$tc/include")
objs=(); i=0
for s in "${srcs[@]}" "${initsrcs[@]}" "$here/shim.c" "$here/rt_extra.c" "$rt/rt.c"; do i=$((i+1)); clang "${cf[@]}" -c "$s" -o "$tmp/$i.o"; objs+=("$tmp/$i.o"); done
ld.lld -flavor wasm --no-entry --gc-sections --export-memory -z stack-size=1048576 --max-memory=2147483648 --export=alloc --export=dealloc --export=view --strip-all -o "$out/view.wasm" "${objs[@]}"
nobjs=(); i=0
for s in "${srcs[@]}" "$here/shim.c"; do i=$((i+1)); ${HOST_CC:-/usr/bin/clang} -O2 -DNDEBUG -I"$tc/include" -c "$s" -o "$tmp/n$i.o"; nobjs+=("$tmp/n$i.o"); done
leanc -o "$out/view-native" "${nobjs[@]}"
ls -l "$out"
