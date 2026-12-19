# Source from the consumer root. Supply name, exports[], and a sources function
# calling object FILE [FLAGS...]. Lake owns C generation; no hosted archive enters here.
set -euo pipefail
rt_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
object() {
  local src=$1 dst="$tmp/${#objs[@]}.o"; shift
  "${compiler}" "${cf[@]}" "$@" -c "$src" -o "$dst"
  objs+=("$dst")
}

extract() (
  target=$1; out=${2:?output required}; shift 2
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  tc=$(lean --print-prefix)
  compiler=${compiler:-clang}
  objs=(); arch=(); extra=(); link=()
  cf=(-std=c23 -ffreestanding -nostdlib -nostdlibinc -O2 -DNDEBUG -I"$rt_dir/runtime/include" -I"$tc/include")
  case $target in
    native)
      mkdir -p "$out"
      # Avoid out-of-line atomics requiring compiler-rt on aarch64.
      [ "$(uname -m)" != aarch64 ] || arch=(-mno-outline-atomics)
      cf+=("${arch[@]}" -fno-stack-protector -fno-builtin -ffunction-sections -fdata-sections -fPIC)
      extra=(${VBM_EXTRA_C:-});;
    wasm) cf+=(--target=wasm32 -mbulk-memory); extra=("$@");;
    *) echo "unknown extraction target: $target" >&2; exit 2;;
  esac
  sources
  for x in "${extra[@]}"; do object "$x"; done
  if [ "$target" = wasm ]; then
    for k in "${exports[@]}" "${wasm_exports[@]}"; do link+=(--export="$k"); done
    ld.lld -flavor wasm -error-limit=0 --no-entry --gc-sections --export-memory -z stack-size=1048576 --max-memory=2147483648 \
      "${link[@]}" ${VBM_LD_EXTRA:-} -o "$out" "${objs[@]}"
    echo "build_wasm: $out $(stat -c %s "$out") bytes"
    exit 0
  fi
  keep=("${exports[@]}" ${VBM_KEEP:-})
  for k in "${keep[@]}"; do link+=(--undefined="$k"); done
  ld.lld -r --gc-sections "${link[@]}" -o "$tmp/all.o" "${objs[@]}"
  printf '%s\n' "${keep[@]}" > "$tmp/keep.txt"
  obj="$out/$name.o"; lib="$out/lib$name"
  objcopy --keep-global-symbols="$tmp/keep.txt" "$tmp/all.o" "$obj"
  und=$(nm -u "$obj")
  if [ -n "$und" ]; then echo "build_native: undefined symbols (a libc leak): $und" >&2; exit 1; fi
  nm -g --defined-only -j "$obj" > "$tmp/defined"
  for k in "${keep[@]}"; do grep -Fxq -- "$k" "$tmp/defined" || { echo "missing export $k" >&2; exit 1; }; done
  rm -f "$lib.a"; llvm-ar rcs "$lib.a" "$obj"
  if [ "${1:-}" != --no-so ]; then
    ld.lld -shared -z noexecstack --gc-sections --no-undefined -o "$lib.so" "$obj"
    und=$(nm -D -u "$lib.so")
    if [ -n "$und" ]; then echo "build_native: $lib.so imports symbols: $und" >&2; exit 1; fi
    echo "build_native: lib$name.so $(stat -c %s "$lib.so") bytes"
  fi
  echo "build_native: $out: lib$name.a $(stat -c %s "$lib.a") bytes, $name.o $(stat -c %s "$obj") bytes, nm -u: none"
)

# Shims see only their ABI and Lean headers in the native build, not libc.
abi_object() {
  if [ "$target" = native ]; then
    local -a cf=(-std=c23 "${arch[@]}" -ffreestanding -nostdlib -nostdinc -ffunction-sections -fdata-sections -O2 -fPIC -DNDEBUG -Iinclude -I"$tc/include")
  fi
  object "$1" -Wall -Wextra -Werror
}
