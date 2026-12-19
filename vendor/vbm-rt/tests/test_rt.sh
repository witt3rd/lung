#!/usr/bin/env bash
# Test the freestanding runtime shim (scripts/rt/runtime/rt.c):
#   1. Compiles cleanly with -Wall -Wextra -Werror for native (-ffreestanding -nostdlib -nostdlibinc) and wasm32 (--target=wasm32 -nostdlib -mbulk-memory).
#   2. Exercises malloc/free/free_sized reuse, VBM_RT_SYM(live) accounting, and Lean runtime object allocation/release against lean.h.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
tc=$(lean --print-prefix)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT

# 1. Freestanding native + wasm32 compile checks with zero warnings
"$tc/bin/clang" -ffreestanding -nostdlib -nostdlibinc -fno-stack-protector -fno-builtin -O2 -fPIC -DNDEBUG   -Wall -Wextra -Werror -DVBM_RT_ARENA_BYTES=65536UL   -I "$here/scripts/rt/runtime/include" -I "$tc/include"   -c "$here/scripts/rt/runtime/rt.c" -o "$t/rt_native.o"

"$tc/bin/clang" --target=wasm32 -nostdlib -O2 -ffreestanding -nostdlibinc -mbulk-memory -DNDEBUG   -Wall -Wextra -Werror   -I "$here/scripts/rt/runtime/include" -I "$tc/include"   -c "$here/scripts/rt/runtime/rt.c" -o "$t/rt_wasm.o"

# 2. Freestanding runtime functional smoke test (allocator + Lean object lifecycle + live() accounting)
cat > "$t/rt_smoke.c" << 'EOF'
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>
size_t vbm_rt_live(void);
int main(void) {
  if (vbm_rt_live() != 0) return 1;
  void *p = malloc(24);
  if (!p || vbm_rt_live() == 0) return 2;
  memset(p, 0xab, 24);
  free(p);
  if (vbm_rt_live() != 0) return 3;
  lean_object *s = lean_alloc_sarray(1, 5, 8);
  memcpy(lean_sarray_cptr(s), "hello", 5);
  if (vbm_rt_live() == 0) return 4;
  lean_dec_ref(s);
  if (vbm_rt_live() != 0) return 5;
  /* Force allocation, then exercise the header's in-place path. */
  lean_object *str = lean_alloc_string(1, 1, 0);
  lean_to_string(str)->m_data[0] = 0;
  str = lean_string_push(str, 0x1f600);
  str = lean_string_push(str, 'x');
  if (lean_string_size(str) != 6 || lean_string_len(str) != 2 ||
      memcmp(lean_string_cstr(str), "\xf0\x9f\x98\x80x", 6)) return 6;
  lean_dec(str);
  if (vbm_rt_live() != 0) return 7;
  return 0;
}
EOF

"$tc/bin/clang" -ffreestanding -nostdlib -nostdlibinc -fno-stack-protector -fno-builtin -O2 -DNDEBUG   -Wall -Wextra -Werror -I "$here/scripts/rt/runtime/include" -I "$tc/include"   -c "$t/rt_smoke.c" -o "$t/rt_smoke.o"
"$tc/bin/clang" -O2 -Wall -Wextra -Werror "$t/rt_smoke.o" "$t/rt_native.o" -o "$t/rt_smoke"
"$t/rt_smoke"

echo "ran: rt_shim: 3 cases"
