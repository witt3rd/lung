#!/usr/bin/env bash
# Usage: build_native.sh OUTDIR [--no-so]. The WASM entry sources this same closure.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
. scripts/lib-objcache.sh
. ../vbm-rt/scripts/rt/extract.sh
compiler=cc
name=vbm_json
exports=(vbm_json_parse vbm_json_free vbm_json_print_tape vbm_json_escape_string vbm_json_bytes_free)
wasm_exports=(vbm_json_wasm_alloc vbm_json_wasm_dealloc vbm_json_wasm_live)
sources() {
  local f hdr=../vbm-simd/include/vbm_simd.h
  for f in Value Policy Grammar Reference Print Parse Struct Tape PrintBytes PrintTape; do
    object ".lake/build/ir/LeanJson/$f.c"
  done
  for f in Stage1 ParseSimd PrintSimd; do object ".lake/build/ir/LeanJsonSimd/$f.c" -include "$hdr"; done
  for f in Spec Lanes Escape PrefixXor Shims Bytes Cursor Find Inset Append Classify; do
    object "../vbm-simd/.lake/build/ir/VbmSimd/$f.c" -include "$hdr"
  done
  abi_object abi/vbm_json.c
  object "${VBM_RT_C:-runtime/rt.c}" -Wall -Wextra -Werror
}
if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  lake build LeanJson:static >/dev/null
  extract native "$@"
fi
