#!/usr/bin/env bash
# Usage: build_native.sh OUTDIR [--no-so]. The WASM entry sources this same closure.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
. ../vbm-rt/scripts/rt/extract.sh
compiler=clang
name=vbm_sse
exports=(vbm_sse_new vbm_sse_feed vbm_sse_free)
wasm_exports=(vbm_sse_wasm_alloc vbm_sse_wasm_dealloc vbm_sse_wasm_live)
sources() {
  local f hdr=../vbm-simd/include/vbm_simd.h
  for f in Spec Stream Fast Abi; do object ".lake/build/ir/LeanSse/$f.c" -include "$hdr"; done
  for f in Spec Lanes Shims Find; do object "../vbm-simd/.lake/build/ir/VbmSimd/$f.c" -include "$hdr"; done
  abi_object "${VBM_ABI_C:-abi/vbm_sse.c}"
  object runtime/rt.c -Wall -Wextra -Werror ${VBM_RT_C:+"-DVBM_RT_SOURCE=\"$VBM_RT_C\""}
}
if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  lake build LeanSse:static >/dev/null
  extract native "$@"
fi
