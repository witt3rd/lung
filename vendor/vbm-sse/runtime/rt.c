/* Bind the common freestanding runtime to the SSE ABI. Tests substitute a
 * mutated copy of the same source, keeping these host symbols unchanged. */
#ifdef __wasm__
#define VBM_RT_SYM(name) vbm_sse_##name
#else
#define VBM_RT_SYM(name) vbm_sse_rt_##name
#endif
#ifndef VBM_RT_SOURCE
#define VBM_RT_SOURCE "../../vbm-rt/scripts/rt/runtime/rt.c"
#endif
#include VBM_RT_SOURCE
