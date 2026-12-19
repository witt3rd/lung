/* Shared freestanding runtime with the existing JSON host ABI (trust ledger T10). */
#ifdef __wasm__
#define VBM_RT_SYM(name) vbm_json_##name
#else
#define VBM_RT_SYM(name) vbm_json_rt_##name
#endif
#include "../../vbm-rt/scripts/rt/runtime/rt.c"

/* JSON-only bounded arithmetic: the printer checks tape word bounds before
 * conversion (LeanJson/PrintTape.lean). These traps are NOT general Nat support. */
lean_object *lean_big_uint64_to_nat(uint64_t n) { (void)n; TRAP(); }
lean_object *lean_nat_big_land(lean_object *a, lean_object *b) { (void)a; (void)b; TRAP(); }
lean_object *lean_nat_big_mod(lean_object *a, lean_object *b) { (void)a; (void)b; TRAP(); }
lean_object *lean_nat_big_shiftr(lean_object *a, lean_object *b) { (void)a; (void)b; TRAP(); }

uint64_t lean_uint64_once_cold(uint64_t *loc, lean_once_cell_t *tok, uint64_t (*init)(void)) {
  if (tok->state == 0) { *loc = init(); tok->state = 1; }
  return *loc;
}
