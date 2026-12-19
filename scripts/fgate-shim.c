/* Counting allocator shim for scripts/fgate.sh (test-only: linked into lung-footprint by lakefile.lean and, by scripts/fgate.sh, into a scratch
   copy of lung-agent; never into a shipped binary). Lean's small objects go through lean_alloc_small_object_core and large ones through mi_malloc;
   the link wraps both (and mi_free), so every Lean allocation is counted once with its usable size. Counters are per-thread-agnostic (atomic).
     FGATE_OUT=path   (lung-agent copy) write "allocs=N bytes=N live=N" to path at exit.                                                          */
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <lean/lean.h>
extern void *__real_lean_alloc_small_object_core(unsigned);
extern void *__real_mi_malloc(size_t);
extern void __real_mi_free(void *);
extern size_t mi_usable_size(const void *);
static _Atomic uint64_t n_alloc, b_alloc, b_free;
void *__wrap_lean_alloc_small_object_core(unsigned sz) {
  void *p = __real_lean_alloc_small_object_core(sz);
  atomic_fetch_add_explicit(&n_alloc, 1, memory_order_relaxed);
  atomic_fetch_add_explicit(&b_alloc, mi_usable_size(p), memory_order_relaxed);
  return p;
}
void *__wrap_mi_malloc(size_t sz) {
  void *p = __real_mi_malloc(sz);
  atomic_fetch_add_explicit(&n_alloc, 1, memory_order_relaxed);
  atomic_fetch_add_explicit(&b_alloc, mi_usable_size(p), memory_order_relaxed);
  return p;
}
void __wrap_mi_free(void *p) {
  if (p) atomic_fetch_add_explicit(&b_free, mi_usable_size(p), memory_order_relaxed);
  __real_mi_free(p);
}
/* fp_stat 0 = allocations so far, 1 = bytes allocated so far, 2 = live bytes (allocated - freed). */
LEAN_EXPORT lean_obj_res fp_stat(uint32_t w, lean_obj_arg world) {
  (void)world;
  uint64_t a = atomic_load(&b_alloc), f = atomic_load(&b_free);
  uint64_t v = w == 0 ? atomic_load(&n_alloc) : w == 1 ? a : a - f;
  return lean_io_result_mk_ok(lean_uint64_to_nat(v));
}
/* Two opaque, effectful identities. The compiler cannot see through them, so a value passed to fp_touch is computed before the call and a
   number read from fp_zero is a runtime value: pure work cannot be floated past a counter read, or optimised away as dead. */
LEAN_EXPORT lean_obj_res fp_touch(b_lean_obj_arg v, lean_obj_arg world) {
  (void)v; (void)world;
  return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_obj_res fp_zero(lean_obj_arg world) {
  (void)world;
  return lean_io_result_mk_ok(lean_box(0));
}
__attribute__((destructor)) static void fgate_dump(void) {
  const char *path = getenv("FGATE_OUT");
  if (!path) return;
  FILE *f = fopen(path, "w");
  if (!f) return;
  fprintf(f, "allocs=%llu bytes=%llu live=%llu\n", (unsigned long long)atomic_load(&n_alloc), (unsigned long long)atomic_load(&b_alloc),
          (unsigned long long)(atomic_load(&b_alloc) - atomic_load(&b_free)));
  fclose(f);
}

/* The instrumented agent bypasses exit handlers. Emit its counters explicitly. */
void __wrap__Exit(int code) {
  fgate_dump();
  _exit(code);
}
