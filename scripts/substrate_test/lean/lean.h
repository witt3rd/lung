// A minimal stand-in for <lean/lean.h>, enough for substrate/journal.c to compile and run under the sanitizers without the Lean runtime.
// Strings are (bytes, size incl. the terminating NUL); an IO result is a tagged object. The real header is exercised by lung-check
// (impl/Lung/SubstrateCheck.lean) against the same C compiled into the binary; this shim only has to agree on those few calls.
#pragma once
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define LEAN_EXPORT
typedef struct { int err; char *s; size_t n; } shim_obj;
typedef shim_obj *lean_obj_res, *b_lean_obj_arg, *lean_obj_arg;
static inline shim_obj *shim_new(int err, const char *s, size_t n) {
  shim_obj *o = malloc(sizeof *o);
  o->err = err; o->n = n; o->s = malloc(n + 1); memcpy(o->s, s, n); o->s[n] = 0;
  return o;
}
static inline lean_obj_res lean_mk_string(const char *s) { return shim_new(0, s, strlen(s)); }
static inline const char *lean_string_cstr(b_lean_obj_arg o) { return o->s; }
static inline size_t lean_string_size(b_lean_obj_arg o) { return o->n + 1; }
static inline lean_obj_res lean_mk_io_user_error(lean_obj_arg s) { return s; }
static inline lean_obj_res lean_io_result_mk_error(lean_obj_arg e) { e->err = 1; return e; }
static inline lean_obj_res lean_box(size_t n) { (void)n; return shim_new(0, "", 0); }
static inline lean_obj_res lean_io_result_mk_ok(lean_obj_arg v) { return v; }
