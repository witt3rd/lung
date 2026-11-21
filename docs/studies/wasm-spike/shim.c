/* shim.c: the C edge of the wasm spike (scratch, trusted, decides nothing). view(inputPtr, inputLen) -> outputPtr; the output is a u32 little-endian length followed by that many bytes, valid until the next call.
   Also builds natively (hosted) as the reference binary: main reads stdin, writes the same bytes to stdout. */
#include <lean/lean.h>
lean_object *wasm_spike_view(lean_object *input);
#ifndef SPIKE_INIT
#define SPIKE_INIT initialize_WasmSpike
#endif
lean_object *SPIKE_INIT(uint8_t builtin);
static int ready_;
static lean_object *last_;
static unsigned char *out_;
static size_t out_cap_;
#ifdef __wasm__
void *malloc(size_t); void free(void *);
#define EXPORT(n) __attribute__((export_name(n)))
#else
#include <stdlib.h>
#include <stdio.h>
#define EXPORT(n)
#endif
static void init_(void) {
  lean_object *r = SPIKE_INIT(1);
  if (!lean_io_result_is_ok(r)) __builtin_trap();
  lean_dec_ref(r);
  lean_io_mark_end_initialization();
  ready_ = 1;
}
EXPORT("alloc") void *alloc(size_t n) { return malloc(n ? n : 1); }
EXPORT("dealloc") void dealloc(void *p) { free(p); }
EXPORT("view") unsigned char *view(const unsigned char *in, size_t len) {
  if (!ready_) init_();
  lean_object *a = lean_alloc_sarray(1, len, len);
  for (size_t i = 0; i < len; i++) lean_sarray_cptr(a)[i] = in[i];
  lean_object *r = wasm_spike_view(a);
  size_t n = lean_sarray_size(r);
  if (out_cap_ < n + 4) { free(out_); out_cap_ = n + 4; out_ = malloc(out_cap_); }
  out_[0] = n; out_[1] = n >> 8; out_[2] = n >> 16; out_[3] = n >> 24;
  for (size_t i = 0; i < n; i++) out_[4 + i] = lean_sarray_cptr(r)[i];
  lean_dec(r);
  return out_;
}
#ifndef __wasm__
int main(void) {
  size_t cap = 1 << 16, len = 0; unsigned char *b = malloc(cap); size_t k;
  while ((k = fread(b + len, 1, cap - len, stdin)) > 0) { len += k; if (len == cap) { cap *= 2; b = realloc(b, cap); } }
  unsigned char *o = view(b, len);
  size_t n = o[0] | o[1] << 8 | o[2] << 16 | (size_t)o[3] << 24;
  fwrite(o + 4, 1, n, stdout);
  return 0;
}
#endif
