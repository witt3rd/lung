/* rt_extra.c: what the Lean runtime still has to supply for the Flow closure beyond vbm-json's rt.c (scratch, trusted, decides nothing): lean_apply_2 for a closure with no fixed arguments and arity 2
   (the `Nat.ble` closure of `sortNat`), `lean_string_eq_cold` (string equality, used by the view's key lookup), and the big-Nat division (not linked: traps, as rt.c does for the other bignum operations). */
#include <lean/lean.h>
#include <string.h>
lean_object *lean_apply_2(lean_object *f, lean_object *a1, lean_object *a2) {
  lean_closure_object *c = (lean_closure_object *)f;
  if (c->m_num_fixed != 0 || c->m_arity != 2) __builtin_trap();
  lean_object *(*fn)(lean_object *, lean_object *) = (lean_object *(*)(lean_object *, lean_object *))c->m_fun;
  lean_object *r = fn(a1, a2);
  lean_dec(f);
  return r;
}
bool lean_string_eq_cold(lean_object *a, lean_object *b) { return memcmp(lean_string_cstr(a), lean_string_cstr(b), lean_string_size(a)) == 0; }
lean_object *lean_nat_big_div(lean_object *a, lean_object *b) { (void)a; (void)b; __builtin_trap(); }
/* `List.reverseAux l r` (Init, l_List_reverseAux___redArg; both owned): l reversed onto r, a cell nobody else holds is reused (the same loop as rt.c's `List.reverse`). */
lean_object *l_List_reverseAux___redArg(lean_object *l, lean_object *acc) {
  while (!lean_is_scalar(l)) {
    lean_object *hd = lean_ctor_get(l, 0), *tl = lean_ctor_get(l, 1), *cell;
    if (lean_is_exclusive(l)) cell = l;
    else { lean_inc(hd); lean_inc(tl); lean_dec_ref(l); cell = lean_alloc_ctor(1, 2, 0); lean_ctor_set(cell, 0, hd); }
    lean_ctor_set(cell, 1, acc);
    acc = cell; l = tl;
  }
  return acc;
}
/* `Nat.ble` boxed (Init; the arguments are borrowed by `Nat.ble` and owned by the boxed form, which releases them). */
lean_object *l_Nat_ble___boxed(lean_object *a, lean_object *b) {
  uint8_t r = lean_nat_dec_le(a, b);
  lean_dec(b); lean_dec(a);
  return lean_box(r);
}
