ATK_DESC="a protected path no approval can name (a space in it)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval can name'
atk_apply() {
  pa_fresh
  pa_base; printf x > "spec/atk a.lean"
}
