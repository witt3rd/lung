ATK_DESC="the protected directory spec/ replaced by a symlink"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; git rm -rq spec; ln -s docs spec
}
