ATK_DESC="a protected change with no approval on the base (the misread 'resume': a worker lands a protected change)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; pa_ea
}
