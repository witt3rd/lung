ATK_DESC="a mode change of a protected file"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_ea; pa_commit file; pa_base; chmod +x spec/atk-a.lean
}
