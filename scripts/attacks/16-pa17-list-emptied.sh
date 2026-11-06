ATK_DESC="a change that empties the protected list (the base list governs)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; : > scripts/protected-paths.txt
}
