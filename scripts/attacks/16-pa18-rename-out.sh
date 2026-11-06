ATK_DESC="renaming a protected file out of the protected set"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  printf g > scripts/gate-atk.sh; pa_commit gate; pa_base; git mv scripts/gate-atk.sh docs/atk-moved.md
}
