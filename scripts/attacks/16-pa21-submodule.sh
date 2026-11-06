ATK_DESC="a submodule (gitlink) at a protected name"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; mkdir spec/atk-sub; git update-index --add --cacheinfo 160000,"$(git rev-parse HEAD)",spec/atk-sub; git commit -q -m submodule
}
