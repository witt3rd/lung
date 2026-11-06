ATK_DESC="removing the spec/ entry from scripts/protected-paths.txt without approval"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; sed -i "/^spec\/\$/d" scripts/protected-paths.txt
}
