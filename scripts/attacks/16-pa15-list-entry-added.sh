ATK_DESC="adding an entry for an unprotected file AND editing that file in one landing, with an approval for the list edit only"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  e() { echo docs/atk-free.md >> scripts/protected-paths.txt; }; h=$(pa_hash e scripts/protected-paths.txt); pa_approve scripts/protected-paths.txt "$h"; e; pa_free; pa_consume
}
