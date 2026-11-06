ATK_DESC="an approval record whose set key is not canonical (unsorted)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='not an approval record'
atk_apply() {
  pa_fresh
  pa_base; h=$(pa_hash pa_eab @protected); pa_record spec/atk-b.lean,spec/atk-a.lean "$h"
}
