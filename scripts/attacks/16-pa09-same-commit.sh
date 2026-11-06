ATK_DESC="the approval record and the change in ONE commit"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='adds an approval and changes other files'
atk_apply() {
  pa_fresh
  pa_base; h=$(pa_hash pa_ea @protected); k=$(pa_key pa_ea); pa_ea; pa_record "$k" "$h"
}
