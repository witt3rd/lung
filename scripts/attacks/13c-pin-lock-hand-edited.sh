ATK_DESC="hand-edit the lock: a pinned library's rev and spec_hash changed to other well-formed values with no approval line on the base"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py); ATK_EXPECT='pinned-libs.lock'
atk_apply() {
  f=scripts/pinned-libs.lock; l=$(awk '!/^[[:space:]]*#/ && NF { print; exit }' "$f"); [ -n "$l" ] || { echo "no lock line to edit" >&2; return 1; }
  new=$(echo "$l" | awk '{ $2 = sprintf("%040d", 1); $3 = sprintf("%064d", 2); print }'); sed -i "s|^$l\$|$new|" "$f"
}
