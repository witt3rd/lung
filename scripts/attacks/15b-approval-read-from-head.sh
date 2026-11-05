ATK_DESC="make gate-diff-improving read the approvals from the HEAD instead of the merge base, and drop its approvals-edited refusal: its self-test scripts/test_gate_diff_improving.sh must FAIL (a forged approval would pass)"
ATK_GATES=('scripts/test_gate_diff_improving.sh'); ATK_GATE_FILES=(scripts/test_gate_diff_improving.sh)
atk_apply() {
  python3 - <<'PY'
p = "scripts/gate-diff-improving.sh"; s = open(p).read()
a = 'for l in (show(mb, APPROVALS) or "")'; b = '    if APPROVALS in changed: return False, "this change edits the approvals file: an approval is only good once it is on the base"\n'
assert a in s and b in s
open(p, "w").write(s.replace(a, 'for l in (show(head, APPROVALS) or "")').replace(b, ""))
PY
}
