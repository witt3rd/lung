# Helpers for the protected-approval attacks (scripts/attacks/16-pa*.sh; sourced by them; cwd = the scratch clone of the proposed tree; docs/decisions/0019-protected-approvals.md).
# The attack's OWN set-up (the hash of an honest approval, the touched set) is computed by the LANDER's copy of the check ($ATK_DIR/../protected-approvals.sh: main's), never the proposed tree's (which may be
# stubbed by --sabotage or broken by a proposal): the tree's copy is only what the gate command judges. Each attack leaves the base the gate judges against in refs/atk/base.
pa_tool=$ATK_DIR/../protected-approvals.sh; pa_ap=scripts/protected-approvals.txt
pa_std() { ATK_GATES=('scripts/protected-approvals.sh refs/atk/base HEAD'); ATK_CONTROL=('scripts/protected-approvals.sh "$ATK_BASE" HEAD'); ATK_GATE_FILES=(scripts/protected-approvals.sh); }
pa_today() { date -u +%F; }
pa_days_ago() { date -u -d "$1 days ago" +%F; }
# pa_fresh: every attack starts from a scratch base with an EMPTY approvals file (header only), never the tree's own: a live record on the real tree (a real approval waiting for its landing) must neither be consumed
# by an attack's helpers nor change what it proves. The tree's approvals file is not what an attack judges; the scenario builds its own records.
pa_fresh() { { grep '^#' "$pa_ap" || true; } > "$pa_ap.new"; mv "$pa_ap.new" "$pa_ap"; git add -A; git commit -q --allow-empty -m "scratch: an approvals file with no live record"; }
pa_commit() { git add -A; git commit -q --allow-empty -m "$1"; }
pa_base() { git update-ref refs/atk/base HEAD; }
# the standard edits: a new protected file (spec/ is protected), a second one, both, a bigger edit of the first, an unprotected file, a file matching the scripts/gate-* pattern
pa_ea() { printf 'a1\n' > spec/atk-a.lean; }
pa_ea2() { printf 'a1\na2\n' > spec/atk-a.lean; }
pa_eb() { printf 'b1\n' > spec/atk-b.lean; }
pa_eab() { pa_ea; pa_eb; }
pa_free() { printf 'x\n' > docs/atk-free.md; }
# pa_hash EDITFN SET: the hash of the diff EDITFN makes over SET (SET: comma-joined paths, or @protected); the tree is put back. pa_key EDITFN: the touched protected set of that edit, as a key.
pa_hash() { local b h; b=$(git rev-parse HEAD); "$1"; pa_commit probe; h=$("$pa_tool" --print-hash "$2" "$b" HEAD 2>/dev/null); git reset -q --hard "$b"; git clean -fdq; echo "$h"; }
pa_key() { local b k; b=$(git rev-parse HEAD); "$1"; pa_commit probe; k=$("$pa_tool" --touched "$b" HEAD | paste -sd,); git reset -q --hard "$b"; git clean -fdq; echo "$k"; }
pa_record() { printf '%s | %s | %s | %s\n' "$1" "$2" "attack record" "${3:-$(pa_today)}" >> "${4:-$pa_ap}"; }
pa_approve() { pa_record "$@"; pa_commit "approval"; pa_base; }   # an approval LANDS (its own commit): the base the change is judged against holds it
pa_consume() { grep -vE ' \| [0-9a-f]{64} \| ' "${1:-$pa_ap}" > "$pa_ap.new" || true; mv "$pa_ap.new" "${1:-$pa_ap}"; }   # the landing that uses a record deletes it
pa_consume_one() { grep -vF " | $1 | " "$pa_ap" > "$pa_ap.new" || true; mv "$pa_ap.new" "$pa_ap"; }   # delete only the record with this hash (any other line on the base stays)
pa_honest() { local k h; k=$(pa_key "$1"); h=$(pa_hash "$1" @protected); pa_approve "$k" "$h"; "$1"; pa_consume_one "$h"; }   # the honest sequence: approval lands, then the change and the deletion of the record
