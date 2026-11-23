#!/usr/bin/env bash
# Offline test: the journal's chain head is signed (HMAC under a key in the lung home); a journal that was rewritten with a
# consistent chain, cut back, or checked with another key is refused (mock model, no network).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
bin=.lake/build/bin/lung-agent
MOCK_LOG=/dev/null mock_serve '{"replies": ["one", "two"]}'
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j" LUNG_CALLS_PER_HOUR=1000 \
  timeout 60 "$bin" "Hi." > /dev/null 2>&1 || true
[ -f "$T/j.sig" ] && [ -f "$T/home/journal.key" ] && ran_case || { echo "tier1: no signature or key was written" >&2; exit 1; }
[ "$(stat -c %a "$T/home/journal.key")" = "600" ] && ran_case || { echo "tier1: the key is not mode 0600" >&2; exit 1; }
out=$(LUNG_HOME="$T/home" "$bin" verify-journal "$T/j" 2>&1 || true)
grep -q "signature ok" <<<"$out" && ran_case || { echo "tier1: a good journal does not verify" >&2; exit 1; }
# cut back: drop the last two records, keep the signature
head -n -2 "$T/j" > "$T/cut"; cp "$T/j.sig" "$T/cut.sig"
out=$(LUNG_HOME="$T/home" "$bin" verify-journal "$T/cut" 2>&1 || true)
grep -q "cut back below its signed point" <<<"$out" && ran_case || { echo "tier1: a journal cut back was accepted" >&2; exit 1; }
# rewritten with a consistent chain (an attacker who can write the file but has no key)
python3 - "$T/j" "$T/forged" <<'PY'
import hashlib, json, sys
src, dst = sys.argv[1:3]
prev = hashlib.sha256(b"lung-journal-v1").hexdigest()
out = []
for n, line in enumerate(open(src), 1):
    d = json.loads(line); d.pop("c")
    if n == 3 and d.get("k") == "put": d["t"] = "FORGED"
    body = json.dumps(d, sort_keys=True, separators=(",", ":"))
    c = hashlib.sha256((prev + "\n" + body).encode()).hexdigest()
    d["c"] = c; prev = c
    out.append(json.dumps(d, sort_keys=True, separators=(",", ":")))
open(dst, "w").write("\n".join(out) + "\n")
PY
cp "$T/j.sig" "$T/forged.sig"
out=$(LUNG_HOME="$T/home" "$bin" verify-journal "$T/forged" 2>&1 || true)
grep -q "not the signed head" <<<"$out" && ran_case || { echo "tier1: a rewritten journal was accepted: $out" >&2; exit 1; }
# another key (a different machine, or a replaced key file)
mkdir -p "$T/other"; out=$(LUNG_HOME="$T/other" "$bin" verify-journal "$T/j" 2>&1 || true)
grep -q "mac does not match" <<<"$out" && ran_case || { echo "tier1: a journal verified under the wrong key" >&2; exit 1; }
# an unsigned journal is reported by verify-journal, refused by default on open, and accepted with --no-sig
rm "$T/j.sig"
out=$(LUNG_HOME="$T/home" "$bin" verify-journal "$T/j" 2>&1 || true)
grep -q "UNSIGNED" <<<"$out" && ran_case || { echo "tier1: an unsigned journal was not reported" >&2; exit 1; }
rc=0; LUNG_HOME="$T/home" "$bin" outcome "$T/j" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" != 0 ] && grep -q "journal has no signature" "$T/err" && ran_case || { echo "tier1: an unsigned journal was not refused by default (rc=$rc)" >&2; exit 1; }
LUNG_HOME="$T/home" "$bin" --no-sig outcome "$T/j" > "$T/out" 2> "$T/err" && ran_case || { echo "tier1: --no-sig did not allow opening an unsigned journal" >&2; exit 1; }
ran_done test_journal_sig
echo "journal signature: signed at every append; cut-back, rewritten and wrong-key journals refused; unsigned reported: ok"
