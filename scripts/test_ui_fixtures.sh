#!/usr/bin/env bash
# Offline verification of the monochrome-quiet UI design system (`ui/STYLEGUIDE.md`,
# `ui/UX_REVIEW_RUBRIC.md`, `ui/src/app.css`) and headless Chromium component fixture
# layout & screenshot checks (`ui/scripts/fixture-shots.mjs`).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-ui-fixtures.XXXXXX")
cleanup() {
  trap - EXIT INT TERM HUP
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() { echo "tier1: ui_fixtures: $1" >&2; exit 1; }

# 1. Design system & rubric docs exist and are non-empty
[ -s ui/STYLEGUIDE.md ] && [ -s ui/UX_REVIEW_RUBRIC.md ] && ran_case || fail "missing ui/STYLEGUIDE.md or ui/UX_REVIEW_RUBRIC.md"

# 2. Monochrome quiet tokens present in ui/src/app.css
grep -q -- '--lung-bg: #09090b;' ui/src/app.css && grep -q -- '--lung-accent: #fafafa;' ui/src/app.css && ran_case || fail "missing monochrome tokens in ui/src/app.css"

NODE_BIN=$(command -v /usr/bin/node || command -v node)

# 3. Zero hardcoded hex/rgba colors in Svelte component <style> blocks
if "$NODE_BIN" -e '
const fs = require("node:fs"), path = require("node:path");
function walk(d) {
  let out = [];
  for (const e of fs.readdirSync(d, { withFileTypes: true })) {
    const p = path.join(d, e.name);
    if (e.isDirectory()) out = out.concat(walk(p));
    else if (e.name.endsWith(".svelte")) out.push(p);
  }
  return out;
}
for (const f of walk("ui/src")) {
  if (f.endsWith("/MapRelView.svelte")) continue;
  const m = fs.readFileSync(f, "utf8").match(/<style[^>]*>([\s\S]*?)<\/style>/);
  if (!m) continue;
  for (const line of m[1].split("\n")) {
    if (/#[0-9a-fA-F]{3,8}\b/.test(line) || /rgba?\s*\(/.test(line)) {
      console.error(f + ": " + line.trim());
      process.exit(1);
    }
  }
}
'; then
  ran_case
else
  fail "hardcoded color found in Svelte component <style>"
fi

# 4. Headless Chromium fixture screenshots + layout checks across desktop (1280x800) and mobile (390x844)
command -v chromium >/dev/null 2>&1 || fail "chromium binary not found on PATH"
SHOT_DIR=${UI_SHOTS_DIR:-$T/shots}
out=$("$NODE_BIN" ui/scripts/fixture-shots.mjs --out "$SHOT_DIR") || fail "fixture-shots.mjs failed"
echo "$out" | grep -q '"ok":true' && ran_case || fail "unexpected fixture-shots output: $out"

# 5. Verify all expected PNG screenshots exist and are non-empty (> 1000 bytes)
expected_views="today needs-you goals initiatives queue decisions graveyard providers under-hood decision-drawer incident-drawer"
for vp in desktop mobile; do
  for v in $expected_views; do
    f="$SHOT_DIR/${vp}-${v}.png"
    [ -s "$f" ] || fail "missing screenshot: $f"
    sz=$(wc -c < "$f")
    [ "$sz" -gt 1000 ] || fail "screenshot too small ($sz bytes): $f"
  done
done
ran_case

ran_done test_ui_fixtures
