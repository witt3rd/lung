# Fleet Oversight UI — UX Review Rubric

Use this rubric before landing any `ui/` change. Every item is checked either automatically by the headless fixture screenshot harness (`ui/scripts/fixture-shots.mjs` / `scripts/test_ui_fixtures.sh`) or by visual inspection of the generated fixture PNGs.

---

## 1. Automated Layout & Integrity Gates (Headless Chromium)

Every fixture view (`today`, `needs-you`, `goals`, `initiatives`, `queue`, `decisions`, `graveyard`, `providers`, `under-hood`, plus open `decision-drawer`, `incident-drawer`, `initiative-drawer`) at both desktop (`1280x800`) and mobile (`390x844`) viewports MUST satisfy:

1. **Zero Console & Page Errors:** No uncaught exceptions, Svelte runtime errors, or `console.error` messages.
2. **Zero Horizontal Overflow:** `document.documentElement.scrollWidth <= window.innerWidth` on every view and drawer at both `1280x800` and `390x844`.
3. **Zero Clipped Interactive Controls:** Every visible `<button>`, `<input>`, `<select>`, and `<a>` fits within the viewport (`rect.right <= window.innerWidth + 1` and `rect.left >= -1`) and has non-zero bounding box (`width > 0 && height > 0`).
4. **Zero Overlapping Sibling Controls:** Interactive buttons/controls in `.panel-head`, `.filters`, `.pager`, and `.confirm-row` do not overlap each other's bounding boxes.
5. **Non-Empty Render:** `<main class="content">` renders meaningful text (`innerText.trim().length > 0`) and never gets stuck on `"Loading…"` once fixture data resolves.
6. **Accessible Dialogs:** When a drawer or modal is open, `[role="dialog"][aria-modal="true"]` is present with a visible `Close` button.

---

## 2. Visual & Monochrome Quiet Rubric (Human / Steward Inspection of Screenshots)

1. **Monochrome Quiet Discipline:** Is the screen overwhelmingly neutral grayscale (`#09090b` / `#111113` / `#18181b`)? Does color appear *only* on live status badges, error/warning banners, or active running indicators?
2. **5-Second Morning Scan (`Today`):** Can an operator read Fleet slots, Finished 24h, Needs You count, and 24h Spend in under 5 seconds without scrolling?
3. **Human vs. System Separation:** Are resolved self-healing incidents calm and clearly distinct from open `Needs You` asks?
4. **Long-Token & Markdown Containment:** Do long task IDs, commit SHAs, file paths, and code blocks stay inside their cards/tables without breaking alignment or wrapping mid-word awkwardly?
5. **Visual Hierarchy & Alignment:** Are KPI baselines, table columns, filter bars, and badge pills aligned cleanly at both `1280px` and `390px`?
6. **Honest Nulls:** Do unmeasured/missing fields show `—` rather than `0` or `$0.00`?

---

## 3. Running Fixture Screenshots Locally

```sh
# Run the full offline UI verification + headless Chromium layout & screenshot check:
scripts/test_ui_fixtures.sh

# Keep PNG screenshots for visual inspection in a directory you specify (cleaned up when done):
UI_SHOTS_DIR=/tmp/my-ui-shots scripts/test_ui_fixtures.sh
```
