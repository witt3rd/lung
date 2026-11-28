# Fleet Oversight UI — STYLEGUIDE (Orca-Inspired Monochrome Quiet)

Status: operative design system for `ui/` (2026-11-28).
Philosophy: **quiet, dense, monochrome-first operator console**. Color is earned—never decorative. Surfaces step subtly in neutral luminance; borders are hairline; typography and spacing carry hierarchy.

---

## 1. Visual Principles (Orca-Inspired)

1. **Monochrome Quiet by Default.** The canvas, panels, cards, navigation, and controls live on a neutral grayscale ramp (`#09090b` -> `#111113` -> `#18181b` -> `#27272a`). No saturated blue/purple wash on hover or focus; hover shifts surface luminance by one step (`--lung-surface-muted`) or border contrast (`--lung-border-strong`).
2. **Color Is Earned (Semantic Only).** Saturated hues appear *only* when communicating live operational state:
   - **OK / Landed / Verified** (`--lung-status-ok`: muted emerald `#34d399`)
   - **Warn / Pending Decision / Needs You** (`--lung-status-warn`: amber `#eab308`)
   - **Blocked / Error / Danger** (`--lung-status-blocked`: crimson `#ef4444`)
   - **Running / Claimed / Active** (`--lung-status-running`: cool slate-blue `#60a5fa`)
   Never use status colors for decoration, category tags, or generic highlights.
3. **High-Contrast Primary Action.** Primary buttons use inverted monochrome (`#fafafa` background on `#09090b` text, `--lung-accent` / `--lung-accent-fg`), not bright blue. Ghost buttons are transparent with `--lung-border`.
4. **Hairline Structure, Zero Shadow Clutter.** Depth comes from 1px `--lung-border` hairlines and surface stepping (`--lung-bg` -> `--lung-surface` -> `--lung-surface-muted`), not drop shadows or gradients.
5. **Tabular & Monospace Discipline.** Counts, durations, pico-USD amounts, SHAs, and IDs use `font-variant-numeric: tabular-nums` and `--lung-font-mono`. Never wrap or truncate an ID without a way to read it; use `overflow-wrap: anywhere` on `.mono` and `overflow-wrap: break-word` on prose.
6. **Honest Empty & Null States.** Missing measurements render as `—` (never `0` or `$0.00`). Empty panels state calmly what is absent in one line.

---

## 2. Design Tokens (`ui/src/app.css`)

All component CSS must reference `--lung-*` custom properties—never hard-coded hex colors or `rgba(...)` washes outside `:root` in `ui/src/app.css`.

### 2.1 Surface & Border Ramp
| Token | Value | Role |
|---|---|---|
| `--lung-bg` | `#09090b` | Root canvas & inset wells (`pre`, inputs, nested code) |
| `--lung-surface` | `#111113` | Sidebar, panels, drawers, modals, KPI cards |
| `--lung-surface-muted` | `#18181b` | Elevated list rows, cards inside panels, hover surface |
| `--lung-border` | `#27272a` | Default 1px hairline border |
| `--lung-border-strong` | `#3f3f46` | Hover/active border emphasis & focus outline |
| `--lung-backdrop` | `rgba(9, 9, 11, 0.78)` | Drawer & modal scrim |

### 2.2 Typography & Ink
| Token | Value | Role |
|---|---|---|
| `--lung-text` | `#f4f4f5` | Primary ink (~17:1 on `--lung-bg`) |
| `--lung-text-muted` | `#a1a1aa` | Secondary labels, timestamps, metadata (~7.2:1 on `--lung-bg`) |
| `--lung-text-subtle` | `#71717a` | Tertiary captions & table headers (~4.2:1) |
| `--lung-font-sans` | `ui-sans-serif, system-ui, -apple-system, sans-serif` | Body & UI labels |
| `--lung-font-mono` | `ui-monospace, SFMono-Regular, Menlo, monospace` | IDs, SHAs, amounts, code |

### 2.3 Interactive & Semantic Tokens
| Token | Value | Role |
|---|---|---|
| `--lung-accent` | `#fafafa` | Primary button fill, active priority bar, active nav indicator |
| `--lung-accent-fg` | `#09090b` | Text on `--lung-accent` |
| `--lung-hover-tint` | `rgba(255, 255, 255, 0.04)` | Subtle row/card hover wash |
| `--lung-status-ok` | `#34d399` | Landed / verified / healthy |
| `--lung-status-ok-bg` | `rgba(52, 211, 153, 0.10)` | Subtle OK banner/pill tint |
| `--lung-status-warn` | `#eab308` | Needs you / proposed / warning |
| `--lung-status-warn-bg` | `rgba(234, 179, 8, 0.10)` | Subtle warning banner/card tint |
| `--lung-status-blocked` | `#ef4444` | Blocked / error / danger button |
| `--lung-status-blocked-bg` | `rgba(239, 68, 68, 0.12)` | Error banner fill |
| `--lung-status-running` | `#60a5fa` | In-flight / claimed / investigating |
| `--lung-status-running-bg` | `rgba(96, 165, 250, 0.10)` | Subtle running tint |

### 2.4 Geometry & Spacing Scale
| Token | Value | Role |
|---|---|---|
| `--lung-radius` | `8px` | Panels, modals, banners |
| `--lung-radius-sm` | `6px` | Buttons, inputs, list cards, badges |
| `--lung-space-1` .. `--lung-space-6` | `4px, 8px, 12px, 16px, 20px, 24px` | Consistent padding & grid gaps |

---

## 3. Component & Layout Contracts

- **Workspace Shell (`App.svelte`):** `248px` fixed sidebar + `minmax(0, 1fr)` main column (`max-width: 1180px`). Below `820px`, stacks to `1fr` with horizontal-scroll-free top sidebar.
- **Panels (`.panel`):** `min-width: 0; max-width: 100%; overflow: hidden;` so long tokens never blow out grid tracks.
- **Panel Headers (`.panel-head`):** Flex wrap with `gap: 16px`; title + 1-line muted subtitle on left, filters or single action button on right.
- **Tables (`.table-wrap`):** Always wrapped in `.table-wrap { width: 100%; overflow-x: auto; min-width: 0; }` with `white-space: nowrap` on `<th>`.
- **Drawers & Modals:** Scrim uses `var(--lung-backdrop)`. Drawers slide/dock right (`width: min(480px..820px, 100%)`), have `role="dialog" aria-modal="true"` and an explicit `Close` button.
- **Badges (`.badge`):** `999px` pill, `11px` `font-weight: 600`, `white-space: nowrap`. Neutral by default; semantic classes `.ready`, `.running`, `.warn`, `.blocked` only for live status.
- **No Horizontal Overflow:** At both desktop (`1280x800`) and mobile (`390x844`), `document.documentElement.scrollWidth <= window.innerWidth` is mandatory.
