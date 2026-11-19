# 0066: the web toolchain is Rust where it can be: Oxc and tsrs, with svelte-check and template-only ESLint kept

Status: accepted (2026-11-19; the owner: "we also want to use the rust toolchain": `oxc-project/oxc` and `oxc-project/tsrs`). Builds on 0065 (the console) and 0062 (consolidation).

## What the tools are
Oxc is a collection of JavaScript and TypeScript tools in Rust: the parser, transformer and minifier (already inside Vite 8, whose bundler Rolldown is built on them), the linter `oxlint` and the formatter `oxfmt`. `tsrs` is a drop-in for the TypeScript 7 compiler and language server in Rust (a pre-release: version `7.1.0-beta.tsrs3`; no release-age policy applies); Oxlint 1.92 and later uses it as the backend of its type-aware rules.

## Measured on `web/` (87 TypeScript and 26 Svelte files, 2026-11-19)
| step | before | now |
|---|---|---|
| lint | ESLint with `recommendedTypeChecked`: 6.3 s | Oxlint type-aware (112 rules): 0.18 s |
| format check | Prettier: 1.5 s | Oxfmt: 0.8 s |
| type check, `.ts` | via `svelte-check`: 3.9 s | `tsrs --noEmit`: 0.16 s |
| whole lint step | 7.8 s | 2.0 s |
A planted offence per tool is caught by its own tool: a type error in a `.ts` file (tsrs, `TS2322`), a floating promise (Oxlint type-aware), unformatted code (Oxfmt), and `{@html}` in a component (ESLint's Svelte rule).

## What stays, and why
- **`svelte-check`** stays: it is the only type check of a `.svelte` file's script and template (and the compiler's accessibility warnings, now failing the gate with `--fail-on-warnings`). `tsrs` saw the Svelte files but did NOT catch a type error planted in one: without a content mapper a component's script is opaque to it.
- **ESLint** stays, scoped to the Svelte TEMPLATE rules only (`svelte.configs.recommended`: `no-at-html-tags` is the injection guard for a console that renders agent text). Oxlint lints only the `<script>` of a `.svelte` file.
Neither is removed until a replacement is shown to catch the same planted offence.

## Consequences
- Stricter than before at one point: Oxlint's `correctness` rules found 26 issues in agent-written tests that the old setup missed; 24 were rules about test style or false positives (a local assertion helper), configured with a stated reason in `.oxlintrc.json`; none was a defect in the product code.
- `oxfmt` formats differently from Prettier in a few places (it flagged three files Prettier accepted): one reformatting commit, no ongoing cost.
- The pre-release status of `tsrs` and pre-1.0 `oxfmt` is a supply-chain and conformance risk: exact versions are pinned in the lockfile and a bump is its own change; each is a development tool in the gate, never in the shipped bundle.

## Open (queued as experiments)
Whether `tsrs` with a Svelte content mapper (`--runExternalCode`, a mapper program such as svelte2tsx) type-checks `.svelte` scripts as `svelte-check` does: if it does and is faster, `svelte-check` can go; a render check of every route in the gate (the gallery pages once returned 500 in the dev server while the gate passed, because nothing rendered a page on the server).
