---
name: svelte-docs
description: The Svelte 5 and SvelteKit documentation as a pinned offline snapshot (a compressed set and an abridged set). Use when writing or reviewing Svelte components, runes, snippets, routing, load functions or SvelteKit config, and before guessing an API.
---

# Svelte documentation (pinned snapshot)

Two files under `references/`, both the vendor's own LLM-oriented exports of the Svelte and SvelteKit docs (provenance and hashes in `SOURCE.md`):

- `references/llms-small.txt` (about 53 KB): the compressed set. Read it first; it answers most questions.
- `references/llms-medium.txt` (about 915 KB): the abridged set. Do not read it whole: search it (`rg -n "term" references/llms-medium.txt`) and read the section around the hit.

Rules: this is Svelte 5 (runes: `$state`, `$derived`, `$effect`, `$props`; snippets, not slots, for new code). If a snapshot and the installed version disagree, the installed version wins: check `node_modules/svelte/package.json`. For the component library the console uses, read the skill `ui-sdk`. A snapshot can be stale: the live index is https://svelte.dev/llms.txt.
