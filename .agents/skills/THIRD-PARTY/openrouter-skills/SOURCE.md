# Third-party skills vendored here: OpenRouter

Source: https://github.com/OpenRouterTeam/skills at commit `a110aad6072364da5e8017efc7a7873262164b11`. Vendored 2026-11-21 by copying the files of these directories unchanged: `../openrouter-models/`, `../openrouter-generations/`, `../openrouter-analytics/`, `../openrouter-analytics-query/`, `../openrouter-analytics-schema/`, `../openrouter-decisions/`, `../openrouter-benchmarks/` and `../openrouter-typescript-sdk/`.

## The licence position (read before publishing anything)
**The owner publishes NO licence**: none in the repository, the README, any skill's frontmatter or the plugin manifests (checked 2026-11-21). These are the vendor's own instructions for a service we pay to use, published so that agents will use it, and using them as published is their purpose. A copy committed to a PUBLIC repository is redistribution, which no licence covers. So this copy is **private use only** and is a TRACKED TEMPORARY item (`docs/temporary.md`): it is replaced by an install from the source that commits no copy, or by a licensed copy, or deleted, **before this repository is published**.

## Why these
The Decisions API guide is the vendor's own reference for the API our `vbm-decision` library specifies (`openrouter-decisions`); model choice by price, context and provider performance for the cheap-and-good policy (`openrouter-models`, `openrouter-benchmarks`); inspecting one request's cost, latency and routing, to cross-check our own priced cost (`openrouter-generations`); spend and traffic questions (`openrouter-analytics`, `-query`, `-schema`: these need a MANAGEMENT key, which agents never hold: a supervisor-side tool); and the TypeScript SDK reference (`openrouter-typescript-sdk`).

## Review (2026-11-21)
Read in full and scanned. The code is about 2,000 lines of TypeScript under `scripts/`: it contacts only `openrouter.ai`; reads only `OPENROUTER_API_KEY`, `OPENROUTER_BASE_URL` and `DECISION_MODEL`; spawns no process; evaluates no string and imports nothing dynamically; writes no file; has no install-time hook (the only dependency is the dev tool `tsx`). The two POSTs are the decisions call and the analytics query. Note that `OPENROUTER_BASE_URL` redirects the key: it must never be set from untrusted input.

**Never edit them here**: update by re-vendoring from a newer commit and say so in the change.

Deliberately NOT vendored from the same repository: the agent-building samples (`create-agent-tui`, `create-headless-agent`: large sample projects with lockfiles), the media skills (images, speech, video), `openrouter-oauth`, `openrouter-agent-migration` (it migrates code that imports a JavaScript SDK) and the `ori` evaluation skills (not relevant now).
