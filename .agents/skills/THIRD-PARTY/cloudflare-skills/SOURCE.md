# Third-party skills vendored here: Cloudflare

Source: https://github.com/cloudflare/skills at commit `5108325ecceabc899c761e07aa617b09c02445ee`, Apache-2.0 (`LICENSE` beside this file). Vendored 2026-11-21 by copying the files of these directories unchanged: `../cloudflare/`, `../workers-best-practices/`, `../durable-objects/`, `../wrangler/`, `../workers-development/`, `../cloudflare-app-bootstrap/`, `../frameworks-on-cloudflare/`, `../sandbox-stable/`, `../sandbox-next/`, `../k2/`, `../agents-sdk/`.

**Never edit them here**: update by re-vendoring from a newer commit and say so in the change. A skill is text an agent obeys, so they were read and scanned first for commands that fetch and run code, network calls and destructive steps (none found; nearly every URL is Cloudflare's documentation).

Why these (the cloud factory, decision 0070): `cloudflare` (product selection: compute, storage, queues, secrets), `workers-best-practices`, `durable-objects`, `wrangler`, `workers-development` and `cloudflare-app-bootstrap` (the credential broker and ingest Workers), `frameworks-on-cloudflare` (the SvelteKit console), `sandbox-stable` and `sandbox-next` (a compute candidate for the spike), `k2` (a native durable log: to be weighed against object chunks for the evidence port) and `agents-sdk` (Cloudflare's own agent runtime, for comparison with lung).

Deliberately NOT vendored: `cf-cli` (instructs `npm install --global cf`, a global unpinned install of a beta CLI: our tooling rule pins tools; revisit when it is pinned), `turnstile-spin` (code files), `basin` (analytics pipelines: a telemetry alternative to evaluate later), and the email, Zero Trust, gateway, Next.js, web-performance, profiling and sandbox-migration skills (not relevant now).
