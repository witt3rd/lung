# Source: github-com-cloudflare-skills
url: https://github.com/cloudflare/skills
commit: 5108325ecceabc899c761e07aa617b09c02445ee
license: Apache-2.0
root: skills

## Taken
- cloudflare: product selection for compute, storage, queues and secrets
- workers-best-practices: the credential broker and ingest Workers
- durable-objects: coordination state
- wrangler: deploys and config
- workers-development: Workers development
- cloudflare-app-bootstrap: new app scaffolding
- frameworks-on-cloudflare: the SvelteKit console on Workers
- sandbox-stable: worker sandboxes
- sandbox-next: worker sandboxes, next generation
- k2: durable logs, an evidence-port candidate
- agents-sdk: agent runtime on Workers, to weigh against our own

## Not taken
- basin: analytics pipelines: a telemetry alternative to evaluate later
- cf-cli: installs a beta CLI as an unpinned global npm package: our tooling rule forbids it
- cloudflare-email-service: not relevant now
- cloudflare-one: Zero Trust: not relevant now
- cloudflare-one-migrations: Zero Trust: not relevant now
- gateway-workers: not relevant now
- nextjs-on-cloudflare: we use SvelteKit
- sandbox-migrate-to-next: not relevant now
- turnstile-spin: code files, not needed
- web-perf: not relevant now
- workers-profiling: not relevant now
