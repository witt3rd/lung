# Local Fleet Oversight UI

Minimal read-only Svelte 5 shell that fetches exclusively from the local gateway (`gateway/server.ts`). Never connects to Postgres directly.

## Start locally

Terminal 1 — build `lung-queue` (if not built) and start the local read-only gateway:

```sh
mise exec -- scripts/build-all.sh
LUNG_GATEWAY_PORT=8787 node --experimental-strip-types gateway/server.ts
```

Terminal 2 — install UI dependencies and start Vite:

```sh
cd ui && npm install && npm run dev
```

Or one-liner (with `lung-queue` already built):

```sh
LUNG_GATEWAY_PORT=8787 node --experimental-strip-types gateway/server.ts & (cd ui && npm run dev)
```

Set `VITE_GATEWAY_URL` to override the gateway origin (defaults to `http://127.0.0.1:8787`, or uses Vite's `/v1` proxy when empty).

## Workspace package (`@lung/ui`)

`ui/package.json` exports `@lung/ui` directly from `ui/src/lib/index.ts` so sibling Svelte 5 / Vite / SvelteKit apps can mount the Lung App Framework UI without forking:

- `@lung/ui`: `UnfoldingCanvas`, `DeliverableViewer`, `WorkerTailViewer`, `StewardDrawer`, `KpiDetailDrawer`, view & drawer components, agent elements (`Confirmation`, `ContextMeter`, `Conversation`, `Message`, `Reasoning`, `ToolCall`), `GatewayClient`, and gateway/OKR/markdown helpers
- `@lung/ui/agent-elements`: agent element primitives (`Confirmation`, `ContextMeter`, `Conversation`, `Message`, `Reasoning`, `ToolCall`)
- `@lung/ui/gateway`: `GatewayClient`, `GatewayError`, and typed view/command contracts
- `@lung/ui/styles` (or `@lung/ui/app.css`): monochrome-quiet design tokens and base styles
