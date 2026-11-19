# 0065: the console: Svelte on Cloudflare Workers, ui-sdk, and custom agent elements; read-only first

Status: accepted (2026-11-19; the owner: tee up UI work; Svelte, deployed to Cloudflare, Vercel's ui-sdk; the first thing the UI covers is Loamis building Loamis through lung and the `vbm-*` libraries, because the agent fleet is the backbone of Loamis whether it builds or runs it; custom components for the shadcn AI Elements are worth building). Builds on 0055 (the console is a client of a typed read model; interaction is items) and 0062 (core first, then the family, then the product).

## The first screen is the fleet's own view
"Loamis building Loamis" and "the fleet running Loamis" are one thing seen at two times: the same agent fleet (lung) and the same read model (`LungSpec.FleetView`: keyed sections and the typed deltas between two views). The first console is therefore not a Loamis dashboard: it is the fleet console, with Loamis as its first project. Loamis-specific content (the hard-problem ladder of the scorecard, the plan pages) arrives as DATA in sections, not as code.

## Where things live
- The app lives in `web/` of the Loamis repository (SvelteKit, Svelte 5 runes, `@sveltejs/adapter-cloudflare` for Workers, Tailwind 4, pnpm, Node 22; the gate is part of `scripts/tier1.sh`: frozen install, check, lint, jsdom tests, build, repeatable in one directory). It is born in its first consumer (decision 0062). Components general to any agent fleet carry `incubating: candidate lung-console`; when a second deployment needs them they are extracted to a public repository, as the scoreboard was.
- The read model and its projection are lung's (`LungSpec.FleetView`, `LungSpec.FleetProject`, spec first; `lung-queue fleet-view` prints it and `fleet-publish` PUTs it). The TypeScript contract is the same shapes, checked against the specification's own cases.
- The edge: a Worker ingests an authenticated snapshot, computes the deltas with `diff`, and a Durable Object fans them out over Server-Sent Events; readers are authenticated by Cloudflare Access. No lung internals, no database address, no secret in the bundle.

## ui-sdk and the agent elements
ui-sdk (Vercel, beta; `@ui-sdk/svelte` and `@ui-sdk/core`) supplies the behaviours (focus, keyboard, ARIA, popups) and ships the components an agent console needs (collapsible, accordion, timeline, tree, waterfall, meter, scroll-area, alert-dialog, command, drawer, tabs). The shadcn AI Elements exist for React only; the custom set is the SVELTE version built on ui-sdk behaviours: conversation (with a pure stick-to-bottom state machine), message, reasoning, tool call, code block; plan, task, queue, checkpoint, confirmation; terminal, test results, commit, stack trace, context meter. Agents build them following the ui-sdk skill (installed in `web/.agents/skills/ui-sdk`, verified against the copy inside the package) and the docs that ship with the packages. Tests run in jsdom, as ui-sdk documents; a real browser is never in the gate.

## Read-only first, and why
The first slices render the view and send nothing. Everything the console will DO (pause a project, change a budget, steer an item, approve) is an item sent through the one inbox to an identity, authorised by the user's token and audited (0055 consequence 5): the `Confirmation` element returns a typed decision to a callback and never performs the action. The gateway that accepts those items is a later slice (it needs the account and the tunnel to the queue, which are deployment data the owner holds).

## Money and numbers
Amounts are integer pico-dollars and exceed 2^53, so the TypeScript contract decodes them to `bigint` and formats with integer arithmetic only; a count that is not a safe integer is refused. Decoders fail closed with typed refusals; nothing is guessed or defaulted. No page size, truncation or timeout of our own: a result too big to show is an excerpt with a way to open the whole.

## Not decided here
The account, domain and Access policy (the owner's); whether `lung-console` becomes its own repository (at the second deployment); a charting library (none: sparklines are drawn by the app); the gateway for sending items.
