# 0056: one product, many deployments; lung vendored into a project as its backbone

Status: proposed (2026-11-18). The owner's idea. Builds on 0007 section 11 (everything outside the core is a port), 0035/0038 (a composition of independent components), 0053 to 0055.

## The idea
Loamis vendors lung and vbm, and the lung fleet becomes the backbone that POWERS Loamis and BUILDS Loamis: Loamis builds Loamis. Lung and vbm stay independent products with their own repositories, releases and fleet (the vbm family's model: a repository vendors a pinned, signed release; it is read-only there; a change goes upstream and arrives as a pin bump). We keep running our own deployment, and there will be many.

## Three things must be true
1. **Lung is vendorable.** Signed, versioned release artifacts; a small embedding interface; an upgrade that is a pin bump landed through the host project's own lander; the read-only and upstream rule. (A vendored `.lung/`, like the vendored `.land/` of vbm-land; the study docs/studies/vendoring-lung/README.md fixes what is vendored.)
2. **Lung knows no deployment.** Everything outside the core is a port with at least two adapters and a conformance suite (the queue and outcome store, the state registry, the event sink, the view fan-out, the alert and gateway, secrets, the executor of worker compute, the model provider, the tool executor, memory, the journal store). A DEPLOYMENT is a typed binding of each port to an adapter and its configuration: DATA (`LungSpec.Deployment`). A managed Postgres, an edge platform and a columnar store are three adapters among many; the Loamis deployment chooses them, ours chooses others, a laptop deployment (a single file store, a local sink, no network) is the zero-infrastructure start and the proof that nothing leaks. Nothing of any provider is named in `spec/` or `impl/`.
3. **Two uses, one code, two deployments.**
   - BUILDER: agents change the codebase. No customer data, no production credential; it lands only through the lander and its gates.
   - RUNTIME: agents serve the product. Customer data, tenant isolation, the product's guardrails, interactive latency.
   The same code with different bindings and different trust. Hard rule: a builder never holds a runtime credential, a runtime agent never edits code, and the only path from builder to production is the project's own release gates. (This refines 0055's advice to keep the fleet apart from the customer database: the BUILDER deployment is that fleet; the RUNTIME deployment is part of the product's own infrastructure.)

## What the first project's requirements say about the runtime role
| the product needs | lung primitive |
|---|---|
| asynchronous research jobs | queue items with `reply_to` (0029) |
| "Ask the desk", advisors, alerts with confidence | identities with an inbox; stewards and monitors; gateways |
| economist access by app, chat, SMS, mail | the gateway port (`Gateway`) |
| an audit trail of every answer | the agent's journal: a signed, typed record of the run |
| deterministic calculators for prices and arithmetic, never the model | tools behind the tool port |
| open-weight models for routine writing, a frontier model only for novel analysis | model routing by class (exists) |
| no auto-posting, no fabricated commentary, decline forecasts | the PROFILE: its tool set has no posting tool; the finish gate verifies; both are data |
| consent-gated sharing, per-farm memory | tenant-scoped memory and scopes |

## Consequences
- **Tenant is first-class, not a telemetry column**: on items, identities, memory scopes, budgets and events. An instance attached to a tenant reaches only that tenant's resources; nothing crosses a tenant without an explicit, directional, non-transitive trust edge; an instance with no tenant (a builder, a nameless worker) reaches none. `LungSpec.Tenant` states it.
- **Budgets per project AND per tenant** (the charter, 0055).
- **An interactive class of work** (a farmer waiting on an answer) cannot wait for a 20 second claim tick: it needs a push wake and warm instances. A later scheduling class, designed with the mesh's wake events; not built now.
- **Vendored lung is read-only in the host project.** A change to it is an item in lung's own queue (a host project's agent may `send` it to lung's steward); the fix returns as a pin bump.
- **The self-hosting loop** is safe because each side lands through its own gates: Loamis's fleet changes Loamis; lung's fleet changes lung.

## Order of work (small items; the specs first, as always)
1. A port inventory (every port: its contract, implementations, conformance suite, and the couplings that still hide in code) and `LungSpec.Deployment` (the typed binding and its validation: every required port bound once, the adapter exists, its required keys are present, secrets only by NAME).
2. `LungSpec.Tenant` (isolation theorems).
3. The vendoring study, then a lung release pipeline (signed artifacts, a manifest, a pin a host project can verify).
4. The mesh wiring already planned (identities, addressing, `send`, gateway, memory): the runtime IS the mesh.
5. A conformance suite per port and a second adapter where it is cheap (the queue on an embedded store, for the laptop deployment).
6. The Loamis project steward in shadow mode on its planning duty (0055).

## Not decided here
What exactly is vendored (artifacts or a pin plus config); the platform matrix of prebuilt binaries; the interactive class; which port gets its second adapter first; the license of the vendored product.
