# Per-project provider profiles with ordered routes and fallbacks

Companion design to `docs/decisions/0072-per-project-provider-profile.md` (Addendum 2026-11-22). **Documents only**: no `spec/`, `impl/`, `pool/`, `scripts/`, profile or charter changes come with this page. Designed to be specified directly in `spec/LungSpec/`.

## Why this design exists

Today the entire fleet runs on one token-billed subscription provider and one shared quota for every class and every host (with previous provider profiles kept on the hosts). When that provider hangs (as measured: an item stalled twice after 58 good calls, `spec/LungSpec/CallProgress.lean`) or its shared quota is exhausted, every project in the fleet stalls at once.

The owner's direction (2026-11-22):
- It must NOT be the case that every host has its own provider.
- Every **project** has its own configuration: its provider(s), its models per class, its fallbacks, and its limits.
- Every number is project/operator data (no caps, limits, or defaults of our own, `docs/limits.md`).

---

## 1. The type (`ProviderProfile`)

All of it is typed data decoded from the project's charter (`docs/charters/<project>.json`, `provider` field). Nothing below names a provider, model, secret, or numeric constant in `spec/` or `impl/`.

```lean
/-- A safe identifier (letters, digits, '-', '_', '.'; no whitespace or shell metacharacters). -/
structure Ref where
  val : String
  valid : Ref.isValid val = true

/-- One configured provider backend for a project. -/
structure ProviderEntry where
  ref        : Ref                -- project-local provider reference (also links RouteEntry -> ProviderEntry)
  kind       : ProviderKind       -- wire adapter id (data; adapter descriptor supplies credential env keys)
  credential : CredentialSource   -- scope (ref) | login (ref) | broker (ref)
  allowance  : Allowance          -- 0071 record: unit, grant, period, source, overage, floor, check
  adapter    : AdapterData        -- per-provider data the adapter needs (endpoint, headers, etc.)

/-- One hop in a class's ordered route. -/
structure RouteEntry where
  providerRef : Ref               -- MUST name an entry in ProviderProfile.providers
  model       : String            -- model id for that provider
  reasoning   : Option (Level → String)  -- per-model spelling; falls back to defaults, never to host
  cache       : Option String     -- per-model cache word (e.g. "breakpoint"); falls back to defaults

/-- Ordered route per class: head is primary, tail is fallbacks in order. -/
abbrev Route := List RouteEntry   -- invariant: non-empty (length ≥ 1)

structure ProjectModels where
  fast         : Route
  everyday     : Route
  frontier     : Route
  routeDefault : ClassName        -- used when no router answers

/-- Project-owned runaway ceilings (data, never constants of ours). -/
structure ProjectLimits where
  fusePico    : Nat               -- per-run money fuse (runaway spend ceiling, docs/limits.md)
  wallSeconds : Nat               -- per-item wall budget (runaway process ceiling, docs/limits.md)
  -- Allowance grants and floors live in each ProviderEntry.allowance (0071).

structure ProviderProfile where
  providers : List ProviderEntry  -- invariant: non-empty; refs unique
  models    : ProjectModels
  defaults  : Defaults            -- project-wide fallback for reasoning/cache words when RouteEntry omits
  limits    : ProjectLimits
```

**Decode invariants (refusal at decode, never runtime guessing):**
- `providers` is non-empty and `ref` values are unique (`duplicateProviderRef(ref)`).
- Every `Route` (`fast`, `everyday`, `frontier`) is **non-empty** (`emptyRoute(class)`). The first entry is the **primary**; the rest are **fallbacks** in order.
- Every `RouteEntry.providerRef` resolves to an entry in `providers` (`unknownProviderRef(ref)`).
- Each `ProviderEntry.allowance` is well-formed per 0071 (`Allowance.WellFormed`), and `ProjectLimits` values are positive (`invalidLimit(key)`).
- A single-provider project is simply `providers.length = 1` and each class `Route` of length 1: today's 0072 behaviour is the singleton case.

---

## 2. The failover decision (`Failover.choose`)

Failover is a **total, deterministic, pure function in `spec/`**, never a counter and never a timer.

### Inputs: typed observations and allowance state

```lean
/-- Typed failure kinds already classified by the harness. -/
inductive FailureKind where
  | refused          -- connection refused / transport unreachable
  | forbidden        -- 403 / policy refusal
  | quota            -- 429 / quota exhausted at provider
  | auth             -- 401 / expired or invalid credential
  | overflow         -- context / request limit exceeded
  | stalledUnrecovered  -- CallProgress judged `stuck` AND resumed session did not recover
  | unreachableRoute -- route / model not served by this provider
  | transient        -- e.g. 5xx, reset, or CallProgress `progressing` / `unavailable`

/-- Per-provider observation state (pure data, no clock). -/
structure ProviderObs where
  lastFailure : Option FailureKind
  allowance   : AllowanceState   -- from 0071 ledger: ok | belowFloor | exhausted | periodReset
```

### Truth table and decision

```lean
inductive FailoverChoice where
  | use (entry : RouteEntry) (index : Nat)
  | exhausted (reasons : List (Ref × String))
```

For a class's ordered `route : Route` and a lookup `obs : Ref → ProviderObs`:
1. An entry `e` is **eligible** iff:
   - `obs e.providerRef |>.allowance` is **not** `belowFloor` and **not** `exhausted` (note: `periodReset` clears prior `quota` exhaustion and makes the entry eligible again), AND
   - `obs e.providerRef |>.lastFailure` is **not** a persistent failure (`refused`, `forbidden`, `quota`, `auth`, `overflow`, `stalledUnrecovered`, `unreachableRoute`).
2. **Primary-first, fail toward staying on primary**:
   - If the primary (`route[0]`) has `lastFailure = some .transient` (or `none`) and its allowance is eligible (`ok` or `periodReset`), `choose` selects the **primary** (`index = 0`). Transient observations never trigger a failover.
   - Otherwise, `choose` selects the **first eligible fallback** in `route` order.
   - If no entry in `route` is eligible, `choose` returns `exhausted` with the typed reason per entry (the item blocks cleanly with a typed reason, never loops).
3. **Recovery back to primary**:
   - Recovery is the **same pure function** `Failover.choose` evaluated over fresh observations—never a timer or a cooldown counter.
   - When a fresh observation arrives (e.g. a `periodReset` in the 0071 allowance ledger, or a real call chosen by the function when the primary's state is cleared/reset), `choose` immediately selects `route[0]` again. A probe is simply a real call selected by the function when the primary is eligible.

---

## 3. Where the switch happens, and what it costs

1. **Run boundary by default.** At claim/start (`resolve`), `Failover.choose` selects the route entry for the run from the current ledger state and latest provider observations. If the primary is healthy and above floor, the run starts on the primary.
2. **Mid-run only when the current provider cannot serve.** If a call during a run fails with a **persistent typed failure** (`refused`, `forbidden`, `quota`, `auth`, `overflow`, `stalledUnrecovered`, `unreachableRoute`) or the current provider's allowance hits `exhausted`/`belowFloor`, the orchestrator/driver re-evaluates `Failover.choose` with the new observation and switches to the next eligible fallback in the class's route.
3. **What is lost on a mid-run switch:**
   - **Prompt cache is per provider.** The first request after a mid-run switch re-sends the whole prompt prefix uncached to the new provider (paying uncached input cost on that first turn).
   - **The session continues without losing work.** The session's journal (`vbm-journal`) is provider-neutral and replays cleanly; the tool-call wire (`vbm-llm` / common wire format) is provider-neutral, so pending tool results and conversation history carry over.
4. **How cache loss is recorded:**
   - Every mid-run switch appends a typed journal record:
     ```json
     {"provider_switch": {"from": "<ref>", "to": "<ref>", "reason": "<FailureKind|allowance>", "cache_invalidated": true}}
     ```
   - Telemetry and replay read this record directly; cache loss is visible as typed data, never inferred from prose logs.

---

## 4. Allowances per provider and the shared ledger

- Each `ProviderEntry` in `ProviderProfile.providers` carries its own `Allowance` (0071: `id`, `unit`, `grant`, `period`, `source`, `overage`, `floor`, `check`).
- The fleet's spend against each allowance is accounted **once** in the shared queue-store ledger keyed by `allowance.id` (0071 section 3).
- When a call's cost is reported in the response (as measured on the token-billed subscription provider, 0071 addendum), `settle` uses the reported cost; the lagging provider counter is only a `snapshot` for `both(lower)` floor checks.
- **Proactive floor avoidance:** Because `Failover.choose` reads `AllowanceState` from the shared ledger, a provider whose `remaining - reserved < floor` (or `exhausted`) stops being chosen **before** a call is sent and rejected by the provider.

---

## 5. The host keeps only host facts

A host's `~/.lung/host.json` carries **only facts about that machine**:
- `credentials.<ref>`: whether credential `<ref>` is available on this host and how to fetch it (`scope` launcher+names, `login` store path, or `broker` endpoint+identity).
- Capacity and ceilings: `pressureCeil`, `memCeil`, `diskFloorGB`, `memFloorGB`, `claim_reserve_gb`, slice share.
- `labels`, `repos`, `repo_urls`, `queue`, `lung_bin`.

**Model and provider keys leave the host profile (expand and contract):**
- Today's host `model` and `classes` keys are read **only** for a project that has no `provider` profile (compatibility during migration).
- Once all projects served by a host have `provider` profiles in their charters, `model` and `classes` are removed from the host profile.

**When a host cannot serve a project's route:**
- If a host lacks `credentials.<ref>` (or has `bindingNotYours`, `kindMismatch`, `scopeNotMinimal`) for **all** entries of a required class's route, the host **declines the claim** with a typed reason (`noHostBinding`), leaving the item `ready` in the queue for a host that holds the required credentials.
- If a host can serve a subset of a class's route (e.g. only the fallback's credential is bound on this host), host-eligibility filters to the entries this host can bind—or, if the primary is required and unbound, declines (decided at `resolve`, never a silent downgrade without typed reason).

---

## 6. A project's own configuration in its charter (three generic examples)

Each example shows two providers (primary + fallback) with per-class ordered routes and project-owned limits. All identifiers, models, and numbers are illustrative data.

### Example A: This repository (`lung`)

```json
"provider": {
  "providers": [
    {
      "ref": "sub-primary",
      "kind": "copilot-like",
      "credential": {"source": "login", "ref": "lung-sub"},
      "allowance": {"id": "lung-sub-credits", "unit": "credits", "grant": {"entitlement": 1000000}, "period": "resetAt", "source": "both(lower)", "overage": "refused", "floor": 100000, "check": ["claim"]}
    },
    {
      "ref": "api-fallback",
      "kind": "openrouter-like",
      "credential": {"source": "scope", "ref": "lung-api-runtime"},
      "allowance": {"id": "lung-api-usd", "unit": "money(USD)", "grant": {"balance": null}, "period": "none", "source": "counted", "overage": "refused", "floor": 0, "check": ["claim"]}
    }
  ],
  "models": {
    "fast":     [{"providerRef": "sub-primary", "model": "<fast-model-a>", "reasoning": {"low": "low"}}, {"providerRef": "api-fallback", "model": "<fast-model-b>"}],
    "everyday": [{"providerRef": "sub-primary", "model": "<everyday-model-a>", "reasoning": {"low": "low", "high": "high"}}, {"providerRef": "api-fallback", "model": "<everyday-model-b>", "cache": "breakpoint"}],
    "frontier": [{"providerRef": "sub-primary", "model": "<frontier-model-a>", "reasoning": {"low": "low", "high": "high"}}, {"providerRef": "api-fallback", "model": "<frontier-model-b>", "cache": "breakpoint"}],
    "routeDefault": "everyday"
  },
  "defaults": {"reasoning": "low", "cache": null},
  "limits": {"fusePico": 5000000000000, "wallSeconds": 21600}
}
```

### Example B: A product repository (e.g. `loamis`)

```json
"provider": {
  "providers": [
    {
      "ref": "prod-primary",
      "kind": "openrouter-like",
      "credential": {"source": "scope", "ref": "product-runtime"},
      "allowance": {"id": "product-usd", "unit": "money(USD)", "grant": {"balance": 50000000000000}, "period": "none", "source": "both(lower)", "overage": "refused", "floor": 2000000000000, "check": ["claim"]}
    },
    {
      "ref": "prod-fallback",
      "kind": "direct-like",
      "credential": {"source": "broker", "ref": "product-broker"},
      "allowance": {"id": "product-fallback-usd", "unit": "money(USD)", "grant": {"entitlement": 20000000000000}, "period": "rolling", "source": "counted", "overage": "refused", "floor": 0, "check": ["claim"]}
    }
  ],
  "models": {
    "fast":     [{"providerRef": "prod-primary", "model": "<fast-a>"}, {"providerRef": "prod-fallback", "model": "<fast-b>"}],
    "everyday": [{"providerRef": "prod-primary", "model": "<everyday-a>", "cache": "breakpoint"}, {"providerRef": "prod-fallback", "model": "<everyday-b>"}],
    "frontier": [{"providerRef": "prod-primary", "model": "<frontier-a>", "reasoning": {"high": "high"}, "cache": "breakpoint"}, {"providerRef": "prod-fallback", "model": "<frontier-b>"}],
    "routeDefault": "everyday"
  },
  "defaults": {"reasoning": null, "cache": null},
  "limits": {"fusePico": 10000000000000, "wallSeconds": 21600}
}
```

### Example C: A library repository (e.g. `vbm-json`)

```json
"provider": {
  "providers": [
    {
      "ref": "lib-primary",
      "kind": "openrouter-like",
      "credential": {"source": "scope", "ref": "lib-runtime"},
      "allowance": {"id": "lib-usd", "unit": "money(USD)", "grant": {"entitlement": 10000000000000}, "period": "rolling", "source": "counted", "overage": "refused", "floor": 500000000000, "check": ["claim"]}
    },
    {
      "ref": "lib-fallback",
      "kind": "copilot-like",
      "credential": {"source": "login", "ref": "lib-sub"},
      "allowance": {"id": "lib-sub-credits", "unit": "credits", "grant": {"entitlement": 200000}, "period": "resetAt", "source": "both(lower)", "overage": "refused", "floor": 20000, "check": ["claim"]}
    }
  ],
  "models": {
    "fast":     [{"providerRef": "lib-primary", "model": "<fast-a>"}, {"providerRef": "lib-fallback", "model": "<fast-b>"}],
    "everyday": [{"providerRef": "lib-primary", "model": "<everyday-a>"}, {"providerRef": "lib-fallback", "model": "<everyday-b>"}],
    "frontier": [{"providerRef": "lib-primary", "model": "<frontier-a>"}, {"providerRef": "lib-fallback", "model": "<frontier-b>"}],
    "routeDefault": "everyday"
  },
  "defaults": {"reasoning": "low", "cache": null},
  "limits": {"fusePico": 2000000000000, "wallSeconds": 14400}
}
```

---

## 7. The interim until it is built (manual failover runbook)

**A manual switch is the last resort; the typed `Failover.choose` decision is the goal.** Until the slices below are wired, the previous host profiles are kept on the hosts (with the fallback provider's `model` and `classes` values ready). If the primary provider outages or hits quota:

1. **Confirm the outage/exhaustion** via `lung-queue blocks` / `lung-queue snapshot pool` (typed `providerStall`, `noAccess`, or quota refusal across multiple items).
2. **Roll each host's profile** using the safe procedure in `docs/fleet-operations.md` section 2 (`scripts/roll-host.sh --profile-jq '<filter>'`), swapping `model` and `classes` in `~/.lung/host.json` to the kept fallback profile (never edit `host.json` under running workers without draining or `roll-host.sh`, which preserves `host.json.prev` and waits for `pgrep -x lung-work` = 0).
3. **Verify** after `roll-host.sh` returns:
   - `systemctl --user is-active lung-pool-loop`
   - `tail -n 20 <lung-home>/loop.log` shows clean ticks with no `dispatch:` refusal.
   - `lung-queue outcomes pool` shows the next claimed item running on the fallback model and reaching an outcome.
4. **Restore primary** the same way via `roll-host.sh --profile-jq` (or restoring `host.json.prev`) once the primary provider recovers.

---

## 8. The slices, reordered for this extension

Spec first and unwired (no `impl/` imports), ~150 lines per landing, every theorem accompanied by a non-vacuity witness (`decide` / `simp`); wiring behind a default-off host flag (`provider_profiles = 1`), with an explicit exit criterion; then per-project migration.

1. **`spec/LungSpec/ProviderProfile.lean` (types + decoder)**
   - `Ref`, `ProviderEntry`, `RouteEntry`, `Route`, `ProjectModels`, `ProjectLimits`, `ProviderProfile`, JSON decoder, `WellFormed`, `Fleet.wellFormed`.
   - Theorems: `empty_route_refused`, `unknown_provider_ref_refused`, `duplicate_provider_ref_refused`, `decode_requires_credential`, `allowance_one_per_credential`, with non-vacuity witnesses (single-provider and multi-provider profiles decode; empty route refused).
   - *Deletes:* nothing (new unwired spec).
2. **`spec/LungSpec/ProviderFailover.lean` (failover decision + proofs)**
   - `FailureKind`, `ProviderObs`, `FailoverChoice`, `Failover.choose`.
   - Theorems (each with a non-vacuity witness):
     - `choose_never_below_floor`: `choose` never selects an entry whose allowance is `belowFloor` or `exhausted`.
     - `choose_stays_primary_transient`: for a `transient` observation on the primary (with eligible allowance), `choose` selects the primary (`index = 0`).
     - `choose_deterministic_total`: `choose` is a total, deterministic function of `route` and `obs` (no clock, no counter).
     - `choose_single_provider_eq`: for a singleton route `[e]`, `choose` either selects `e` or returns `exhausted` (behaves as today's single-provider path).
     - `choose_recovery_on_reset`: a `periodReset` observation restores eligibility of the primary.
   - *Deletes:* nothing (new unwired spec).
3. **`spec/LungSpec/HostCredentials.lean`, `ProviderResolve.lean`, `ProviderLaunch.lean`, `ProviderEnv.lean`, `ScopeMinimal.lean`**
   - Updated from 0072 section 7 to resolve a `Route` via `Failover.choose` against `HostFacts.credentials`, keeping isolation theorems I1–I8 and `profile_absent_unchanged` / `legacy_tail_eq`.
   - *Deletes:* nothing yet (unwired).
4. **Readers (`Charter.lean` + `HostProfile` readers)**
   - `Charter` decodes `provider : Option (Except Refusal ProviderProfile)` (never breaks `fleet-view` on a malformed block).
   - Host reader decodes `provider_profiles`, `default_launcher`, `credentials`.
   - *Deletes:* none yet (expand phase).
5. **Wiring behind `provider_profiles = 1` (default OFF)**
   - Wire `lung-dispatch tick`, `lung-work`, mid-run `Failover.choose` on persistent `FailureKind`, and the `provider_switch` journal record (`cache_invalidated: true`).
   - **Exit criterion:** `scripts/tier1.sh` green, `scripts/test_provider_isolation.sh` passes (proving per-project scope isolation, failover on persistent failure, and `provider_profiles = 0` byte-for-byte identical to today).
   - *Deletes:* `WorkLaunch.tail` constant, `LUNG_PROVIDER=openrouter` constant, and the old mock worker env test replaced by `scripts/test_provider_isolation.sh`.
6. **Migration: host model keys into project charters, one project at a time (`lung` first)**
   - Add `provider` blocks to charters one project at a time, starting with **`lung`**, enabling `provider_profiles = 1` on hosts.
   - *Deletes (contract step, after the last project migrates):* `model` and `classes` keys from host profiles (`~/.lung/host.json`), `default_launcher`, and the shared `dev_work` scope's provider keys.
