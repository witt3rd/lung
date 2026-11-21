# 0071: What a Copilot call costs in lung's accounting, and what the money fuse and the call breaker should mean for it

Status: proposed (2026-11-21). Documents only: no `spec/`, `impl/`, profile or script changes come with this page; the owner chooses an option and the work lands behind it in the order of "What each option would change". Builds on 0032 (money: exact accounting, allowance, fuse), 0007 (ports), 0036 (the family), and the rules of `docs/limits.md` ("No caps, no limits of our own").

## The problem

A call through the Copilot provider has no price per token. It draws on a **premium-request quota**: the plan grants an entitlement per period, each model has a **multiplier** (the provider's model catalogue lists it, per model), the quota resets on a date, and where overage is permitted the requests past the entitlement are **billed per request**. Lung's money accounting is dollars from token prices; for a Copilot model it is either loud and unusable, or silent and inert, and the one remaining protection counts calls, not quota.

### What I read in the repository (by reading the files named below; nothing was run, no live call was made)

1. **The money fuse prices a call in one of three ways, and none is a quota** (`spec/LungSpec/Spend.lean`, `callCost`): the provider's reported `usage.cost` if there is one (`LungSpec.WireReply.Reply.reportedCost`, `none` when the provider did not write one, "never zero"), else usage times the route's prices, else the error `unpriced`.
2. **A Copilot route with no prices stops on its first call.** With `LUNG_SPEND=1` and no reported cost and no prices, `callCost none _ = .error .unpriced`, the account is marked `unknown`, and `Spend.plan`/`resolve` stop the run `blocked(unpriced)` (`plan_unknown`, `resolve_unknown`; `docs/limits.md`, "Unpriceable call"). That is loud and safe, and it makes the route unusable under the orchestrator, which sets `LUNG_SPEND=1` for an orchestrated run (`LungSpec.WorkEnv`, member 6; `orchestrate_fuse_usd` is a REQUIRED profile key, `LungSpec.WorkProfile`).
3. **A Copilot route with prices of zero never trips.** `usd_per_mtok_in/_cached/_out` of `0` give `callCost = .ok 0` for every call (`(prompt - cached) * 0 + cached * 0 + completion * 0`), `spent` stays `0`, `plan` always answers `continue`, and `fuse_usd` / `orchestrate_fuse_usd` can never be reached. This is the exact thing the header of `Spend.lean` says the design exists to prevent ("a zero would hide a runaway behind exact arithmetic"), and it is the only way an operator can make a Copilot route run under the orchestrator today. Every theorem still holds (`runSpend_le`, `resolve_fuse`) and every one is about the number zero.
4. **Off the orchestrator the unit is tokens.** Without `LUNG_SPEND`, the run's budget is `LUNG_BUDGET` cost units, tokens weighted (`LungSpec.Policy.weightedCost`). One call with a huge cached prompt is many units and one request; a thousand tiny calls are almost no units and a thousand requests. `impl/Lung/Breaker.lean` says this in its own header: the budget "bounds cost in tokens, which a stream of tiny calls barely moves, and Copilot bills per request"; a recursive steward made 585+ calls in 33 minutes before the breaker existed.
5. **The call breaker counts calls in a rolling hour** (`LungSpec.Breaker`: `windowMs` one hour, `defaultCap` 300, `LUNG_CALLS_PER_HOUR`; `permit_bounded`, `reach_bounded`: at most `cap` calls in any hour, from one log file). Every call counts the same; a call to a model with multiplier 10 and one with multiplier 0 are one entry each. It counts a call when it is attempted (the line is appended before the request; `Lung.Llm.chatRaw` runs `Breaker.check` once per `chatRaw`, so the single bearer refresh after a 401 is a second request and not a second entry). Its window is an hour; the quota's period is a billing period with a reset date; no number of calls per hour is a statement about a period.
6. **Doubts about what the breaker is "machine-wide" over** (read in documents, not run): `Lung.Breaker.logPath` is `$LUNG_HOME/calls.log`, and the pool worker's environment sets `LUNG_HOME=<scratch>/home` (`LungSpec.WorkEnv`, member 1), so a pool worker may count in a log of its own; `LungSpec.Breaker`'s header says read-then-append is not atomic across processes ("the bound holds per decision, not under a race"). If so, the fleet's real bound is workers x cap per hour, not cap. This must be checked before any option below leans on the breaker (see "What I doubt").
7. **There is no reading of the account's quota anywhere.** `Lung.Copilot` is a credential store and a bearer cache (`bearer`, `save`, `load`, `requestHeaders`); `Lung.CopilotNet` mints the bearer. Nothing reads a model catalogue, a multiplier, a remaining count or a reset date.
8. **The dollar fuse is also the fleet's ceiling** (`Spend.admit`, `admit_bound`: day's spend plus the item's whole fuse within a daily ceiling, read from outcome costs in picodollars). For Copilot it is `0 + fuse <= daily`: it admits everything.

### What the brief states and I did not verify (the facts the options rest on)

- A plan's entitlement is per period; each model has a multiplier in the provider's catalogue; the quota resets on a date; overage, where permitted, is billed per request. A call draws `multiplier` requests of quota.
- A multiplier can be a fraction (below 1) or `0` for an included model, and can differ greatly between models, so a call's cost in quota is a function of the MODEL, known before the call is made. (This is the opposite of dollars, where the reply's cost is not known before it arrives, which is why `Spend` has to say "a call may overshoot the fuse by at most its own cost".)

I did not read the live catalogue, a live response, or the provider's billing rules. Where an option depends on one, it says so.

## Two kinds of limit, stated plainly

`docs/limits.md`: lung does not limit what a model may read, produce or do; the only limits are those that protect the machine or the money, each named with its harm. Applied here:

**A limit that protects MONEY (allowed, if its harm is named in `docs/limits.md`):**
- The **call breaker** (exists): harm, runaway spend by a loop of calls (a provider that bills per request). It is a rate fuse. It never says anything about a period.
- A **per-run quota fuse** in quota units (option b): harm, a run drawing the premium quota past the entitlement so that requests are billed as overage; or a run exhausting an entitlement the rest of the fleet needs. Its number is the operator's DATA in the profile; nothing extends it (`resolve_fuse`).
- A **claim-time quota floor** (option c): harm, starting work that can only be paid for as overage. Its number is the operator's DATA in the profile.
- The **period budget** at admission (option b): the same harm, counted for the fleet; the number is the operator's.
- The **allowance** is not a limit (0032): what a task is expected to need; at the checkpoint a judge, not a number, decides to extend, up to the fuse.

**What would be a cap of OUR OWN (not allowed; if any of these appears in a change, delete it):**
- A default number in `spec/`, `impl/`, `pool/`, `scripts/` or a profile template for a quota fuse, a budget, a floor or a cache lifetime ("a floor of 10% of the entitlement", "refresh the catalogue every 24 h"). The number is the operator's, and an absent one is a refusal that names the key (as `fleet_bucket_seconds` is), never a default of ours.
- A multiplier written in the code, by model name, or guessed from a name's shape: it is DATA fetched through a port. (The same rule as "never a model or provider name in code".)
- Anything that trims what a Copilot-routed model reads or does to save requests: a shorter context, fewer tool calls, fewer rounds, a lower reasoning level chosen by us because the model is "premium". Quota is not the model's window; a result too big to show is still a pointer, not a hole.
- A numeric threshold standing in for judgment (for example "pause when the burn rate is high"): whether a run is progressing is the judge's question (0026, 0032), and the fuse behind it is the only hard number.
- A floor or fuse whose harm is not money. When the account permits NO overage, running out of quota costs no money: the provider refuses the call. A limit set then protects availability or sharing, not money, and `docs/limits.md` allows it only if its own harm (for example "one fleet starving another user of the same entitlement") is named. If nobody names one, it is a cap of our own and is deleted. The profile therefore names the floor and the fuse; whether the account permits overage is a typed field the claim reads, and the owner says what the floor means when it does not.

## Options

### (a) Prices of zero for a Copilot model, rely on the call breaker

What it is: the host profile (or class entry) of a Copilot route names `usd_per_mtok_in/_cached/_out` as `0`; the dollar fuse is a required key and is given any number; `calls_per_hour` is lowered by the operator to a rate they believe the quota can bear.

Consequences:
- No change in `spec/` or `impl/`: nothing to prove and nothing to land.
- The money fuse, the allowance, the checkpoint judge's trigger (`plan` asks only when `spent + last >= checkpoint`) and `admit` are all inert for the route: a run that is stuck is never asked about, a runaway is never stopped by money. The accounting is wrong in a way no theorem can see (zero is a valid `Pico`). It breaks the rule of 0032 that an unknown cost is an error, because the cost is not zero, it is not in dollars.
- Every record that carries `pico` (`Call.pico`, the outcome's cost, `lung-queue blocks` lines that print `$S.SS`, the console's `spent_pico`) says `0` for work that drew quota; a report of spend that reads as "free".
- The breaker is the only brake, and it is a rate. Its bound is at most `cap` calls per hour (per log; see doubt 6), irrespective of the multiplier: a fleet at `cap` calls per hour on a model with multiplier `m` draws up to `cap x m` requests per hour from a quota that is a month's worth; the operator has to do the arithmetic by hand and redo it every time a model or a multiplier changes.
- **What stops a runaway fleet before overage billing begins:** nothing that knows about overage. The breaker stops an hour's flood (nothing past `cap` calls an hour), and a slow drain over days passes it. The first signal that the entitlement is gone is the bill.
- Money harm named: the breaker's (runaway spend). No new number.

### (b) A typed per-call quota cost: the model's multiplier from the provider's catalogue; the fuse and the cap in quota units, the profile names the budget

What it is: a call's cost on a quota route is the multiplier of the model that served it, read from the provider's catalogue (DATA, fetched and cached by a port; never a constant in code), in a fixed-point natural number (thousandths of a request: `0.33` is `330`, exact; a finer fraction rounds UP, as `Money.ofAmount` does with a fraction of a picodollar, so a count is never short). The accounting arithmetic is `Spend`'s own: `Account`, `Limits`, `plan`, `resolve`, `charge`, `admit` are already unit-agnostic over `Nat` (`Spend.Pico` is an `abbrev`), so the quota is a second COST SOURCE beside `callCost`, not a second fuse. The profile names the run's fuse (and allowance) in quota units, and the fleet's period budget; the claim admits an item only if the period's spend plus its worst case fits the budget.

Consequences:
- The fuse becomes a real, exact bound. Because the multiplier is known BEFORE the call, `plan` can refuse the call that would cross the fuse, so `spent <= fuse` always, not the dollar bound `fuse + one call` (`runSpend_le`). That is a stronger theorem than any the dollar side has; its premise (the catalogue's multiplier is what the provider charges) is a boundary and is stated as one.
- A model with no entry in the catalogue is an ERROR (`unlisted`, the analogue of `unpriced`), never zero, and stops the run `blocked(unpriced)`. A multiplier of `0` that the catalogue LISTS is a value, not a guess: an included model costs nothing against the quota and `plan` never trips on it, which is true. Zero stops being the answer to "I don't know" and becomes the answer to "the provider says so".
- Reported money and quota coexist: a route's basis (dollars or quota) is data on the route; a Copilot route is on the quota basis; the other routes are untouched byte for byte (the new settings default OFF, the order of AGENTS.md "Features").
- A fleet-wide bound: the period budget is checked at the claim over a ledger of the quota units of landed and blocked items' outcomes since the reset date, plus the reserved worst case of live items (`Spend.admit_bound`, with the item's reserve counted as `fuse + the route's largest multiplier` if the fuse is not exact). It stops the fleet's OWN consumption; it cannot see another consumer of the same account (an editor, a person, another fleet).
- Costs: a catalogue port to write and keep honest (fetch, cache whole by rename like the credential, decode by a grammar); a stale catalogue is stale accounting (a multiplier that changed since the fetch is a boundary fact, not provable); the ledger of units per period (outcome events gain a number: the queue's outcome shape and `Lung.PoolQueue` readers change, in the order expand-and-contract) and the reset date as data; the profile's required dollar fuse (`orchestrate_fuse_usd`) must become "the fuse in the route's unit" or be optional on a quota route.
- **What stops a runaway fleet before overage:** per run, the quota fuse (exactly); per fleet, the period budget at the claim, provided the budget is not above what the entitlement leaves AND the fleet is the only consumer; a drift between our count and the provider's (stale catalogue, another consumer, a charge per call that is not the multiplier) is invisible to (b) alone, and the breaker is what is left.
- Money harm named: the quota fuse and the period budget, each with "draws past the entitlement, billed as overage" as the harm; numbers are the operator's data and absent is a refusal.

### (c) Read the account's remaining quota from the provider before a claim; refuse to start work below a profile-named floor

What it is: a port reads a snapshot of the account (entitlement, remaining, reset date, whether overage is permitted) from the provider; the claim, before taking an item, declines when `remaining` minus what live items may still draw is below the floor the profile names. The decision is a function of the typed snapshot in `spec/`; a snapshot that cannot be read or decoded refuses (fails closed), as the Judge port's rules say.

Consequences:
- It uses the provider's own number: it sees every consumer of the account and corrects whatever drifted, so it needs no ledger of ours and no reset date of ours (the snapshot carries it).
- It is the only option that answers "how far from overage is the account NOW", which is the question the money harm is about.
- **It does not stop a running item.** A claim gate does nothing to a run that starts above the floor and burns. Alone, (c) has nothing inside the run but the breaker. And a snapshot is stale the moment it is read: hosts that claim in the same minute each read the same `remaining` (the failure `claim_reserve_gb` was added for in `docs/pool-hosts.md`, memory read as empty by claims in the same minute), so the decision must subtract a reservation for every live item (read from the queue's snapshot, which the re-attach already reads) of its worst case. Without a worst case per item (a fuse in quota units, which is (b)), the reservation has nothing to be.
- Dependencies I could not verify: that the provider offers a stable, supported way to read this (an endpoint I know of for this is internal and undocumented, and could change or be withdrawn; if it is, the port is a trust-ledger entry with a named failure mode), what it reports when overage is permitted and the quota is gone, and that the read costs no request itself.
- Costs: a port and its conformance suite; a typed snapshot decoder; one more network read in the claim path (so one more way for a claim to fail, and an unreachable provider now idles the pool: that is the fail-closed price, and it is a tick that ends, never an item lost); a floor key in the host profile with no default.
- **What stops a runaway fleet before overage:** new items stop being claimed when the account is within the floor of its entitlement. Nothing stops the items already running except the breaker, and the floor must be at least the live items' worst cases or overage can begin inside a run.
- Money harm named: the floor, "starting work that can only be paid for as overage".

## Recommendation

**(b) and (c) together, in that order of landing, with the breaker kept as the backstop; (a) only as a labelled TEMPORARY patch until (b) lands, or not at all.**

1. **(b) first**, because it gives the in-run fuse and the per-item worst case that (c)'s reservation needs. It reuses `Spend` whole and adds one cost source and one gate; it is the only option that makes a Copilot run's spend a number a fuse can trip on, the checkpoint judge can be asked about, and the outcome records can show. The profile names the quota fuse and allowance for the route; the period budget at admission is OPTIONAL in the first wiring, because (c) replaces it.
2. **(c) second**, as the claim gate over the provider's snapshot: remaining, minus the live items' reserved fuses, minus the item's own fuse (plus the route's largest multiplier if the fuse is not exact), must stay at or above the profile's floor. This replaces the ledger of our own outcomes (b would otherwise need) with the provider's truth, and sees consumers we cannot. If the endpoint turns out to be unusable, the ledger of (b) is the fallback; the two share the same admission arithmetic.
3. **The breaker stays**, as the only limit that does not trust any accounting: when the catalogue is stale, the snapshot lies, or a charge is not the multiplier, a loop of calls still hits `calls_per_hour`. Its meaning for Copilot should be written down as exactly that: a rate fuse that backstops the accounting, not a quota. (Before relying on it, settle doubt 6: whether it is machine-wide in the pool.)
4. **Interim, if Copilot must run under the orchestrator before (b) lands:** (a) is a patch for money happening now. It is listed in `docs/temporary.md` as `TEMPORARY(until: the quota cost source is wired)`, with zero prices AND a low `calls_per_hour` chosen from the multiplier by the operator; the records that say `0` dollars are read as "unknown" until then. The owner may prefer to leave Copilot off the orchestrated path instead, since the present behaviour is the safe `unpriced` stop; that costs availability, not money.

Why not (a) alone: it makes the fuse and the judge's trigger unreachable and the money records read zero; its stop is a rate with no relation to the period. Why not (c) alone: it cannot bound a run in flight. Why not (b) alone: it trusts its own count and cannot see another consumer of the account.

## What each option would change in `spec/`

Order, per AGENTS.md: the spec change lands first as an unwired module (proved, imported by no `impl/`), then a wiring change.

**(a):** nothing in `spec/` or `impl/`. A line in `docs/temporary.md` and the profile data.

**(b):**
- NEW `spec/LungSpec/QuotaCost.lean` (unwired): the catalogue decoded by a grammar (a model's id and its multiplier as a fixed-point `Nat`, a fraction rounded up), `QuotaError` (`unlisted`, `unreadable`), and `callCost : Catalogue -> model -> Except QuotaError Spend.Pico`. Proved: a listed model costs exactly its multiplier (`cost_listed`); an unlisted model is never `ok`, zero included (`cost_unlisted_ne_ok`, with the witness that `ok 0` is what a LISTED zero gives, so the contrast is not vacuous); the decoder's value is the digits' value, rounded up, never below (`decode_ge`); and a catalogue that does not decode is an error, never an empty catalogue.
- `spec/LungSpec/Spend.lean`: unchanged in its definitions (a docstring note that `Pico` is the unit of whichever basis). NEW theorem in the new module over the same `Account` and `Limits`: with a cost known before the call, a `plan`-obeying run never has `spent > fuse` (`quota_run_le_fuse`), the exact version of `runSpend_le`; its hypothesis (every call's cost is the catalogue's) is witnessed by a concrete run.
- `spec/LungSpec/SpendRun.lean`: `Settings` gains the basis (dollars, or quota with the catalogue's entry for the route's model); `afterReply` takes the cost from the basis, `vars` names the new variables; theorems `settingsOf_off` and the existing `afterReply_*` are re-stated over both bases, and a quota route with no catalogue entry stops `unpriced` (`afterReply_unlisted`).
- `spec/LungSpec/WorkProfile.lean` and `spec/LungSpec/WorkEnv.lean`: new optional keys beside the dollar ones (the old are not touched until they have no references): the quota fuse and allowance, and the period budget when used; a route on the quota basis does not require `orchestrate_fuse_usd`; the env members are added after the money ones and `spend_iff` and its relatives are re-proved with the new members. A key that is absent on a quota route is a refusal that names it; there is no default.
- Outcomes: an item's recorded cost carries the unit and its basis (`LungSpec.Outcome`, `LungSpec.FleetView*`), so `0` is never shown as dollars for a quota run. The new field is added beside `cost_pico`, readers migrated, the old deleted at zero references.
- `spec/LungSpec/Spend.admit` is reused for the period (`admit_bound`): `spentThisPeriod + reserve <= budget`; the reserve is the item's fuse plus the route's largest multiplier unless the exact bound is used.
- Impl (a boundary, no decision): NEW `Lung.CopilotCatalogue` (fetch, cache whole by temp file and `rename`, hand the bytes to the decoder; no multiplier, no model name in it) with a conformance suite in the style of `Lung.Copilot.selfTest`; `Lung.Spend` binds the cost source. No change to `impl/Lung/Breaker.lean` or `LungSpec.Breaker`.

**(c):**
- NEW `spec/LungSpec/QuotaGate.lean` (unwired): the snapshot (entitlement, remaining, reset instant, overage permitted) decoded by a grammar; `gate floor reserved itemWorst snapshot : Admit | Decline reason`. Proved: an unreadable or undecodable snapshot declines (fails closed: `gate_unreadable`); an admitted item leaves `remaining - reserved - itemWorst >= floor` (`gate_bound`, the `admit_bound` shape); more live reservations never turn a decline into an admit (`gate_mono`); both sides witnessed (an admit and a decline) beside each.
- The claim: `spec/LungSpec/DispatchHostRead.lean` (where `reserveOk` lives) and the dispatcher's tick plan gain the gate as one more reason to NOT claim (no outcome, no block: the item stays `ready`, like the memory reserve). A new blocked KIND would be a change of the vendored `vbm-work` alphabet (0036); this does not need one.
- Profile: the floor key, no default; optional, absent = OFF, today's claim byte for byte.
- Impl (boundary): NEW `Lung.CopilotQuota` that reads the snapshot and hands the bytes to the decoder; a trust-ledger entry for the endpoint and its failure mode (`docs/trust-ledger.md`, `docs/trust-boundary.md`).

**Neither option changes** `LungSpec.Breaker`, which already proves the only claim it makes (at most `cap` calls in a window, per decision). A documentation change to `docs/limits.md` accompanies the wiring: the breaker's row says "a rate fuse that backstops the quota accounting", and the new fuse, budget and floor rows each carry their named harm.

## What is proved under each, and what is not

| | proved | NOT proved (boundary) |
|---|---|---|
| (a) | the breaker's bound `reach_bounded` (per log); nothing about the quota | that the log is machine-wide; that a call's cost to the quota is a count of calls |
| (b) | a listed multiplier is the cost; an unlisted model is an error, never zero; the fuse is exact (`spent <= fuse`) and the judge cannot extend it; admission reserves the worst case | that the catalogue is current; that the provider charges the multiplier for every call (see doubt 1); that the period's reset date is read right |
| (c) | an unreadable snapshot declines; an admit leaves the floor; a larger reservation never admits more | that the provider's number is true and fresh; that the endpoint stays; that two hosts reading at once do not both pass (the reservation covers live items, not claims in the same instant: `claim` and its lease remain the arbiter, as for `claim_reserve_gb`) |

Re-read against each theorem's docstring, as AGENTS.md asks: `cost_unlisted_ne_ok` rules out a quota route silently pricing an unknown model at zero; `quota_run_le_fuse` rules out a run spending past its fuse even by one call; `gate_unreadable` rules out starting work on a quota nobody could read; none of them says anything about what the provider actually bills.

## What I doubt (not checked; the owner or the implementing agent confirms before the work)

1. **Which calls are charged.** The request headers carry `X-Initiator: agent|user` (`Lung.Copilot.requestHeaders`). If the provider charges only user-initiated requests, a per-call count (a and b) overcounts the agent's follow-up calls: the safe direction for money, but a quota fuse would then stop productive work early, the failure 0032 exists to end. If it charges every call, the count is right.
2. **The breaker's scope** (item 6 above): `LUNG_HOME` is set to a scratch directory for a pool worker, so `calls.log` may be per worker; and a retry (the 401 refresh) is a second request that is not a second entry.
3. **The catalogue and the snapshot endpoints:** their existence, authentication (the bearer minted for chat, or the GitHub token), stability, and whether the multiplier is a fraction in the catalogue as I assume. I did not look.
4. **Whether a Copilot response carries any cost or quota figure** (`usage.cost` or another field). `WireReply.reportedCost` is `none` unless the provider writes `usage.cost`; I did not read a live reply. If it carries the account's remaining quota, a per-reply check would replace much of (c).
5. **`usd_cap` in `host.json`:** `docs/pool-hosts.md` still lists it and `docs/temporary.md` says 0032 replaces it; I found only documents and test fixtures naming it, no reader in the Lean tree, and `pool/claim`, which used it, is deleted. I treated it as retired.
6. **The registry** (`docs/plan/70-components.md`): a request quota is general to any provider that bills per request, so under decision 0062 `QuotaCost` and `QuotaGate` may belong in the `vbm-*` family. I did not read the registry; the first spec change incubates with `incubating: candidate vbm-NAME` in its docstring and says so in its finish line, unless the registry already names one.

## Open for the owner

- Choose: (b)+(c) as recommended, (b) alone, (a) as the interim only, or leave Copilot off the orchestrated path until (b).
- Whether a route on the quota basis keeps the dollar fuse as well, or the profile's fuse is "in the route's unit".
- What the floor means when the account permits no overage (a limit whose harm is not money): named, or deleted.
- How the catalogue's freshness is handled: refetch per claim, per run, or on the provider's own signal; any lifetime in seconds would be a number of ours and needs its harm named.
