# 0032 — Money: real dollars, an allowance that scales with the route, a fuse for runaways, and a judge that extends productive work

Status: decided 2026-11-10 (captain: stop gating real work with limits meant for runaways). The numbers are DATA and the captain's; the structure is decided. Supersedes the per-run cost "units" of `docs/limits.md` and the cost weights of #146.

## Why (a failure that kept coming back)
A run had a budget in "cost units" (tokens weighted: uncached 1, cached 1/10, output 4) and was ended when it was spent. Again and again it ended good work, and each time the response was to tune a number (the weights, `usd_cap`, an issue). Measured: two spec runs spent at least 68% and 88% of their budget on CACHED prompt tokens alone; the weights count a cached token at 1/10 of an uncached one where deepseek's real ratio is about 1/50, so a run that had cost about $0.70 had used a nominal $1.92. Long, cache-heavy runs are the hard spec and proof tasks, so the limit fell hardest on the work that mattered. With model routing the units are wrong in principle: no one number is proportional across a $0.04/$0.30 model and a $2/$10 model at high reasoning. A cap sized for the first dies on the first prompt of the second.

## The principle
A cap on money is a FUSE against runaway, not a quota on work. Four things were one number; they are four things:
1. **Accounting: exactly what was spent.** Code, in real dollars: the sum, per call, of the cost the provider reports (OpenRouter returns `usage.cost`), else the call's usage times the route's prices, else an ERROR (an unpriceable call is never zero and never a guess). No units.
2. **Allowance: what a task is expected to need.** DATA per route (class, level): a dollar amount for each pair, so it scales with the route by construction; an explicit `allowance` on the queued item overrides it.
3. **Fuse: an absolute ceiling.** A dollar ceiling per item, and one per day for the fleet: the money-safety limits, each named in `docs/limits.md` with the harm it prevents. Nothing extends a fuse.
4. **Progress: is a run that reached its allowance productive?** That is JUDGMENT, so a decision model's (0026). At the allowance the run is NOT killed: the judge answers "is this run making progress?". Progressing extends it by one more allowance, never past the fuse; stuck stops it as `blocked(noProgress)`; a judge that fails never stops productive work (it continues, and the fuse is the backstop).

## Decided
- Accounting is exact dollars (picodollars in the spec: a price in micro-dollars per million tokens is numerically a price in picodollars per token, so all arithmetic is natural-number and exact), from the provider's reported cost where it gives one.
- The allowance is a table in the registry keyed by (class, level), with an item override; the router (0030, `Route`) picks the route, the table gives the allowance. Escalating to a dearer route brings a larger allowance with it.
- A run ends by `blocked(fuse)` (money-safety), `blocked(noProgress)` (the judge), or `blocked(unpriced)` (a call whose cost cannot be known: the fuse cannot be enforced, so the run stops loudly).
- A call may overshoot the fuse by at most its own cost; this is stated, not hidden.
- The fleet ceiling is checked when an item is claimed (admission), from the costs recorded in the queue's outcome events.

## Deleted when this lands
`LUNG_BUDGET` and its units, the cost weights (`Policy.weightedCost`, `cachedPerMille`, `outputPerMille` of #146: the right idea at the wrong level), the `usd_cap`-to-units conversion in `pool/claim`, and `usd_per_mtok_*` as accounting inputs (they stay only as the route's prices, for a provider that reports no cost).

## Open
- The numbers: the allowance per (class, level) and the fuses. Propose: start from the measured real spend of landed items once accounting is exact.
- What the checkpoint judge sees (its state), calibrated on our history; and how often it is asked (once per allowance reached).
- The fleet ledger: the queue's outcome events carry the cost; the claim-time check reads their sum for the day.

## Landed (2026-11-11): the agent enforces it, behind `LUNG_SPEND=1`

Stage 3 of the order below, as one item: `spec/LungSpec/Money.lean` reads a provider's reported cost exactly (integer
arithmetic on its digits and exponent, a fraction of a picodollar rounded **up**; `1.68e-05` is `16 800 000` picodollars);
`spec/LungSpec/SpendRun.lean` is the run's step (the settings, `Spend.record` + `Spend.plan` after each reply, the
checkpoint's two questions, `Spend.resolve`, the typed stops). The settings (all default OFF, today's behaviour byte for
byte): `LUNG_SPEND=1`, `LUNG_ALLOWANCE_USD`, `LUNG_FUSE_USD`, and — for a route whose provider reports no cost —
`LUNG_PRICE_IN`/`LUNG_PRICE_CACHED`/`LUNG_PRICE_OUT` (dollars per million tokens). With `LUNG_SPEND=1` the cost units
(`LUNG_BUDGET`) are **not** enforced: one limit, not two. The stops are `blocked(fuse)`, `blocked(noProgress)` and
`blocked(unpriced)` — the harness's own kinds, recorded like any other end. **A call may overshoot the fuse by at most its
own cost**, and that is stated, not hidden (`Spend.runSpend_le`; `docs/limits.md`). `scripts/test_spend.sh` covers the five
cases offline (under the allowance: never asks; a high answer extends; a confidently low one stops `noProgress`; a failed
judge extends; the fuse stops whatever the judge says; no cost and no prices stops `unpriced`; off nothing changes).
What is **not** in it, and is the next stage: the pool's per-(class, level) allowance table and item override, the daily
fleet ceiling at claim time, the `fuse`/`noProgress` kinds in the pool's own outcome mapping, and the deletion of
`LUNG_BUDGET` (after a canary).

## Order
(1) the Spend spec (pure, unwired); (2) the wire reads `usage.cost`; (3) the agent enforces allowance, judge and fuse; (4) the pool: claim-time fleet ceiling and the registry data; (5) delete the units.
