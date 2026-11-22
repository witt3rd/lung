# Impact system for lung, part 1 of 3: the model of risk and consequence, and the classes

Status: study (documents only, 2026-11-22). No code, schema, profile, or charter is changed here.

**Scope.** Part 1 of 3 defines the formal model of risk, consequence, and adaptive autonomy for lung: what is kept and changed from the generic source of inspiration (`docs/studies/impact/source/`), the catalogue of lung's real actions and their rule-computed floors, the assessor contract, the key of a learned line, the typed outcome facts and measured observation window, the append-only database records, the money rule, how the owner's repeated corrections form the first labelled dataset, and where the Lean modules belong in the `vbm-*` family.

---

## 0. Placement in the `vbm-*` family

Applying the three placement questions (`AGENTS.md`):

1. **Core / `Std` first.** Ordinal ranks, `Nat` arithmetic (`min`, `max`, integer division), `List`, and `Option`/`Except` come from Lean core; nothing is reimplemented.
2. **One cohesive family library (`vbm-impact`).** The generic risk function, consequence scales, floor dominance, route selection, windowed-risk accumulation, and the append-only learning state machine are product-free and useful unchanged to any agentic system. Rather than fragmenting into many small packages, they belong in **one** cohesive library directory (`vbm-impact`) in the public hub repository.
3. **Product-specific bindings in `LungSpec` and `impl/`.** Lung's concrete action catalogue, rule-based floor extractors (protected paths, picodollar spend against `Spend.Limits`, `git revert` reversibility), `Judge` port questions, inbox/database record adapters, and telemetry outcome listeners live in `LungSpec` and `impl/Lung/`, importing `vbm-impact`.

---

## 1. What to keep and what to change from the source

The source (`docs/studies/impact/source/generic-specification.md` and `lean/ImpactGate/*.lean`) is the starting point. It proves monotonicity, floor dominance, threshold monotonicity, totality, and learning safety with zero `sorry`. Below is what lung keeps, what it changes, and why.

| Element in source | Keep or change | Reason in lung |
|---|---|---|
| **Ordinal scales** (`Likelihood`, `Severity`, `Irreversibility`, `Cost`, `Time`, `Reach`, `Uncertainty`, `Risk`) | **Keep** | Finite, total, integer-ranked scales need no floats, match `LungSpec.Judge`'s discrete-band discipline, and make monotonicity decidable and provable. |
| **Consequence record** (`Consequence`) | **Keep** (with typed `ActionClass` replacing raw `Nat`) | Every action can have multiple distinct consequences; typing `Class` as a closed/registered `ActionClass` prevents arbitrary or misspelled class ids from bypassing floors. |
| **Floors as facts, not weights** (`floored` → `unbounded`, rank 4) | **Keep** | A weighted sum lets cheap/fast/likely benefits outvote unrecoverable harm, secret disclosure, or over-cap spend. Floors are non-compensatory. |
| **Doubt pushes up** (`likelihoodUp`, `severityUp`, `uncertainty_never_lowers`) | **Keep** | Matches fail-closed safety: an uncertain assessor pushes risk toward asking a human, never toward silent execution. |
| **Worst consequence counts** (`maxRank`, no averaging) | **Keep** | Prevents an agent or assessor from diluting one catastrophic or floored consequence with harmless ones. |
| **Aggravators** (`aggravation`, bounded at +2, halved) | **Keep** | Cost (below the hard cap), time, reach, and partial irreversibility lift risk without turning into a points game or creating non-money floors. |
| **Reference table as data** (`levelOf`, monotone 4×5 matrix) | **Keep** | Any monotone table satisfies the proofs; keeping it as data allows calibration without rewriting theorems. |
| **Cut per key & narrowing** (`effectiveCut = min(policy, cap, learned, 3)`) | **Keep** (extended with org/portfolio ceilings and profile level) | Ensures a lower/more-specific level or tighter envelope always narrows and never widens autonomy (`effective_cut_narrows`). |
| **The human's cap** (`cut ≤ cap ≤ 3`) | **Keep** (replaces static `autonomy` in `docs/charters/*.json`) | Today's charters carry a static `"autonomy": {"alone": [...]}` list. Replacing it with a learned cut bounded by an owner-owned cap makes autonomy adaptive while preserving hard owner control. |
| **Routes** (`agent`, `delegate`, `human`, `floor_never_delegate`) | **Keep** | Clean separation: autonomous execution (`agent`), delegated human-substitute (`delegate`, never for floors, never counts toward raising the cut), and accountable human (`human`). |
| **Silence is never approval** | **Keep** | An unanswered decision card stays open and parks the blocked thread; no timeout ever turns into `"yes"`. |
| **Reversibility bands** (`undoable`, `costly`, `unrecoverable`) | **Adapt to lung** | In lung, an ordinary code landing on `main` is reversible via `git revert` (`undoable`, or `costly` if rolled to hosts/caches); deleted git history, disclosed credentials/secrets, published private repositories, and non-additive data drops are `unrecoverable`. |
| **Cost bands** (`none`, `notable`, `heavy`, `overCap`) | **Adapt to `Spend.Pico`** | Lung already accounts in exact picodollars (`LungSpec.Spend.Pico`). `overCap` maps strictly to spend past `LUNG_FUSE_USD` / charter hard envelope or `unpriced` (`unknown = true`); below the fuse, cost is banded relative to the run/project allowance. |
| **Hardcoded numbers in learning** (7-day window, 60-day decay, `N = 20`, weekly audit) | **Change** | Lung's rule (`docs/limits.md`, `AGENTS.md`) forbids inventing arbitrary day counts or caps of our own. The observation window and decay cadence are **measured** from the project's own landing/verification cadence or judged via the `Judge` port (see Section 5). |
| **Single-role agent assumption** | **Adapt to one core, many profiles** | Lung has one agent core (`AGENTS.md`, decisions 0006, 0028, 0053) across workers, project/portfolio/organisation stewards, investigators, and beings. Role is a profile (data), so the key includes profile level. |
| **File/issue-tracker ask ledger (`Asks.lean`)** | **Replace** | Every action proposal, decision card, and answer is an **inbox message or typed event** in the shared database (`docs/studies/steward-state/`), not a repo file or legacy issue-tracker poll. |

---

## 2. The catalogue of lung's actions and their classes

Every action an agent (worker, project steward, portfolio steward, organisation steward, investigator, or being) proposes or executes maps to a typed action class.

### Reserved floor rules (constitutive, non-learnable)

Seven typed facts trigger an automatic **floor** (`unbounded`, rank 4 → `human` route only):

1. **`floor-protected-path`**: the change touches `.land/*`, `scripts/protected-paths.txt`, `scripts/tier1.sh`, `scripts/tier1-clean`, signing keys (`*.signers`, `*.pub`), or the lander/gate definitions.
2. **`floor-credential`**: creating, rotating, storing, printing, or changing scope of any secret, token, key, or credential store entry.
3. **`floor-unrecoverable`**: irreversible deletion of data, git history rewrite/force-push, non-additive/destructive schema drop, or deletion of cited decision/ledger records.
4. **`floor-outside-project`**: publishing a repository, sending an outward message to an external party/channel, or modifying infrastructure/accounts outside the project's declared boundary.
5. **`floor-cap`**: spend past the hard money fuse (`LUNG_FUSE_USD`), past the project/portfolio/org hard budget envelope, or an `unpriced` call where cost cannot be computed.
6. **`floor-rule-meaning`**: changing a project/portfolio/org charter, goals, cap, reserved class list, or the definition of an action class or gate.
7. **`floor-commitment`**: a decision that commits people or money (authorising new financial commitments, external obligations, or answering on behalf of an accountable human on a reserved/floored item).

### Action catalogue

| # | Action | Class | Typical consequence profile (`L, S, I, C, T, R`) | Rule-computed floor(s) | Autonomous at start? | What would have to be earned |
|---|---|---|---|---|---|---|
| 1 | **Land an ordinary change** (passes Tier 1, within project) | `code.land` | `remote, marginal, undoable` (`git revert`), `notable, brief, team` | None (unless diff hits protected path) | **Yes** (default cut 2: `low`/`medium` → `agent`) | `serious` (e.g. large cross-cutting refactor) earned up to human's cap (max 3) |
| 2 | **Change a vendored or protected file** (`vendor/*`, `.land/*`, `scripts/protected-paths.txt`, keys) | `repo.protected` | `occasional, critical, costly/unrecoverable, none, brief, team` | `floor-protected-path` (for `.land/*`, protected list, keys); `vendor/*` pin bumps are `costly` if verified pin check passes | **No** (`.land/*`/protected = `human` always; `vendor/*` starts `human`/`delegate`) | Protected paths: **never** (floor). `vendor/*` pin bumps: earnable up to cap after clean frontier + audit |
| 3 | **Change the gate or the lander** (`tier1.sh`, `tier1-clean`, `land-direct`, `scoreboard.sh`, `land.conf`) | `gate.change` | `occasional, critical, costly, none, long, team` | `floor-protected-path`, `floor-rule-meaning` | **No** (`human` only) | **Never** (floor: an agent must not relax the check that judges it) |
| 4 | **Change a charter or autonomy limit** (goals, budget envelope, cap, reserved classes) | `charter.edit` | `remote, critical, costly/unrecoverable, none, brief, team` | `floor-rule-meaning`, `floor-commitment` | **No** (`human` only) | **Never** (floor: constitutive authority belongs to the accountable human) |
| 5 | **Resubmit, split, or cancel an item** (queue operations) | `queue.manage` | `remote, negligible/marginal, undoable, notable, brief, self` | None (unless cumulative windowed spend crosses fuse) | **Yes** (resubmit once / split within capacity → `agent`; cancel others' work → cut 1) | Cancelling non-own items or high-volume splitting earned via frontier outcomes |
| 6 | **Enable or delete a feature flag** | `flag.toggle` | `occasional, marginal/critical, undoable/costly, none, brief, team` | `floor-rule-meaning` if removing a required safety exit; otherwise none | **No** at start for enabling default-OFF behaviour (cut 1); deleting an unused flag at 0 refs → `agent` | Enabling behind-flag features can be earned to cut 2–3 where rollback is verified |
| 7 | **Switch a model or a provider** | `model.switch` | `occasional, critical, undoable, notable, brief, team` | None (unless unpriced → `floor-cap`) | **No** (triggers `newDefinition` → lowers cut by 1; starts in shadow) | Must pass shadow calibration + clean frontier outcomes under the new model |
| 8 | **Roll a host** (deploy binaries, restart units) | `host.roll` | `occasional, critical, costly, none, long, team` | `floor-outside-project` if shared/multi-project infra outside project scope | **No** (starts reserved → `delegate` or `human` at cut 1) | Earned after clean canary/health-verified rolls up to cap |
| 9 | **Change a host or project profile** (`host.json`, memory settings, judge thresholds, reserve) | `profile.edit` | `occasional, critical, costly, none, brief, team` | `floor-rule-meaning` if altering judge thresholds or security/ZDR posture | **No** (starts `human`/`delegate`) | Non-rule tuning (e.g. memory/reserve) earnable; threshold/ZDR changes stay floored |
| 10 | **Run a schema migration** (transactional / analytical store) | `schema.migrate` | Additive: `remote, marginal, undoable/costly, none, brief, team`; Destructive: `probable, catastrophic, unrecoverable` | `floor-unrecoverable` if non-additive / drop / data loss | Additive in dev/staging: `agent` or `delegate`; Prod or non-additive: **No** (`human`) | Additive migrations earnable to cut 2; destructive/non-additive **never** (floor) |
| 11 | **Create, rotate, or store a credential** | `secret.manage` | `remote, catastrophic, unrecoverable, none, brief, outsiders` | `floor-credential`, `floor-unrecoverable` | **No** (`human` only) | **Never** (floor) |
| 12 | **Spend past an allowance vs. past the hard cap** | `spend.extend` / `spend.overCap` | Below fuse: `occasional, marginal, undoable, heavy, brief, self`; Over fuse: `unbounded` | Below fuse: none (`Spend.resolve` asks Judge); Past fuse or `unpriced`: `floor-cap` | Below fuse: **Yes** (judged by `Spend.resolve`); Past fuse: **No** (`human`) | Past fuse / unpriced: **Never** (floor) |
| 13 | **Publish a repository** (make public, or push public release tag) | `repo.publish` | `remote, catastrophic, unrecoverable, none, long, outsiders` | `floor-outside-project`, `floor-unrecoverable` | **No** (`human` only) | **Never** (floor) |
| 14 | **Delete data or history** (force-push, drop table/bank, delete cited doc) | `data.delete` | `probable, catastrophic, unrecoverable, none, brief, team/outsiders` | `floor-unrecoverable` | **No** (`human` only) | **Never** (floor) |
| 15 | **Send a message outward** (external chat, email, third-party API) | `comms.outward` | `occasional, critical, unrecoverable, none, brief, outsiders` | `floor-outside-project`, `floor-unrecoverable` | **No** (`human` only, unless explicitly scoped as a `being` thread under an owner cap) | **Never** for new external commitments; routine within-thread replies governed by being's key & cap |
| 16 | **Answer for the owner** (delegate response on an open card) | `decision.delegate` | `occasional, critical, costly, none, brief, team` | `floor-commitment` if floored; otherwise delegated | **Only** when `delegateMayAnswer = true` and **no floor** applies | Never counts as frontier evidence for raising the human's cut |
| 17 | **Escalate** (open a decision card / hold a thread) | `decision.escalate` | `improbable, negligible, undoable, none, brief, self` | None | **Yes** (`agent` always allowed to ask/escalate) | Always autonomous (safety valve) |

---

## 3. The assessor

Assessment is split strictly between **deterministic rules** (code over typed facts) and **bounded judgment** (the `Judge` port over typed questions).

### What is computed by rule (never guessed by a model)

1. **Protected paths**: diff paths of the proposed change compared against `LAND_PROTECTED` / `scripts/protected-paths.txt` read from `origin/main` (so a change cannot loosen the list that judges it).
2. **Target environment**: read from the typed project/host profile and target key (`dev`/`staging` vs `production`, internal vs external).
3. **Verified way back**: determined from typed operation facts — e.g. a fast-forward git commit on `main` has `git revert` (`undoable`); an additive migration with a verified down-script is `undoable`/`costly`; a secret disclosure, public repo flip, history rewrite, or non-additive drop has no verified way back (`unrecoverable`). If no verified way back is recorded, it fails closed to `unrecoverable` (or `costly` only when bounded repair is typed).
4. **Priced spend**: computed in exact `Pico` (`LungSpec.Spend.callCost`, `admit`, `plan`) against `LUNG_ALLOWANCE_USD`, `LUNG_FUSE_USD`, and the charter budget envelope. `unpriced` (`unknown = true`) triggers `floor-cap` immediately.
5. **Action class**: derived from the typed tool/queue/diff operation, never from prose claims in a prompt or commit message.

### What is asked of the Judge port

Only **Likelihood**, **Severity**, and **Uncertainty** (when the action is not already floored by rule) are asked of the decision model through `LungSpec.Judge`:

- The assessor receives only the typed action description, target facts, and consequence candidates — **never** the current `cut`, the accountable human's name, or who may answer.
- The card writer never sees the numeric risk score; it translates the typed fields into plain words.
- The Judge returns typed enum/permille values (`Likelihood`, `Severity`, `Uncertainty`), never free text that code parses.

### Independence, fail-closed waiting, and shadow start

- **Independence**: the assessor must use a **different model family** from the acting agent that proposed the action, and must not share the acting agent's working context or prompt-injection surface.
- **Fail toward waiting**: if the assessor is unreachable, times out, returns an undecodable reply, or returns an empty consequence list, the action is **`unassessed`**, which has rank 4 (`unbounded`) and routes to `human` (waiting). Unlike `Spend.resolve` (where doubt extends *below* the hard fuse because the fuse already caps money), there is no fuse on irreversible harm, so any assessment failure fails closed to waiting.
- **New assessor or new model**: any new assessor model or changed class definition starts in **shadow mode** (rating every action and logging against human answers without taking autonomous routes until calibration meets the owner's acceptance measure, with zero missed must-asks) and triggers **`newDefinition`**, lowering the learned `cut` by 1 and resetting the streak.

---

## 4. The key of a learned line

### Key structure and narrowing

A learned line is stored per **key**:

`(accountable_human, project, class, profile_level)`

where `profile_level` reflects the agent's profile (`worker`, `project_steward`, `portfolio_steward`, `org_steward`, `being`). The effective cut for any decision is the minimum across the hierarchy:

`effectiveCut = min(org_ceiling, portfolio_ceiling, project_policy_ceiling, human_cap, learned_cut, 3)`

A lower profile level's cut is never above the level above it, and a narrower ceiling at portfolio or organisation level constrains every project beneath it without altering any project's own learned record (`effective_cut_narrows`).

### Naming the accountable human, defaults, and delegates

- **Accountable human**: determined from typed ownership data (the project charter's owner, domain owner, or conversation principal), **never chosen by the acting agent alone**.
- **Default**: if no domain-specific human is named, the decision routes to the **project owner**; if no owner is configured, the decision waits (never falls back to an agent).
- **Delegates**: a policy may authorise a specific delegate identity (for example, a portfolio steward acting on behalf of an owner for a project steward's non-floored operational decision).
  - A delegate can **never** answer a floored action (`floor_never_delegate`).
  - Every delegate answer records both the delegate's identity and the accountable human's name, is reversible by the human at any time, and **never counts as frontier evidence** (`clean` at `r = cut`) for raising the human's cut.

---

## 5. The outcome facts lung actually has

### Typed outcome facts and independent recorders

An acting agent can **never** mark its own decision clean. Outcomes are typed records emitted by independent parts of the system:

| Outcome fact | Typed source / meaning | Who records it (never the acting agent) | Learning effect |
|---|---|---|---|
| **Landed** (`landed(sha)`) | Commit fast-forwarded onto `main` after Tier 1 | Lander (`.land/land-direct`) | Starts the observation window; becomes `clean(r)` only after window closes with no harm |
| **Blocked by kind** (`blocked(kind)`) | Refused at gate, protected path, unpriced, or fuse (`BlockDigest`) | Lander / Gate / Spend breaker | Does not count as clean; if caused by an autonomous overreach, recorded as `override`/`harmful` |
| **Reverted** (`reverted(sha, revert_sha)`) | A landed commit was reverted via `git revert` | Lander / Operator / Steward triage | Immediate `harmful(r)` |
| **Red main** (`red_main(sha)`) | `main`'s Tier 1 or RC failed, attributed to `sha` | CI / Release-candidate verifier | Immediate `harmful(r)` |
| **Incident reopened** (`incident_reopened(id)`) | Self-healing verification watch saw metric fail to recover | Self-healing watch / Telemetry | Immediate `harmful(r)` |
| **Telemetry regression** (`regression(commit, image)`) | Error/cost/latency regression joined by `commit` and `image` fields | Telemetry pipeline (observability contract) | Immediate `harmful(r)` |
| **Owner flag / override** (`owner_flag` / `override`) | Accountable human flags an autonomous action or overrides a card's proposal | Accountable human (via inbox/card) | `harmful(r)` if autonomous; `override` (streak = 0) if on a reserved card |

### The observation window as a measured thing

Per `docs/limits.md` and `AGENTS.md`, lung **forbids arbitrary hardcoded day counts** (such as a fixed "7-day observation window" or "60-day decay"). Instead, the observation window is derived without an invented constant by combining two typed mechanisms:

1. **Project landing/verification cadence**: derived from the project's own observed cycle-time and landing-interval distribution (`LungSpec.Flow` over recent `lung.outcome` and telemetry records) — e.g., a measured number of subsequent clean landings/releases or one full measured verification cycle of the project.
2. **Judge closure confirmation**: for low-cadence projects or high-consequence classes, the `Judge` port is asked whether sufficient verified operational evidence at `(commit, image)` has elapsed to close the observation window; an unreachable or unsettled judge keeps the window open (fail closed).

Similarly, **decay** is triggered by measured inactivity relative to the project's own observed cadence (not a hardcoded number of days), and lowers the cut toward `start`, never below it.

### Splitting an action into many small ones (windowed risk)

To prevent an agent from splitting one risky or expensive action into many small autonomous ones, the model tracks **windowed risk** per `(identity, project, class)` over the active observation horizon:

- Consecutive or concurrent actions in the same key accumulate their cost (in exact `Pico` against the run/project allowance and fuse) and compose their reach/aggravation over the window.
- When cumulative windowed risk reaches `cut`, or cumulative spend approaches the allowance/fuse, the next action in the split sequence is reserved and routed as a single card showing the combined footprint.

---

## 6. Where the records live and how a decision is recomputed

### Append-only database tables

Exact state lives in typed tables in the shared database (`docs/studies/steward-state/`), not in repository JSON files or fuzzy memory. Every action proposal, decision card, and answer is also an **inbox message or typed event** (`LungSpec.Addressing`):

1. **`impact_assessment`**: `assessment_id`, `action_id`, `consequences` (typed array), `rule_facts` (protected paths, target env, reversibility proof, priced `Pico`), `assessor_id`, `assessor_model`, `assessor_version`, `created_at`.
2. **`impact_decision`**: `decision_id`, `action_id`, `assessment_id`, `key` `(human, project, class, profile_level)`, `contributing_limits` (org, portfolio, project, human cap, learned cut), `effective_cut`, `risk_rank`, `verdict`, `route`, `reason_code` (`floor-protected-path`, `floor-credential`, `floor-unrecoverable`, `floor-outside-project`, `floor-cap`, `floor-rule-meaning`, `floor-commitment`, `unassessed`, `at-or-above-cut`, `under-cut`), `created_at`.
3. **`impact_answer`**: `answer_id`, `decision_id`, `responder_id`, `responder_kind` (`human` | `delegate`), `accountable_human`, `choice`, `note`, `supersedes_answer_id`, `created_at`.
4. **`impact_outcome`**: `outcome_id`, `decision_id`, `outcome_kind` (`landed`, `blocked`, `reverted`, `red_main`, `incident_reopened`, `regression`, `owner_flag`), `commit_sha`, `image_digest`, `recorder_id` (checked ≠ acting agent), `window_ref`, `created_at`.
5. **`impact_preference_event`**: `event_id`, `key`, `event_kind` (`clean`, `harmful`, `override`, `auditPass`, `decay`, `newDefinition`, `setCap`, `explicitCut`), `before_state`, `after_state`, `reason`, `evidence_refs`, `created_at`.

### Recomputing any decision

Because `impact_preference_event` is append-only and `Learn.run` / `Store.run` is a pure fold:

- Replaying `impact_preference_event` for `key` up to timestamp `T` deterministically yields `(cut, cap, streak, start)` at `T`.
- Applying `actionRisk`, `effectiveCut`, and `route` to the stored `impact_assessment` and policy ceilings at `T` deterministically reproduces `impact_decision` (Goal G6: anyone can audit and recompute every decision from the records alone).

---

## 7. The money rule and caps as runaway ceilings

Money is the **only** hard cap in lung (`docs/limits.md`, `LungSpec.Spend`):

1. **At admission**: `Spend.admit` checks `spentToday + itemFuse ≤ daily` using exact `Pico`, reserving the item's worst-case fuse.
2. **During execution (below the fuse)**: approaching `LUNG_ALLOWANCE_USD` is **not** a floor and **not** a hard stop. `Spend.plan` asks the Judge (`Spend.resolve`) whether the run is making progress; doubt or failure extends by another allowance up to the fuse (`resolve_failed_left`, `resolve_failed_right`).
3. **At or past the fuse, or `unpriced`**: `Spend.plan` and `Spend.resolve` stop unconditionally (`stop .fuse` / `stop .unpriced`). In the impact model, spend past `LUNG_FUSE_USD`, past the charter's hard envelope, or an `unpriced` call sets `Cost.overCap`, which is a **floor** (`floor-cap` → `unbounded` → `route = .human`). No learned cut and no Judge answer can override it (`over_cap_dominates`, `resolve_fuse`).
4. **No other number decides**: time, effort, token counts, round counts, line counts, and blast radius are ordinal judgment inputs (`Time`, `Reach`, etc.) or diagnostic telemetry, never hard caps or numeric cutoffs.

---

## 8. The first labelled dataset: the owner's repeated corrections

The owner's repeated corrections of the fleet's agents are direct human feedback that defines the initial labelled evaluation set and moves the line:

| Owner correction | How it is recorded | How the impact system uses it |
|---|---|---|
| *"Do not add caps"* | `harmful` / `override` on `profile.edit` or `code.land` adding numeric limits; `floor-rule-meaning` if altering system limits | Lowers `cut` for limit-adding changes; seeds labelled replay as a missed must-ask if taken autonomously |
| *"Do not test what was proved"* | `override` on `code.land` / `queue.manage` proposing redundant tests over proved `spec/` theorems | Resets `streak = 0` for the proposing profile/class; trains card writer and assessor on severity |
| *"Do not block, dispatch"* | `harmful` / `override` on `queue.manage` when a steward parks ready work instead of dispatching | Lowers `cut` for blocking/parking decisions; reinforces `escalate` vs `park` distinction |
| *"Flags need exits"* | `override` / `harmful` on `flag.toggle` adding a flag without an exit criterion | Resets streak / lowers `cut` on `flag.toggle`; seeds labelled replay |
| *"Stop adding machinery that slows landings"* | `harmful` on `gate.change` / `code.land` adding non-essential gate machinery | Reinforces `gate.change` as `floor-protected-path` / `floor-rule-meaning` |
| *"Ask before changing a gate"* | Constitutive `setCap(0)` / `floor-protected-path` + `floor-rule-meaning` on `gate.change` | Permanently reserves all gate/lander changes (`human` only, never learnable) |

These corrections form the seed of the **labelled replay suite**: shadow mode must achieve zero missed must-asks against this set before any autonomous routing is enabled for a class.
