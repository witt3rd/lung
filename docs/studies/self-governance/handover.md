# Self-Governance, Part 2 of 2: The Handover Order, Oversight Boundary, Risks, and Owner Decisions

Status: study (documents only, 2026-11-23). No `spec/`, `impl/`, `pool/`, `scripts/`, profile, or charter files are modified by this document.

**Scope.** Companion to `docs/studies/self-governance/duties.md`. Sequences the handover of the oversight agent's duties into lung itself, defines the immediate first slice (days, not months), draws the permanent boundary of what stays with the oversight agent and the owner, catalogues operational risks and their structural controls, and lists every decision owed by the owner.

---

## 1. The Handover Order (Value to Owner × Safety)

The sequence below puts **highest owner-attention relief and lowest blast radius first**. Every step obeys `0081-no-feature-flags.md` (unwired proved spec first, then one wiring change that deletes what it replaces — no boolean rollout toggles) and `0080-state-lives-in-the-database.md` (state in Postgres, never in files).

### Slice 0 — The First Visible Slice (Days, Not Months): Live Register + Shadow Queue-Feeding

Before full `vbm-impact`, host rolling, or multi-project onboarding lands, **one thin vertical slice** immediately eliminates the daily manual work register and tests the steward's queue-feeding judgment safely:

1. **Work register in Postgres (`initiatives`, `goals`, `items`, `asks`):**
   - Land `LungSpec.PlanState` (`spec/` unwired) + `StatePort` tables from `docs/studies/state-db/schema.md` §1 (`goals`, `initiatives`, `items`, `item_deps`, `asks`, `steward_cursors`).
   - Render the work register view (`v_work_register` / `lung-queue register`) deterministically from Postgres rows.
   - **Deleted from oversight habits:** hand-keeping the markdown/conversational work register and manually reconstructing "where are we?" from git log.
2. **Steward profile waking on inbox messages (`StewardPlan` + `Backlog` + `Pace`):**
   - Attach `reply_to = <project-steward>` on worker items so every `lung.finish` / `lung.reap` enqueues an `outcomeWake` message in `pgmq`; add a delayed `timerWake` message (`pgmq.send` with visibility delay — never a cron/systemd timer) to catch dry queues.
   - The steward profile reads `StewardPlan.Inputs` via `StatePort` (`initiatives`, `items`, `lung.snapshot`, `lung.outcome`, `freeSlots`, `charter`, `steward_cursors`).
3. **Queue-feeding in SHADOW:**
   - The steward runs `StewardPlan.plan` and writes its proposed `Action`s (`submit`, `plan`, `quiet`, `askOwner`, `proposeGoalChange`) to `steward_shadow_proposals` + an inbox item to the oversight agent (`roger`), **without calling `lung.send` on `pool`**.
   - Oversight compares the steward's proposal against what it would submit and records agreement/disagreement.

---

### Full Sequenced Handover Table

| Order | Duty Handed Over | Lung Component(s) | Inbox Message Trigger (Never a Timer) | DB Reads & Writes | Shadow Stage | Measured Criterion to Leave Shadow | Autonomy Class & Owner Decisions Needed | Deleted from Oversight Agent's Habits |
|---|---|---|---|---|---|---|---|---|
| **1** | **Keep the work register** (Duty 1) | `LungSpec.PlanState` (new, `state-db` §1), `StatePort`, `v_work_register` / `fleet.v1` + `backlog.v1` | `outcomeWake` (on `lung.finish` / `lung.reap`), `askAnswered` (on `asks` resolution) | **R:** `goals`, `initiatives`, `items`, `asks`, `lung.outcome`, `lung.snapshot`. **W:** `initiatives.next_step`, `progress_evidence`, `plan_events` | **1 week parallel:** generated `v_work_register` compared against oversight's session notes | **0 missing threads, 0 stale blockers, 0 self-asserted evidence** across all active initiatives over the agreed comparison window | `code.land` / state projection (`agent`). Needs **D-ORD1** (initial `goals` weights/priorities) | Hand-writing and manually updating the work register in prose/chat |
| **2** | **Report to the owner & escalate** (Duty 12) | `LungSpec.StewardReport` (new, `0053` duty 10), `vbm-card` (`asks`, `ask_answers`), `Gateway` (`decisions.v1`, Telegram `Away`) | `outcomeWake`, `reportWake` (delayed `pgmq` message), `askOpened` | **R:** `scoreboard_floors`, `health_readings`, `lung.outcome`, `steward_cursors`, `asks`. **W:** `steward_reports`, `steward_cursors.last_reported_at`, `asks` (7-part `DecisionCard`) | **Shadow digest:** steward writes draft `StewardReport` + `DecisionCard`s to `steward_shadow_proposals`; oversight reviews before forwarding | **100% scoreboard-first formatting, 0 duplicate reports when nothing changed, 0 re-asked open `asks`** | `decision.escalate` (`agent` always autonomous). Needs **D-CHAN1** (preferred owner channel & `card_budget` / `silence_default`) | Manually assembling daily status summaries and tracking open owner questions in head/docs |
| **3** | **Feed the queue** (Duty 2: submit ready disjoint items, resubmit unblocked chains) | `LungSpec.StewardPlan`, `LungSpec.Backlog`, `LungSpec.Pace`, `vbm-dispatcher` (`freeSlots` view) | `outcomeWake` (landed item unblocks `item_deps`), `wakeHint` (`lung_ready`), delayed `timerWake` | **R:** `items`, `item_deps`, `cross_project_deps`, `initiatives`, `charters`, `lung.snapshot`, `allowance_ledger`, `steward_cursors`. **W:** `lung.send` (`pool`), `items.status`, `steward_cursors`, `plan_events` | **Shadow feeding (Slice 0):** `StewardPlan.plan` writes proposed `submit` / `plan` / `quiet` to `steward_shadow_proposals` -> oversight compares | **0 idle-capacity-with-ready-backlog hours, 0 file-key conflicts, 0 over-budget submissions, ≥ agreed agreement rate** with oversight's tranches (and **0 missed must-asks** per `0081`) | `queue.manage` (`agent` up to `cut = 2`). Needs **D-SOAK1** (soak length & initial `cap`) | Running `pool/task` by hand, polling `lung-queue snapshot`, manually re-submitting dependent chains |
| **4** | **Watch outcomes & triage blocks** (Duty 3: 1x infra retry, circuit stop, open investigation item) | `LungSpec.BlockDigest`, `LungSpec.Requeue`, `LungSpec.Pace.circuit`, `LungSpec.SelfHealing` (investigation items), `vbm-impact` | `outcomeWake` (where `outcome = blocked`), `telemetryAlert` (inbox item from `TelemetrySink`) | **R:** `lung.outcome` (cursor `(at, msg_id)`), `lung.original`, `steward_cursors`. **W:** `lung.send` (`-retry` or investigation item), `asks` (`circuitOpen`), `steward_cursors` | **Shadow triage:** steward proposes `--requeue` vs. `circuitOpen` vs. investigation brief; oversight executes | **0 double-retries (`-retry` never retried), 100% circuit-stop accuracy on 2 identical blocks, 0 missed `fuse`/`unpriced` escalations** | `queue.manage` (`agent` for 1x infra retry + `circuitOpen` stop; `human` when circuit opens). Needs **D-SOAK1** | Running `lung-queue blocks --requeue` by hand, diagnosing `runFailed` / `providerStall` loops manually |
| **5** | **Monitor cost, quotas & provider failover** (Duty 11) | `LungSpec.Allowance` + `AllowanceLedger` (`0071`), `LungSpec.ProviderProfile` + `Failover.choose` (`0072` Am. + `fallbacks.md`), `CallProgress` | `allowanceLow` / `providerFailure` inbox item, `claim` / `run` boundary resolution | **R:** `allowance_ledger`, `charters.provider_profile`, `OPENROUTER_TRACES` / `modelCall` discrepancy. **W:** `allowance_ledger` (`reserve`/`settle`/`drift` via CAS), `provider_switch` journal event | **Shadow failover:** `Failover.choose` logs `would_switch` on persistent failure or below-floor allowance without switching active route | **0 over-allowance claims (`admit_bound`), 0 unnecessary primary switches on transient errors, 100% discrepancy detection** | `model.switch` / `spend.extend` (`agent` below fuse; `floor-cap` routes `spend.overCap` to `human`). Needs **D-OR2** (fuses & floors per allowance) | Manually running `roll-host.sh --profile-jq` across 5 hosts on provider outages (`fallbacks.md` §7) |
| **6** | **Triage red `main` & branch/kept-patch rescue** (Duties 4 & 9) | `LungSpec.ImpactOutcomes` (`red_main`, `reverted`), `StewardPlan` rescue action, `vbm-impact` | `redMainWake` (from Tier 1 / RC failure event), `landRefusedWake` (exit 12 non-protected / `unableToReview`) | **R:** `outcomes`, `git` plumbing (`origin/main`, `.land/land-ledger`), kept patches. **W:** `lung.send` (revert/fix/rescue item), `impact_outcome` (`harmful`), `asks` (if discarding unmerged work) | **Shadow rescue/revert:** steward prepares revert/rescue brief and proposes it to oversight before `lung.send` | **0 false reverts, 0 lost unmerged patches, 100% `impact_outcome` emission on `red_main`/`reverted`** | `code.land` (`agent` for `git revert` + fix item; `floor-unrecoverable` for deleting unmerged work -> `human`) | Manually checking `git log`, running `git revert` by hand, rescuing kept patches |
| **7** | **Keep host & repo hygiene** (Duty 10 — non-secret parts only) | `LungSpec.ScopeSweep`, `identities` & `host_profiles` in Postgres (`0080`), `repo-cache` pruning | `hygieneWake` (delayed inbox message or disk-pressure event) | **R:** `host_profiles`, `identities`, `projects` (`status = archived`), host unit/disk state. **W:** `systemctl --user stop` (orphan `lung-*.scope`), scratch cleanup, `host_profiles.updated_at` | **Dry-run sweep:** steward logs which orphan scopes / merged worktrees / stale caches it would prune | **0 active-worker kills, 0 data-loss incidents** across sweeps | `host.roll` / `profile.edit` (`agent` for orphan scopes & merged worktrees; **`floor-credential`** keeps secrets/OAuth/SSH with `human`) | Manually cleaning scratch clones, `mesh.json`, and orphan scopes across hosts |
| **8** | **Roll hosts** (Duty 5 — local fleet) | `LungSpec.HostRoll` (new, wrapping `scripts/roll-host.sh` over `StatePort`), `vbm-impact` (`host.roll`) | `binaryLandedWake` (emitted when `land-direct` lands a commit touching `spec/` or `impl/`) | **R:** `host_profiles`, `origin/main` SHA, `lung.snapshot`, `health_readings`. **W:** `host_profiles.deployed_sha`, `asks` (roll confirmation card while at `cut = 1`) | **Dry-run + 1-host canary:** steward runs `roll-host.sh --dry-run` and proposes roll `DecisionCard`; oversight approves canary host, then remaining hosts | **0 broken-build rolls, 0 mid-worker binary tears, 100% post-roll `loop.log` & `outcome` health** across canary + fleet rolls | `host.roll` (starts at `cut = 1` -> `human` / `delegate` per roll; earns `agent` after clean canary/health rolls up to `cap`). Needs **D-ROLL1** (`cap` for `host.roll`) | SSHing to 5 hosts to run `scripts/roll-host.sh` and checking `systemctl` / `loop.log` by hand |
| **9** | **Onboard services & additive schema migrations** (Duty 8 — non-secret parts) | `LungSpec.ServiceDecl`, `lung-onboard`, `LungSpec.Migrations` (`state-db` §5.3) | `onboardRequest` inbox item (submitted by owner with `service.json` after provisioning) | **R:** `projects`, `charters`, `schema_migrations`. **W:** `tenants`/`organisations`/`portfolios`/`projects`/`charters`/`project_assignments` rows, additive DDL, Broadcast registration | **Dry-run plan:** `lung-onboard --dry-run` + `lung-telemetry migrate --dry-run` outputs exact plan to oversight | **100% idempotence (re-run = no-op), 0 failed preflight probes, 0 non-additive drops without owner card** | `schema.migrate` (additive dev/staging -> `agent`; non-additive / prod / provisioning -> `human`) | Multi-step manual SQL/Doppler/ClickHouse onboarding runbooks |

---

## 2. What Stays Permanently with the Oversight Agent & Owner (and Why)

Even at full self-governance, lung **never** takes over actions that violate its constitutive safety boundaries (`docs/studies/impact/model.md` §2, `AGENTS.md` "What is protected"). These stay permanently with the **human-facing oversight agent + owner**:

1. **Protected changes (`floor-protected-path`, `floor-rule-meaning` — Duty 6):**
   - Any change to `.land/*`, `scripts/land-direct`, `scripts/protected-paths.txt`, `scripts/tier1.sh`, `scripts/tier1-clean`, signing keys, or `vbm-impact` floor definitions.
   - *Why:* An agent must never be able to weaken or switch off the gate that judges it. The steward prepares the patch and opens a `DecisionCard`; the owner inspects and lands it by hand.
2. **Signed releases (`floor-outside-project`, `floor-unrecoverable`, `floor-credential` — Duty 7):**
   - Cutting and signing public release tags (`land-release --push`) on the host holding the signing key.
   - *Why:* Signing keys never leave the owner's key-holding host, and a published signed tag is unrecoverable for downstream `vendor/` consumers. (The steward *can* prepare the RC branch and run `land-release --rc` checks; the owner signs and pushes.)
3. **Secrets, credentials, and external account provisioning (`floor-credential`, `floor-outside-project` — Duties 8 & 10):**
   - Creating provider workspaces/keys (OpenRouter management key, GitHub App PEM, Cloudflare Secrets Store, Supabase project, Doppler tokens), interactive OAuth device-code logins (`lung-agent auth login`), and rotating SSH/API keys.
   - *Why:* Root secrets never enter a worker or steward sandbox (`0070` Am. C, `0072` §5).
4. **Charters, goals, caps, and irreversible deletions (`floor-rule-meaning`, `floor-commitment`, `floor-unrecoverable` — Duties 8, 9, 11):**
   - Editing project/portfolio/org charters (`Charter.needsOwner`), setting budget envelopes or `autonomy_cap`, raising `LUNG_FUSE_USD` / `spend.overCap`, archiving repositories, non-additive schema drops, or discarding unmerged work.
   - *Why:* Spending real money past hard ceilings and destroying unrecoverable state are constitutive owner authorities.
5. **Portfolio & cross-project judgment (oversight mode):**
   - Even when project stewards run autonomously, the human-facing oversight agent remains in **oversight mode**: reviewing `StewardReport`s, auditing sampled frontier decisions (`auditPass` in `0081`), diagnosing novel failure modes that open circuits, and advising the owner on goal weights and priorities.

### How the Oversight Agent Is Informed (Zero SSH, Zero Log-Grepping)

1. **As an inbox item (`StewardReport` -> owner/oversight identity):**
   - Emitted only when state changed (`StewardReport.due`), formatted **scoreboard first**, then **what changed** (landings, typed blocks, initiative transitions), then **what is open** (ready count, blocked count, open `asks`).
   - Floored actions, open circuits (`Pace.circuit`), and goal proposals arrive as typed **7-part `DecisionCard`s** (`vbm-card`) in `asks`, with one recommended option, worst consequence in plain words, and one-tap controls.
2. **As a live UI view (`docs/studies/shared-ui/gateway.md`):**
   - `fleet.v1` (live portfolio, worker idleness, alerts), `queue.v1` (board & typed block causes), `flight.v1` (reconstructed run record from ClickHouse + R2), `decisions.v1` (open `DecisionCard`s & holds), `backlog.v1` (initiative DAG + `StewardPlan`), `reports.v1` (steward reports + cursors), `costs.v1`, and `health.v1`.
   - Telegram (`Away.surfaced`) pushes urgent `asks`, circuit breaks, and failures only when away, with inline buttons wired to `answer_decision`.

---

## 3. Risks and Controls

| Risk | How It Fails | Structural Control That Bounds It |
|---|---|---|
| **Steward feeds the queue badly** (submits broken chains, duplicates, or floods a failing gate) | Wastes money (`spent_pico`) and host capacity on items that will all block | 1. **`Pace.circuit` (`StewardPlan`):** stops feeding at **2 consecutive blocks of the same typed kind** and opens an `askOwner(.circuitOpen)` card.<br>2. **`Backlog.ready` + `select_disjoint`:** proved in Lean — never submits an item with unlanded `deps` or overlapping `files` keys.<br>3. **`Charter.mayFeed` + `allowance_ledger` CAS:** refuses feeding when charter budget is exhausted or shared allowance is below floor.<br>4. **Money fuse (`LUNG_FUSE_USD`) + workspace daily limit ($50):** hard per-run and per-day money backstops.<br>5. **Shadow soak first (Slice 0 -> Order 3):** steward proposes without `lung.send` until measured agreement and 0 idle/conflict errors pass. |
| **Steward rolls hosts badly** (rolls a broken binary, tears running workers, or bricks all 5 hosts at once) | Stops the entire local fleet or corrupts running worktrees | 1. **Pre-drain build & binary check (`scripts/roll-host.sh`):** builds `origin/main` in a throwaway worktree and verifies `lung-agent --version` *before* draining `pool.off`.<br>2. **Wait for `pgrep -x lung-work` = 0 + atomic `.prev` rename:** never overwrites a running binary; keeps `<bin>.prev` and `host.json.prev` for instant rollback.<br>3. **Canary-first + `vbm-impact` `cut = 1`:** `host.roll` starts in `human` / `delegate` approval; rolls one canary host and verifies `loop.log` + 1 landed `outcome` before rolling remaining hosts. |
| **Two steward instances of the same identity race** (duplicate reports, double-triage, or duplicate submissions) | Spams the owner or enqueues duplicate work (`0028` allows concurrent instances) | 1. **`steward_cursors` CAS + `pgmq` `idempotency_key`:** `commitStewardPlan` updates `initiatives`, `steward_cursors`, and `pgmq.send` in one Postgres transaction; duplicate `idempotency_key` is a no-op (`lung.sent`).<br>2. **`asks` deduplication:** steward reads open `asks` before proposing (`StewardPlan` never re-asks an open question). |
| **Autonomy creeps upward without real evidence** (rubber-stamping or self-grading) | Steward/agent takes risky actions without asking | 1. **Constitutive floors (`floor_survives_learning`):** protected paths, credentials, unrecoverable acts, over-cap spend, and rule/charter edits are permanently `human`.<br>2. **Independent outcome recorder (`recorder_id ≠ acting_agent`):** an acting agent can never mark its own decision `clean`; `red_main`/`reverted` emits `harmful` and drops `cut` immediately.<br>3. **Rubber-stamp & delegate guards:** fast batch-accepts (`rubber_stamped = true`) and `delegate` answers (`delegate_never_frontier`) never increment `streak`.<br>4. **Kill switch (`impact_shadow_all`):** immediately returns all routing to `human`. |
| **Shared Postgres unreachable** | Steward or worker cannot read state or `steward_cursors` | **Fail closed (`0080`):** waits and refuses to act; never falls back to host-local files or stale caches. |

---

## 4. What the Owner Must Decide

Grouped by when each decision blocks the handover:

### Needed Immediately (Unblocks Slice 0: Live Register + Shadow Feeding)
1. **`D-ORD1` (Initial Goals & Weights):** Confirm the initial `goals` rows (e.g., `F1`–`F4` from `docs/theory/stewardship.md`, plus Loamis cloud parity) and their priority order/weights so `initiatives` and `v_work_register` rank work as the owner intends.
2. **`D-CHAN1` (Owner Channel, Card Budget & Silence Default):** Confirm which channel(s) receive `StewardReport` and `DecisionCard`s (shared UI `decisions.v1` + Telegram), set `card_budget` (max open unbatched cards), and confirm `silence_default` (`wait` vs. `decline_and_park`).
3. **`D-SOAK1` (Shadow Soak Graduation Criterion):** Agree on the exact measured criterion to promote queue-feeding (Duty 2) and block-triage (Duty 3) from shadow to autonomous (e.g. minimum rated wakes/decisions, agreement rate, **0 missed must-asks**, **0 idle-capacity-with-ready-backlog hours**).

### Needed Before Order 5–8 (Allowances, Autonomy Caps, & Host Rolling)
4. **`D-OR2` (Per-Project Fuses, Allowance Floors & Daily Ceilings):** Confirm per-project `fuse_pico`, `wall_seconds`, and allowance `floor`s (`0071` / `0072` Addendum) for `lung`, `vbm`, `loamis`, and `co-opt`.
5. **`D-IMP1` (Initial `autonomy_cap` per Action Class):** Set the maximum `cap` (`0..3`) for `code.land`, `queue.manage`, `schema.migrate` (additive), `host.roll` (`D-ROLL1`), and `profile.edit` (non-rule tuning).
6. **`D-UI1` (Journal Read Access & Retention):** Decide who may read raw journals/prompts in `chat.v1` / `flight.v1` (owner/oversight only vs. project admins) and set ClickHouse `ttl_days` / R2 journal retention (`D-RET1` in `cloud-parity/slices.md`).

### Needed Before Cloud Cutover & Second Service (`Loamis` -> `co-opt`)
7. **`D-CLOUD0` (Cloud Provisioning Inputs from `0070` / `cloud-parity/slices.md` S0):** Provide/confirm the 5 provisioning items (`D-CH1` ClickHouse user & right-sizing, `D-CF1` Cloudflare account & token, `D-SB1` Supabase project ref, `D-OR1` OpenRouter factory workspace & management key, `D-GH1` GitHub App on `Loamis`).
8. **`D-COOPT1` (`co-opt` Onboarding Declaration):** Answer the 8 `co-opt` questions in `docs/studies/cloud-parity/onboarding.md` §4 before running `lung-onboard co-opt.json`.
