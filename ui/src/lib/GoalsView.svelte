<script lang="ts">
  import {
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    type GoalInitiativeSummary,
    type GoalOverviewRow,
    type GoalsViewData,
    type InitiativeRow,
  } from "./gateway";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import { formatNextStep } from "./okr";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import IncidentDrawer from "./IncidentDrawer.svelte";

  let {
    client,
    data,
    onRefresh,
    onAskSteward,
    onSelectGoal,
  }: {
    client: GatewayClient;
    data: GoalsViewData | null;
    onRefresh: () => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
    onSelectGoal?: (goal: GoalOverviewRow) => void;
  } = $props();

  let busyGoalId = $state<string | null>(null);
  let confirmDeleteId = $state<string | null>(null);
  let actionError = $state<string | null>(null);

  let editorOpen = $state(false);
  let editingExisting = $state(false);
  let formSlug = $state("");
  let formTitle = $state("");
  let formMetric = $state("");
  let formHorizon = $state("");
  let formPriority = $state(0);
  let formProjectId = $state("");
  let savingForm = $state(false);
  let formError = $state<string | null>(null);

  let selectedInitiative = $state<InitiativeRow | null>(null);
  let selectedAskId = $state<string | null>(null);
  let selectedItemId = $state<string | null>(null);

  const sortedGoals = $derived.by(() => {
    const list = [...(data?.goals ?? [])];
    list.sort((a, b) => a.priority - b.priority || a.slug.localeCompare(b.slug));
    return list;
  });

  const totals = $derived.by(() => {
    let spend24h = 0n;
    let spend7d = 0n;
    let workers = 0;
    let queued = 0;
    for (const g of sortedGoals) {
      spend24h += BigInt(g.allocation.spend_24h_pico);
      spend7d += BigInt(g.allocation.spend_7d_pico);
      workers += g.allocation.active_workers;
      queued += g.allocation.queued_items;
    }
    return { spend24h, spend7d, workers, queued };
  });

  function sharePercent(g: GoalOverviewRow): number {
    if (totals.workers > 0) {
      return Math.round((g.allocation.active_workers / totals.workers) * 100);
    }
    if (totals.spend7d > 0n) {
      return Number((BigInt(g.allocation.spend_7d_pico) * 100n) / totals.spend7d);
    }
    if (totals.queued > 0) {
      return Math.round((g.allocation.queued_items / totals.queued) * 100);
    }
    return sortedGoals.length > 0 ? Math.round(100 / sortedGoals.length) : 0;
  }

  function statusEntries(byStatus: Record<string, number>): Array<[string, number]> {
    return Object.entries(byStatus)
      .filter(([, count]) => count > 0)
      .sort(([a], [b]) => a.localeCompare(b));
  }

  function iniBadgeClass(status: string): string {
    if (status === "completed" || status === "landed" || status === "done") return "ready";
    if (status === "active" || status === "in_progress") return "running";
    if (status === "blocked" || status === "parked" || status === "abandoned") return "blocked";
    return "warn";
  }

  function openNewModal() {
    editingExisting = false;
    formSlug = "";
    formTitle = "";
    formMetric = "";
    formHorizon = "";
    const maxPrio = sortedGoals.reduce((m, g) => Math.max(m, g.priority), -1);
    formPriority = maxPrio + 1;
    formProjectId = sortedGoals[0]?.project_id ?? "";
    formError = null;
    editorOpen = true;
  }

  function openEditModal(g: GoalOverviewRow) {
    editingExisting = true;
    formSlug = g.slug;
    formTitle = g.title;
    formMetric = g.metric;
    formHorizon = g.horizon;
    formPriority = g.priority;
    formProjectId = g.project_id;
    formError = null;
    editorOpen = true;
  }

  function closeModal() {
    if (savingForm) return;
    editorOpen = false;
    formError = null;
  }

  async function saveForm(e: SubmitEvent) {
    e.preventDefault();
    const slug = formSlug.trim();
    const title = formTitle.trim();
    if (!slug) {
      formError = "Slug is required.";
      return;
    }
    if (!title) {
      formError = "Title is required.";
      return;
    }
    const prio = Number(formPriority);
    if (!Number.isInteger(prio) || prio < 0) {
      formError = "Priority must be a non-negative integer.";
      return;
    }
    savingForm = true;
    formError = null;
    try {
      await client.upsertGoal({
        slug,
        title,
        metric: formMetric.trim(),
        horizon: formHorizon.trim(),
        priority: prio,
        ...(formProjectId.trim() ? { project_id: formProjectId.trim() } : {}),
      });
      editorOpen = false;
      await onRefresh();
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      savingForm = false;
    }
  }

  async function moveGoal(idx: number, delta: -1 | 1) {
    const targetIdx = idx + delta;
    if (targetIdx < 0 || targetIdx >= sortedGoals.length) return;
    const current = sortedGoals[idx];
    const neighbor = sortedGoals[targetIdx];
    busyGoalId = current.goal_id;
    actionError = null;
    try {
      if (current.priority === neighbor.priority) {
        const nextPrio = delta < 0 ? Math.max(0, current.priority - 1) : current.priority + 1;
        await client.reorderGoal(current.goal_id, nextPrio);
      } else {
        await Promise.all([
          client.reorderGoal(current.goal_id, neighbor.priority),
          client.reorderGoal(neighbor.goal_id, current.priority),
        ]);
      }
      await onRefresh();
    } catch (err) {
      actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busyGoalId = null;
    }
  }

  async function confirmDelete(g: GoalOverviewRow) {
    busyGoalId = g.goal_id;
    actionError = null;
    try {
      await client.deleteGoal(g.goal_id);
      confirmDeleteId = null;
      await onRefresh();
    } catch (err) {
      actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busyGoalId = null;
    }
  }

  function openInitiative(goalSlug: string, ini: GoalInitiativeSummary) {
    selectedAskId = null;
    selectedItemId = null;
    selectedInitiative = {
      slug: ini.slug,
      goal_slug: goalSlug === "unassigned" ? null : goalSlug,
      title: ini.title,
      status: ini.status,
      next_step: ini.next_step,
      waits_on: "",
      priority: ini.priority,
    };
  }
</script>

<section class="panel" aria-label="Goals and priorities">
  <div class="panel-head">
    <div>
      <h2>Goals &amp; Priorities</h2>
      <p class="muted">
        Why the fleet is working: north-star goals ordered by priority, resource dedication, and linked initiatives.
      </p>
    </div>
    <div class="head-actions">
      <div class="summary-pills muted">
        <span>{sortedGoals.length} goals</span>
        <span>· {totals.workers} active workers</span>
        <span>· {formatPicoUsd(totals.spend24h.toString())} (24h)</span>
        <span>· {formatPicoUsd(totals.spend7d.toString())} (7d)</span>
      </div>
      <button type="button" onclick={openNewModal}>+ New Goal</button>
    </div>
  </div>

  {#if actionError}
    <div class="banner-error" role="alert">{actionError}</div>
  {/if}

  {#if !data}
    <p class="muted">Loading goals and priorities…</p>
  {:else if sortedGoals.length === 0}
    <div class="empty-state">
      <p class="muted">No goals defined yet. Add a goal to steer initiative and worker allocation.</p>
      <button type="button" onclick={openNewModal}>+ New Goal</button>
    </div>
  {:else}
    <div class="goals-list">
      {#each sortedGoals as goal, idx (goal.goal_id)}
        {@const pct = sharePercent(goal)}
        {@const isBusy = busyGoalId === goal.goal_id}
        <article class="goal-card">
          <div class="goal-top">
            <div class="goal-identity">
              <div class="goal-badges">
                <span class="prio-badge">P{goal.priority}</span>
                <span class="badge mono">{goal.slug}</span>
                {#if goal.horizon}
                  <span class="badge">{goal.horizon}</span>
                {/if}
              </div>
              {#if onSelectGoal}
                <button type="button" class="goal-title-btn" onclick={() => onSelectGoal(goal)}>
                  <h3>{goal.title}</h3>
                </button>
              {:else}
                <h3>{goal.title}</h3>
              {/if}
              {#if goal.metric}
                <p class="goal-metric">
                  <span class="muted">Done looks like:</span> {goal.metric}
                </p>
              {:else}
                <p class="goal-metric muted">No completion metric set.</p>
              {/if}
            </div>

            <div class="goal-controls">
              {#if onSelectGoal}
                <button
                  type="button"
                  class="btn-ghost btn-sm"
                  onclick={() => onSelectGoal(goal)}
                >
                  Open →
                </button>
              {/if}
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => moveGoal(idx, -1)}
                disabled={isBusy || idx === 0}
                title="Promote priority"
              >
                ↑ Promote
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => moveGoal(idx, 1)}
                disabled={isBusy || idx === sortedGoals.length - 1}
                title="Demote priority"
              >
                ↓ Demote
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => openEditModal(goal)}
                disabled={isBusy}
              >
                Edit
              </button>
              {#if confirmDeleteId === goal.goal_id}
                <span class="confirm-row">
                  <button
                    type="button"
                    class="btn-danger btn-sm"
                    onclick={() => confirmDelete(goal)}
                    disabled={isBusy}
                  >
                    {isBusy ? "Removing…" : "Confirm"}
                  </button>
                  <button
                    type="button"
                    class="btn-ghost btn-sm"
                    onclick={() => (confirmDeleteId = null)}
                    disabled={isBusy}
                  >
                    Cancel
                  </button>
                </span>
              {:else}
                <button
                  type="button"
                  class="btn-ghost btn-sm"
                  onclick={() => (confirmDeleteId = goal.goal_id)}
                  disabled={isBusy}
                >
                  Remove
                </button>
              {/if}
            </div>
          </div>

          <div class="alloc-block">
            <div class="alloc-head">
              <span class="alloc-label">Resource dedication</span>
              <span class="alloc-stats">
                <strong>{pct}%</strong> share ·
                <span>{goal.allocation.active_workers} active {goal.allocation.active_workers === 1 ? "worker" : "workers"}</span> ·
                <span>{goal.allocation.queued_items} queued</span> ·
                <span>{formatPicoUsd(goal.allocation.spend_24h_pico)} 24h</span> ·
                <span>{formatPicoUsd(goal.allocation.spend_7d_pico)} 7d</span>
              </span>
            </div>
            <div class="share-track" aria-label={`${pct}% allocation share`}>
              <div class="share-fill" style={`width: ${Math.max(0, Math.min(100, pct))}%`}></div>
            </div>
          </div>

          <div class="initiatives-block">
            <div class="ini-head">
              <span class="alloc-label">Initiatives ({goal.initiatives.total})</span>
              <div class="status-counts">
                {#each statusEntries(goal.initiatives.by_status) as [st, count] (st)}
                  <span class="badge {iniBadgeClass(st)}">{count} {st}</span>
                {/each}
              </div>
            </div>
            {#if goal.initiatives.items.length === 0}
              <p class="muted ini-empty">No initiatives linked to this goal.</p>
            {:else}
              <div class="ini-chips">
                {#each goal.initiatives.items as ini (ini.initiative_id)}
                  <button
                    type="button"
                    class="ini-chip"
                    onclick={() => openInitiative(goal.slug, ini)}
                    title={formatNextStep(ini.next_step) ? `${ini.title} — ${formatNextStep(ini.next_step)}` : ini.title}
                  >
                    <span class="badge {iniBadgeClass(ini.status)}">{ini.status}</span>
                    <span class="ini-chip-title">{ini.title}</span>
                    <span class="muted mono">{ini.slug}</span>
                  </button>
                {/each}
              </div>
            {/if}
          </div>
        </article>
      {/each}
    </div>
  {/if}
</section>

{#if editorOpen}
  <div class="modal-backdrop" role="dialog" aria-modal="true" aria-label={editingExisting ? "Edit goal" : "New goal"}>
    <form class="modal-card" onsubmit={saveForm}>
      <div class="panel-head">
        <h3>{editingExisting ? "Edit Goal" : "New Goal"}</h3>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={closeModal} disabled={savingForm} aria-label="Close">Close</button>
      </div>

      {#if formError}
        <div class="banner-error" role="alert">{formError}</div>
      {/if}

      <label class="field">
        <span>Slug</span>
        <input
          type="text"
          bind:value={formSlug}
          placeholder="e.g. reliable-autonomous-delivery"
          disabled={editingExisting || savingForm}
          required
        />
      </label>

      <label class="field">
        <span>Title (North Star)</span>
        <input
          type="text"
          bind:value={formTitle}
          placeholder="e.g. Reliable autonomous delivery"
          disabled={savingForm}
          required
        />
      </label>

      <label class="field">
        <span>Metric (What "done" looks like)</span>
        <textarea
          rows="2"
          bind:value={formMetric}
          placeholder="e.g. >= 95% first-pass landings with zero manual intervention"
          disabled={savingForm}
        ></textarea>
      </label>

      <div class="field-row">
        <label class="field">
          <span>Horizon</span>
          <input
            type="text"
            bind:value={formHorizon}
            placeholder="e.g. Q2 2026 / ongoing"
            disabled={savingForm}
          />
        </label>

        <label class="field">
          <span>Priority (0 = highest)</span>
          <input
            type="number"
            min="0"
            step="1"
            bind:value={formPriority}
            disabled={savingForm}
            required
          />
        </label>
      </div>

      <div class="modal-actions">
        <button type="button" class="btn-ghost" onclick={closeModal} disabled={savingForm}>Cancel</button>
        <button type="submit" disabled={savingForm}>
          {savingForm ? "Saving…" : editingExisting ? "Save Changes" : "Create Goal"}
        </button>
      </div>
    </form>
  </div>
{/if}

<InitiativeDrawer
  {client}
  slug={selectedInitiative?.slug ?? null}
  summary={selectedInitiative}
  onClose={() => (selectedInitiative = null)}
  onSelectAsk={(askId) => {
    selectedInitiative = null;
    selectedAskId = askId;
  }}
  onSelectItem={(itemId) => {
    selectedInitiative = null;
    selectedItemId = itemId;
  }}
  onAskSteward={(ctx) => {
    selectedInitiative = null;
    onAskSteward(ctx);
  }}
/>

<DecisionDrawer
  {client}
  askId={selectedAskId}
  onClose={() => (selectedAskId = null)}
  onAnswered={async () => {
    await onRefresh();
  }}
  onAskSteward={(ctx) => {
    selectedAskId = null;
    onAskSteward(ctx);
  }}
/>

<IncidentDrawer
  {client}
  itemId={selectedItemId}
  onClose={() => (selectedItemId = null)}
  onAskSteward={(ctx) => {
    selectedItemId = null;
    onAskSteward(ctx);
  }}
/>

<style>
  .head-actions {
    display: flex;
    align-items: center;
    gap: 14px;
    flex-wrap: wrap;
  }
  .summary-pills {
    display: flex;
    gap: 8px;
    flex-wrap: wrap;
    font-size: 13px;
  }
  .goals-list {
    display: grid;
    gap: 16px;
    min-width: 0;
  }
  .goal-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 18px 20px;
    display: grid;
    gap: 14px;
    min-width: 0;
  }
  .goal-top {
    display: flex;
    justify-content: space-between;
    align-items: flex-start;
    gap: 16px;
    flex-wrap: wrap;
  }
  .goal-identity {
    display: grid;
    gap: 6px;
    min-width: 0;
    flex: 1 1 360px;
  }
  .goal-badges {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }
  .prio-badge {
    display: inline-block;
    padding: 2px 8px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 700;
    background: var(--lung-surface-muted);
    color: var(--lung-accent);
    border: 1px solid var(--lung-accent);
  }
  .goal-title-btn {
    background: transparent;
    border: 0;
    padding: 0;
    margin: 0;
    text-align: left;
    color: var(--lung-text);
    cursor: pointer;
  }
  .goal-title-btn:hover h3 {
    color: var(--lung-accent);
  }
  h3 {
    margin: 0;
    font-size: 17px;
    font-weight: 650;
    line-height: 1.3;
  }
  .goal-metric {
    margin: 0;
    font-size: 13px;
    line-height: 1.45;
  }
  .goal-controls {
    display: flex;
    align-items: center;
    gap: 6px;
    flex-wrap: wrap;
  }
  .alloc-block {
    display: grid;
    gap: 6px;
    padding-top: 4px;
    border-top: 1px solid var(--lung-border);
  }
  .alloc-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
    flex-wrap: wrap;
    font-size: 12px;
  }
  .alloc-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--lung-text-muted);
  }
  .alloc-stats {
    color: var(--lung-text-muted);
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
  }
  .alloc-stats strong {
    color: var(--lung-text);
  }
  .share-track {
    width: 100%;
    height: 7px;
    border-radius: 999px;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    overflow: hidden;
  }
  .share-fill {
    height: 100%;
    background: var(--lung-accent);
    border-radius: 999px;
    transition: width 150ms ease;
  }
  .initiatives-block {
    display: grid;
    gap: 8px;
  }
  .ini-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }
  .status-counts {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
  }
  .ini-empty {
    margin: 0;
    font-size: 13px;
  }
  .ini-chips {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
  }
  .ini-chip {
    display: inline-flex;
    align-items: center;
    gap: 8px;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 6px 10px;
    font-size: 12px;
    font-weight: 500;
    cursor: pointer;
    max-width: 100%;
    text-align: left;
  }
  .ini-chip:hover {
    border-color: var(--lung-accent);
  }
  .ini-chip-title {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    max-width: 280px;
  }
  .empty-state {
    display: grid;
    justify-items: start;
    gap: 10px;
  }
  .modal-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: grid;
    place-items: center;
    padding: 20px;
    z-index: 60;
  }
  .modal-card {
    width: min(540px, 100%);
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 20px 22px;
    display: grid;
    gap: 14px;
  }
  .field {
    display: grid;
    gap: 5px;
    font-size: 12px;
    font-weight: 600;
    color: var(--lung-text-muted);
  }
  .field-row {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 12px;
  }
  textarea {
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 7px 10px;
    font-family: inherit;
    font-size: 13px;
    resize: vertical;
  }
  .modal-actions {
    display: flex;
    justify-content: flex-end;
    gap: 8px;
    padding-top: 4px;
  }
  @media (max-width: 640px) {
    .field-row {
      grid-template-columns: 1fr;
    }
  }
</style>
