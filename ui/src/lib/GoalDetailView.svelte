<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    type GoalDetailData,
    type GoalDetailInitiative,
    type GoalOverviewRow,
    type InitiativeRow,
  } from "./gateway";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import IncidentDrawer from "./IncidentDrawer.svelte";
  import { shortTaskTitle } from "./taskTitle";
  import { completionPct, formatCompletionSummary, formatKrTarget, formatKrValue, formatNextStep, krStatusClass } from "./okr";

  let {
    client,
    goalId,
    summary = null,
    onBack,
    onRefresh,
    onAskSteward,
  }: {
    client: GatewayClient;
    goalId: string;
    summary?: GoalOverviewRow | null;
    onBack: () => void;
    onRefresh: () => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let detail = $state.raw<GoalDetailData | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);

  let selectedInitiative = $state<InitiativeRow | null>(null);
  let selectedAskId = $state<string | null>(null);
  let selectedItemId = $state<string | null>(null);
  let showAllWaiting = $state(false);

  async function loadDetail(id: string) {
    loading = true;
    loadError = null;
    try {
      const res = await client.goalDetail(id);
      detail = res.data;
    } catch (err) {
      loadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      loading = false;
    }
  }

  $effect(() => {
    const id = goalId;
    detail = null;
    if (!id) return;
    void loadDetail(id);
  });

  function iniBadgeClass(status: string): string {
    if (status === "completed" || status === "landed" || status === "done") return "ready";
    if (status === "active" || status === "in_progress" || status === "claimed") return "running";
    if (status === "blocked" || status === "parked" || status === "abandoned") return "blocked";
    return "warn";
  }

  function openInitiative(ini: GoalDetailInitiative) {
    selectedAskId = null;
    selectedItemId = null;
    const goalSlug = detail?.goal.slug ?? summary?.slug ?? null;
    selectedInitiative = {
      slug: ini.slug,
      goal_slug: goalSlug === "unassigned" ? null : goalSlug,
      title: ini.title,
      status: ini.status,
      next_step: ini.next_step,
      waits_on: ini.waiting_on_kind === "none" ? "" : ini.waiting_on_kind,
      priority: ini.priority,
    };
  }

  function openItem(itemId: string) {
    selectedInitiative = null;
    selectedAskId = null;
    selectedItemId = itemId;
  }

  const headerGoal = $derived(detail?.goal ?? summary);
  const headerAlloc = $derived(detail?.allocation ?? summary?.allocation ?? null);
  const headerKeyResults = $derived(detail?.key_results ?? summary?.key_results ?? []);
  const headerSplit = $derived(detail?.items_split ?? summary?.items_split ?? null);
  const activeWaitingItems = $derived((detail?.waiting_items ?? []).filter((item) => item.status !== "blocked"));
  const historicalBlockedItems = $derived.by(() => {
    if (!detail) return [];
    if (detail.blocked_items.length > 0) return detail.blocked_items;
    return detail.waiting_items.filter((item) => item.status === "blocked");
  });
</script>

<div class="detail-stack">
  <div class="breadcrumb-bar">
    <button type="button" class="btn-ghost btn-sm" onclick={onBack}>
      ← Goals &amp; Priorities
    </button>
    {#if headerGoal}
      <span class="muted mono">{headerGoal.slug}</span>
    {/if}
  </div>

  {#if loadError}
    <div class="banner-error" role="alert">{loadError}</div>
  {/if}

  {#if headerGoal}
    <section class="panel" aria-label="Goal header">
      <div class="panel-head">
        <div class="goal-head-main">
          <div class="badge-row">
            <span class="prio-badge">P{headerGoal.priority}</span>
            <span class="badge mono">{headerGoal.slug}</span>
            {#if headerGoal.horizon}
              <span class="badge">{headerGoal.horizon}</span>
            {/if}
          </div>
          <h2>{headerGoal.title}</h2>
          {#if headerGoal.metric}
            <p class="goal-metric"><span class="muted">Metric:</span> {headerGoal.metric}</p>
          {:else}
            <p class="goal-metric muted">No completion metric set.</p>
          {/if}
          {#if headerKeyResults.length > 0}
            <div class="kr-pills" aria-label="Key Results">
              {#each headerKeyResults as kr (kr.kr_id)}
                <span
                  class="badge kr-pill {krStatusClass(kr.status)}"
                  title={`${kr.label}: ${formatKrValue(kr.current, kr.unit)} vs target ${formatKrTarget(kr)} (${kr.status})`}
                >
                  <span class="kr-label">{kr.label}</span>
                  <strong class="mono">{formatKrValue(kr.current, kr.unit)}</strong>
                  <span class="kr-sep">/</span>
                  <span class="mono">{formatKrTarget(kr)}</span>
                </span>
              {/each}
            </div>
          {/if}
          {#if headerSplit}
            {@const goalDonePct = completionPct(headerSplit)}
            <div class="goal-completion">
              <div class="goal-completion-head">
                <span class="muted">Completion</span>
                <span class="kpi-progress mono">{formatCompletionSummary(headerSplit)} ({goalDonePct}%)</span>
              </div>
              <div class="completion-bar" aria-label={`${formatCompletionSummary(headerSplit)} (${goalDonePct}%)`}>
                <div class="completion-bar-fill" style={`width: ${goalDonePct}%`}></div>
              </div>
            </div>
          {/if}
        </div>
        {#if headerAlloc}
          <div class="alloc-summary">
            <div class="alloc-stat">
              <span class="muted">Active workers</span>
              <strong>{headerAlloc.active_workers}</strong>
            </div>
            <div class="alloc-stat">
              <span class="muted">Queued</span>
              <strong>{headerAlloc.queued_items}</strong>
            </div>
            <div class="alloc-stat">
              <span class="muted">Spend (24h)</span>
              <strong class="mono">{formatPicoUsd(headerAlloc.spend_24h_pico)}</strong>
            </div>
            <div class="alloc-stat">
              <span class="muted">Spend (7d)</span>
              <strong class="mono">{formatPicoUsd(headerAlloc.spend_7d_pico)}</strong>
            </div>
          </div>
        {/if}
      </div>
    </section>
  {/if}

  {#if loading && !detail}
    <section class="panel"><p class="muted">Loading goal details…</p></section>
  {:else if detail}
    <section class="panel" aria-label="Initiatives under this priority">
      <div class="panel-head">
        <div>
          <h2>Initiatives</h2>
          <p class="muted">Active and planned initiatives advancing this priority. Click any row to inspect.</p>
        </div>
        <span class="muted">{detail.initiatives.length} total</span>
      </div>
      {#if detail.initiatives.length === 0}
        <p class="muted">No initiatives linked to this priority yet.</p>
      {:else}
        <ul class="detail-list">
          {#each detail.initiatives as ini (ini.initiative_id)}
            {@const iniDonePct = completionPct(ini.items_split)}
            {@const nextLabel = formatNextStep(ini.next_step)}
            <li>
              <button type="button" class="detail-row" onclick={() => openInitiative(ini)}>
                <div class="row-left">
                  <span class="badge {iniBadgeClass(ini.status)}">{ini.status}</span>
                  <div class="row-text">
                    <div class="row-title">{ini.title}</div>
                    <div class="muted mono">{ini.slug} · p{ini.priority}</div>
                    <div class="ini-progress-wrap">
                      <span class="muted mono">{formatCompletionSummary(ini.items_split)}</span>
                      <span class="completion-bar ini-bar" aria-hidden="true">
                        <span class="completion-bar-fill" style={`width: ${iniDonePct}%`}></span>
                      </span>
                    </div>
                  </div>
                </div>
                <div class="row-right muted">
                  {#if nextLabel}
                    <span>Next: <strong class="next-val">{nextLabel}</strong></span>
                  {/if}
                  {#if ini.waiting_on_kind && ini.waiting_on_kind !== "none"}
                    <span class="badge warn">waiting: {ini.waiting_on_kind}</span>
                  {/if}
                </div>
              </button>
            </li>
          {/each}
        </ul>
      {/if}
    </section>

    <section class="panel" aria-label="In-flight work for this priority">
      <div class="panel-head">
        <div>
          <h2>In-Flight Work</h2>
          <p class="muted">Workers currently executing tasks under this priority.</p>
        </div>
        <span class="muted">{detail.in_flight.length} running</span>
      </div>
      {#if detail.in_flight.length === 0}
        <p class="muted">No workers currently running for this priority.</p>
      {:else}
        <ul class="detail-list">
          {#each detail.in_flight as item (item.item_id)}
            <li>
              <button type="button" class="detail-row" onclick={() => openItem(item.item_id)}>
                <div class="row-left">
                  <span class="badge running">{item.host || "worker"}</span>
                  <span class="one-line">{shortTaskTitle(item.title) || item.slug}</span>
                </div>
                <div class="row-right muted mono">
                  <span>{formatDuration(item.age_seconds)}</span>
                </div>
              </button>
            </li>
          {/each}
        </ul>
      {/if}
    </section>

    <section class="panel" aria-label="Waiting and ready work for this priority">
      <div class="panel-head">
        <div>
          <h2>Waiting &amp; Ready Work</h2>
          <p class="muted">Active pending, ready, and draft work with upstream and downstream causality.</p>
        </div>
        <span class="muted">{activeWaitingItems.length} items</span>
      </div>
      {#if activeWaitingItems.length === 0}
        <p class="muted">No active waiting or ready items queued under this priority.</p>
      {:else}
        <ul class="detail-list">
          {#each (showAllWaiting ? activeWaitingItems : activeWaitingItems.slice(0, 5)) as item (item.item_id)}
            <li class="waiting-card">
              <button type="button" class="waiting-head" onclick={() => openItem(item.item_id)}>
                <span class="row-left">
                  <span class="badge {iniBadgeClass(item.status)}">{item.status}</span>
                  <span class="one-line">{shortTaskTitle(item.title) || item.slug}</span>
                </span>
                <span class="muted mono">{item.slug} · p{item.priority}</span>
              </button>
              {#if item.rests_on.length > 0 || item.unlocks.length > 0}
                <div class="causality-rows">
                  {#if item.rests_on.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Rests on</span>
                      <div class="chip-wrap">
                        {#each item.rests_on as dep (dep.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(dep.item_id)}
                            title={shortTaskTitle(dep.title) || dep.slug}
                          >
                            <span class="badge {iniBadgeClass(dep.status)}">{dep.status}</span>
                            <span class="chip-title">{shortTaskTitle(dep.title) || dep.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                  {#if item.unlocks.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Unlocks</span>
                      <div class="chip-wrap">
                        {#each item.unlocks as ds (ds.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(ds.item_id)}
                            title={shortTaskTitle(ds.title) || ds.slug}
                          >
                            <span class="badge {iniBadgeClass(ds.status)}">{ds.status}</span>
                            <span class="chip-title">{shortTaskTitle(ds.title) || ds.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                </div>
              {/if}
            </li>
          {/each}
        </ul>
        {#if activeWaitingItems.length > 5}
          <div class="pager">
            <span class="muted">Showing {showAllWaiting ? activeWaitingItems.length : 5} of {activeWaitingItems.length} next items</span>
            <button type="button" class="btn-ghost btn-sm" onclick={() => (showAllWaiting = !showAllWaiting)}>
              {showAllWaiting ? "Show top 5" : `Show all ${activeWaitingItems.length}`}
            </button>
          </div>
        {/if}
      {/if}
    </section>

    {#if historicalBlockedItems.length > 0}
      <details class="blocked-disclosure">
        <summary class="blocked-disclosure-summary">
          <span><strong>Historical Blocked Items</strong> · {historicalBlockedItems.length} older blocked items (not active work)</span>
          <span class="muted">Click to inspect</span>
        </summary>
      <section class="panel" aria-label="Historical blocked items for this priority">
        <div class="panel-head">
          <div>
            <h2>Historical Blocked Items</h2>
            <p class="muted">Previously blocked work items separated from active waiting &amp; ready queues.</p>
          </div>
          <span class="badge failure">{historicalBlockedItems.length} blocked</span>
        </div>
        <ul class="detail-list">
          {#each historicalBlockedItems as item (item.item_id)}
            <li class="waiting-card">
              <button type="button" class="waiting-head" onclick={() => openItem(item.item_id)}>
                <span class="row-left">
                  <span class="badge {iniBadgeClass(item.status)}">{item.status}</span>
                  <span class="one-line">{shortTaskTitle(item.title) || item.slug}</span>
                </span>
                <span class="muted mono">{item.slug} · p{item.priority}</span>
              </button>
              {#if item.rests_on.length > 0 || item.unlocks.length > 0}
                <div class="causality-rows">
                  {#if item.rests_on.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Rests on</span>
                      <div class="chip-wrap">
                        {#each item.rests_on as dep (dep.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(dep.item_id)}
                            title={shortTaskTitle(dep.title) || dep.slug}
                          >
                            <span class="badge {iniBadgeClass(dep.status)}">{dep.status}</span>
                            <span class="chip-title">{shortTaskTitle(dep.title) || dep.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                  {#if item.unlocks.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Unlocks</span>
                      <div class="chip-wrap">
                        {#each item.unlocks as ds (ds.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(ds.item_id)}
                            title={shortTaskTitle(ds.title) || ds.slug}
                          >
                            <span class="badge {iniBadgeClass(ds.status)}">{ds.status}</span>
                            <span class="chip-title">{shortTaskTitle(ds.title) || ds.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                </div>
              {/if}
            </li>
          {/each}
        </ul>
      </section>
      </details>
    {/if}
  {/if}
</div>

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
    if (goalId) await loadDetail(goalId);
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
  .detail-stack {
    display: grid;
    gap: 18px;
    min-width: 0;
  }
  .breadcrumb-bar {
    display: flex;
    align-items: center;
    gap: 12px;
    flex-wrap: wrap;
  }
  .goal-head-main {
    display: grid;
    gap: 6px;
    min-width: 0;
    flex: 1 1 340px;
  }
  .badge-row {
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
  .goal-metric {
    margin: 0;
    font-size: 13px;
    line-height: 1.45;
  }
  .alloc-summary {
    display: flex;
    gap: 16px;
    flex-wrap: wrap;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 14px;
  }
  .alloc-stat {
    display: grid;
    gap: 2px;
    font-size: 12px;
  }
  .alloc-stat strong {
    font-size: 15px;
    color: var(--lung-text);
  }
  .detail-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .detail-row {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 12px;
    flex-wrap: wrap;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    cursor: pointer;
    font-weight: 500;
    min-width: 0;
  }
  .detail-row:hover {
    border-color: var(--lung-accent);
  }
  .row-left {
    display: flex;
    align-items: center;
    gap: 10px;
    min-width: 0;
    flex: 1 1 240px;
  }
  .row-text {
    display: grid;
    gap: 2px;
    min-width: 0;
  }
  .row-title {
    font-weight: 600;
    font-size: 13px;
  }
  .one-line {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    min-width: 0;
  }
  .row-right {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
    font-size: 12px;
  }
  .next-val {
    color: var(--lung-text);
  }
  .waiting-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .waiting-head {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
    background: transparent;
    border: 0;
    padding: 0;
    color: var(--lung-text);
    font: inherit;
    font-weight: 500;
    text-align: left;
    cursor: pointer;
    min-width: 0;
  }
  .waiting-head:hover .one-line {
    color: var(--lung-accent);
  }
  .causality-rows {
    display: grid;
    gap: 6px;
    padding-top: 6px;
    border-top: 1px solid var(--lung-border);
  }
  .causality-group {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }
  .causality-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--lung-text-muted);
    min-width: 64px;
  }
  .chip-wrap {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
    min-width: 0;
  }
  .dep-chip {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 3px 8px;
    font-size: 12px;
    font-weight: 500;
    cursor: pointer;
    max-width: 100%;
  }
  .dep-chip:hover {
    border-color: var(--lung-accent);
  }
  .chip-title {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    max-width: 220px;
  }
  .kr-pills {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    margin-top: 2px;
  }
  .kr-pill {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    font-size: 11px;
    padding: 3px 9px;
  }
  .kr-label {
    font-weight: 500;
  }
  .kr-sep {
    opacity: 0.65;
  }
  .goal-completion {
    display: grid;
    gap: 4px;
    margin-top: 4px;
    max-width: 380px;
  }
  .goal-completion-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
    font-size: 12px;
  }
  .completion-bar {
    width: 100%;
    height: 4px;
    border-radius: 999px;
    background: var(--lung-bg);
    overflow: hidden;
  }
  .completion-bar-fill {
    display: block;
    height: 100%;
    background: var(--lung-semantic-progress);
  }
  .ini-progress-wrap {
    display: flex;
    align-items: center;
    gap: 8px;
    margin-top: 2px;
    font-size: 11px;
  }
  .ini-bar {
    width: 84px;
    height: 3px;
  }
  .blocked-disclosure {
    display: grid;
    gap: 10px;
  }
  .blocked-disclosure-summary {
    cursor: pointer;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 12px;
    padding: 12px 16px;
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    font-size: 13px;
    color: var(--lung-text);
    list-style: none;
  }
</style>
