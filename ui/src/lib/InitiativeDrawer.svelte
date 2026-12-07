<script lang="ts">
  import {
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    sumPico,
    type BacklogEntry,
    type BacklogViewData,
    type InitiativeDetailData,
    type InitiativeRow,
  } from "./gateway";
  import Markdown from "./Markdown.svelte";
  import AnnotationsPanel from "./AnnotationsPanel.svelte";
  import { nextStepBadge } from "./okr";
  import { shortTaskTitle } from "./taskTitle";

  let {
    client,
    slug,
    summary = null,
    onClose,
    onSelectAsk,
    onSelectItem,
    onAskSteward,
    onMutated,
  }: {
    client: GatewayClient;
    slug: string | null;
    summary?: InitiativeRow | null;
    onClose: () => void;
    onSelectAsk?: (askId: string) => void;
    onSelectItem?: (itemId: string) => void;
    onAskSteward?: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
    onMutated?: () => Promise<void> | void;
  } = $props();

  let detail = $state.raw<InitiativeDetailData | null>(null);
  let backlogData = $state.raw<BacklogViewData | null>(null);
  let loading = $state(false);
  let showAllUpNext = $state(false);
  let showAllBlocked = $state(false);
  let showAllCompleted = $state(false);
  let loadError = $state<string | null>(null);
  let totalSpentPico = $state<string | null>(null);
  let editing = $state(false);
  let mutating = $state(false);
  let mutateError = $state<string | null>(null);
  let editTitle = $state("");
  let editSummary = $state("");
  let editPriority = $state(0);

  function startEdit() {
    if (!detail) return;
    editTitle = detail.initiative.title;
    editSummary = detail.initiative.summary;
    editPriority = detail.initiative.priority;
    mutateError = null;
    editing = true;
  }

  async function saveEdit() {
    if (!detail || !slug) return;
    mutating = true;
    mutateError = null;
    try {
      await client.upsertInitiative({
        slug: detail.initiative.slug,
        title: editTitle.trim(),
        goal_id: detail.initiative.goal_slug ?? "",
        summary: editSummary,
        status: (detail.initiative.status as "proposed" | "active" | "paused" | "completed" | "abandoned") || "active",
        priority: Number(editPriority) || 0,
      });
      editing = false;
      const res = await client.initiativeDetail(slug);
      detail = res.data;
      await onMutated?.();
    } catch (err) {
      mutateError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      mutating = false;
    }
  }

  async function changeStatus(nextStatus: "active" | "paused" | "completed" | "abandoned") {
    if (!detail || !slug) return;
    mutating = true;
    mutateError = null;
    try {
      await client.setInitiativeStatus(detail.initiative.slug, nextStatus);
      const res = await client.initiativeDetail(slug);
      detail = res.data;
      await onMutated?.();
    } catch (err) {
      mutateError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      mutating = false;
    }
  }

  $effect(() => {
    const targetSlug = slug;
    detail = null;
    backlogData = null;
    loadError = null;
    totalSpentPico = null;
    if (!targetSlug) return;

    let cancelled = false;
    loading = true;
    Promise.all([
      client.initiativeDetail(targetSlug),
      client.backlog().catch(() => null),
    ])
      .then(async ([res, blRes]) => {
        if (cancelled) return;
        detail = res.data;
        backlogData = blRes?.data ?? null;
        const itemIds = res.data.items.map((it) => it.item_id || it.slug).filter(Boolean);
        if (itemIds.length === 0) {
          totalSpentPico = "0";
          return;
        }
        const details = await Promise.all(
          itemIds.map((id) => client.itemDetail(id).catch(() => null)),
        );
        if (cancelled) return;
        const spends = details
          .map((d) => d?.data.outcome?.spent_pico ?? null)
          .filter((v): v is string => v !== null);
        totalSpentPico = spends.length > 0 ? sumPico(spends) : "0";
      })
      .catch((err) => {
        if (!cancelled) {
          loadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
      })
      .finally(() => {
        if (!cancelled) loading = false;
      });
    return () => {
      cancelled = true;
    };
  });

  const inFlightItems = $derived((detail?.items ?? []).filter((i) => i.status === "running" || i.status === "claimed"));
  const upNextItems = $derived((detail?.items ?? []).filter((i) => i.status === "ready" || i.status === "queued" || i.status === "draft"));
  const blockedItems = $derived((detail?.items ?? []).filter((i) => i.status === "blocked"));
  const completedItems = $derived((detail?.items ?? []).filter((i) => i.status === "landed"));
  const donePct = $derived.by(() => {
    const denom = completedItems.length + inFlightItems.length + upNextItems.length + blockedItems.length;
    return denom > 0 ? Math.round((completedItems.length / denom) * 100) : 0;
  });

  const backlogByKey = $derived.by(() => {
    const map = new Map<string, BacklogEntry>();
    for (const entry of backlogData?.items ?? []) {
      map.set(entry.item_id, entry);
      map.set(entry.slug, entry);
    }
    return map;
  });

  const dagSummary = $derived.by(() => {
    const items = detail?.items ?? [];
    let readyCount = 0;
    let waitingDepsCount = 0;
    let edgeCount = 0;
    for (const it of items) {
      const entry = backlogByKey.get(it.item_id) ?? backlogByKey.get(it.slug);
      if (!entry) continue;
      if (entry.ready_to_dispatch) readyCount++;
      if (entry.unmet_deps.length > 0 && entry.status !== "landed" && entry.status !== "cancelled") {
        waitingDepsCount++;
      }
      edgeCount += entry.deps.length;
    }
    return { readyCount, waitingDepsCount, edgeCount, loaded: backlogData !== null };
  });

  function dagFor(item: { item_id: string; slug: string }): BacklogEntry | null {
    return backlogByKey.get(item.item_id) ?? backlogByKey.get(item.slug) ?? null;
  }

  function statusBadgeClass(status: string): string {
    if (status === "done" || status === "landed" || status === "completed") return "ready";
    if (status === "active" || status === "in_progress" || status === "claimed" || status === "running") return "running";
    if (status === "queued") return "queued";
    if (status === "blocked" || status === "parked" || status === "held") return "blocked";
    return "warn";
  }

  function handleTalkToSteward() {
    if (!onAskSteward || !slug) return;
    const ini = detail?.initiative;
    const title = ini?.title ?? summary?.title ?? slug;
    const goal = ini?.goal_slug ?? summary?.goal_slug ?? null;
    const status = ini?.status ?? summary?.status ?? "unknown";
    const nextStep = ini?.next_step ?? summary?.next_step ?? "";
    const waitsOn = ini?.waiting_on_kind ?? summary?.waits_on ?? "";
    onAskSteward({
      label: `Initiative ${slug}`,
      prompt: `Let's discuss initiative ${slug} ("${title}", status: ${status}${goal ? `, goal: ${goal}` : ""}${nextStep ? `, next step: ${nextStep}` : ""}${waitsOn ? `, waiting on: ${waitsOn}` : ""}).`,
    });
  }
</script>

{#if slug}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Initiative details">
    <div class="drawer">
      <div class="panel-head">
        <div>
          <div class="badge-row">
            <span class="badge {statusBadgeClass(detail?.initiative.status ?? summary?.status ?? '')}">
              {detail?.initiative.status ?? summary?.status ?? "loading"}
            </span>
            <span class="badge">p{detail?.initiative.priority ?? summary?.priority ?? 0}</span>
            {#if detail?.initiative.goal_slug ?? summary?.goal_slug}
              <span class="badge mono">{detail?.initiative.goal_slug ?? summary?.goal_slug}</span>
            {/if}
          </div>
          <h3>{detail?.initiative.title ?? summary?.title ?? slug}</h3>
          <div class="muted mono">{slug}</div>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      {#if loading}
        <p class="muted">Loading initiative details…</p>
      {:else if loadError}
        <div class="banner-error" role="alert">{loadError}</div>
      {/if}

      {#if detail}
        <section class="drawer-section">
          <div class="row-between">
            <div class="section-label">Lifecycle &amp; steering</div>
            <div class="row-actions">
              {#if !editing}
                <button type="button" class="btn-ghost btn-sm" onclick={startEdit} disabled={mutating}>Edit</button>
              {/if}
              {#if detail.initiative.status !== "active"}
                <button type="button" class="btn-sm" onclick={() => changeStatus("active")} disabled={mutating}>Activate</button>
              {/if}
              {#if detail.initiative.status === "active"}
                <button type="button" class="btn-ghost btn-sm" onclick={() => changeStatus("paused")} disabled={mutating}>Pause</button>
              {/if}
              {#if detail.initiative.status !== "completed"}
                <button type="button" class="btn-ghost btn-sm" onclick={() => changeStatus("completed")} disabled={mutating}>Complete</button>
              {/if}
            </div>
          </div>
          {#if mutateError}
            <div class="banner-error" role="alert">{mutateError}</div>
          {/if}
          {#if editing}
            <form class="edit-form" onsubmit={(e) => { e.preventDefault(); void saveEdit(); }}>
              <label>
                <span>Title</span>
                <input type="text" bind:value={editTitle} required disabled={mutating} />
              </label>
              <label>
                <span>Summary</span>
                <textarea rows="3" bind:value={editSummary} disabled={mutating}></textarea>
              </label>
              <label>
                <span>Priority (lower runs first)</span>
                <input type="number" min="0" bind:value={editPriority} disabled={mutating} />
              </label>
              <div class="row-actions">
                <button type="submit" class="btn-sm" disabled={mutating || !editTitle.trim()}>{mutating ? "Saving…" : "Save"}</button>
                <button type="button" class="btn-ghost btn-sm" onclick={() => (editing = false)} disabled={mutating}>Cancel</button>
              </div>
            </form>
          {/if}
        </section>

        {#if detail.initiative.summary}
          <section class="drawer-section">
            <div class="section-label">Goal &amp; summary</div>
            <Markdown text={detail.initiative.summary} class="section-body" />
          </section>
        {/if}

        <AnnotationsPanel {client} targetKind="initiative" targetId={slug} />

        <section class="drawer-section">
          <div class="section-label">Status &amp; next step</div>
          <dl class="detail-kv">
            <dt>Goal</dt>
            <dd class="mono">{detail.initiative.goal_slug ?? "—"}</dd>
            <dt>Status</dt>
            <dd>{detail.initiative.status}</dd>
            <dt>Next step</dt>
            <dd>
              {#if nextStepBadge(detail.initiative.next_step)}
                {@const nb = nextStepBadge(detail.initiative.next_step)!}
                <span class="badge {nb.tone}">{nb.label}</span>
              {:else}
                <span class="muted">—</span>
              {/if}
            </dd>
            {#if detail.initiative.next_step_note}
              <dt>Note</dt>
              <dd><Markdown text={detail.initiative.next_step_note} /></dd>
            {/if}
            <dt>Waiting on</dt>
            <dd>
              {#if detail.initiative.waiting_on_kind === "ask" && detail.initiative.waiting_ask_id && onSelectAsk}
                <button
                  type="button"
                  class="link-btn"
                  onclick={() => onSelectAsk(detail!.initiative.waiting_ask_id!)}
                >
                  ask: {detail.initiative.waiting_on_ref || detail.initiative.waiting_ask_id}
                </button>
              {:else}
                {detail.initiative.waiting_on_kind || "—"}
                {#if detail.initiative.waiting_on_ref}
                  <span class="muted mono"> ({detail.initiative.waiting_on_ref})</span>
                {/if}
              {/if}
            </dd>
            <dt>Spend</dt>
            <dd class="mono">{totalSpentPico === null ? "…" : formatPicoUsd(totalSpentPico)}</dd>
          </dl>
        </section>

        <section class="drawer-section">
          <div class="section-label">Open asks ({detail.open_asks.length})</div>
          {#if detail.open_asks.length === 0}
            <p class="muted">No open asks blocking this initiative.</p>
          {:else}
            <ul class="item-list">
              {#each detail.open_asks as ask (ask.ask_id)}
                <li class="ask-banner">
                  <div class="row-between">
                    <span class="badge warn">{ask.reason_code || "open ask"}</span>
                    <span class="muted mono">{ask.ask_id}</span>
                  </div>
                  <p class="ask-question">{ask.question}</p>
                  {#if onSelectAsk}
                    <div class="ask-actions">
                      <button type="button" class="btn-sm" onclick={() => onSelectAsk(ask.ask_id)}>
                        Answer decision
                      </button>
                    </div>
                  {/if}
                </li>
              {/each}
            </ul>
          {/if}
        </section>

        <section class="drawer-section">
          <div class="row-between">
            <div class="section-label">Progress &amp; DAG</div>
            <span class="muted mono">{completedItems.length} done · {inFlightItems.length} running · {upNextItems.length} left{#if blockedItems.length > 0} · {blockedItems.length} blocked{/if} ({donePct}%)</span>
          </div>
          <div class="ini-progress-track" aria-hidden="true">
            <div class="ini-progress-fill" style={`width: ${donePct}%`}></div>
          </div>
          {#if dagSummary.loaded}
            <div class="dag-summary-row" aria-label="Dependency DAG summary">
              <span class="badge ready">{dagSummary.readyCount} ready to dispatch</span>
              {#if dagSummary.waitingDepsCount > 0}
                <span class="badge warn">{dagSummary.waitingDepsCount} waiting deps</span>
              {/if}
              {#if dagSummary.edgeCount > 0}
                <span class="badge mono">{dagSummary.edgeCount} dep edges</span>
              {/if}
            </div>
          {/if}
        </section>

        {#if inFlightItems.length > 0}
          <section class="drawer-section">
            <div class="section-label">In flight now ({inFlightItems.length})</div>
            <ul class="item-list">
              {#each inFlightItems as item (item.item_id)}
                <li>
                  <button type="button" class="item-row" onclick={() => onSelectItem?.(item.item_id)} disabled={!onSelectItem}>
                    <span class="item-main">
                      <span class="badge running">running</span>
                      <span>{item.title}</span>
                    </span>
                    <span class="muted mono">{item.slug}</span>
                  </button>
                </li>
              {/each}
            </ul>
          </section>
        {/if}

        <section class="drawer-section">
          <div class="section-label">Up next ({upNextItems.length} remaining)</div>
          {#if upNextItems.length === 0}
            <p class="muted">No remaining work queued under this initiative.</p>
          {:else}
            <ul class="item-list">
              {#each (showAllUpNext ? upNextItems : upNextItems.slice(0, 8)) as item (item.item_id)}
                {@const dag = dagFor(item)}
                <li class="dag-item-card">
                  <button type="button" class="item-row" onclick={() => onSelectItem?.(item.item_id)} disabled={!onSelectItem}>
                    <span class="item-main">
                      <span class="badge {statusBadgeClass(dag?.status ?? item.status)}">{dag?.status ?? item.status}</span>
                      {#if dag?.ready_to_dispatch}
                        <span class="badge ready">dispatchable</span>
                      {:else if dag && dag.unmet_deps.length > 0}
                        <span class="badge warn">{dag.unmet_deps.length} unmet dep{dag.unmet_deps.length === 1 ? "" : "s"}</span>
                      {/if}
                      <span>{item.title}</span>
                    </span>
                    <span class="muted mono">{item.slug} · p{item.priority}</span>
                  </button>
                  {#if dag && ((dag.rests_on && dag.rests_on.length > 0) || (dag.unlocks && dag.unlocks.length > 0) || dag.unmet_deps.length > 0 || dag.dependents.length > 0)}
                    <div class="dag-causality">
                      {#if dag.rests_on && dag.rests_on.length > 0}
                        <div class="dag-group">
                          <span class="dag-label">Rests on</span>
                          <div class="dag-chips">
                            {#each dag.rests_on as dep (dep.item_id)}
                              <button
                                type="button"
                                class="dag-chip"
                                onclick={() => onSelectItem?.(dep.item_id)}
                                disabled={!onSelectItem}
                                title={shortTaskTitle(dep.title) || dep.slug}
                              >
                                <span class="badge {statusBadgeClass(dep.status)}">{dep.status}</span>
                                <span class="mono">{dep.slug}</span>
                              </button>
                            {/each}
                          </div>
                        </div>
                      {:else if dag.unmet_deps.length > 0}
                        <div class="dag-group">
                          <span class="dag-label">Unmet deps</span>
                          <span class="muted mono">{dag.unmet_deps.join(", ")}</span>
                        </div>
                      {/if}
                      {#if dag.unlocks && dag.unlocks.length > 0}
                        <div class="dag-group">
                          <span class="dag-label">Unlocks</span>
                          <div class="dag-chips">
                            {#each dag.unlocks as ds (ds.item_id)}
                              <button
                                type="button"
                                class="dag-chip"
                                onclick={() => onSelectItem?.(ds.item_id)}
                                disabled={!onSelectItem}
                                title={shortTaskTitle(ds.title) || ds.slug}
                              >
                                <span class="badge {statusBadgeClass(ds.status)}">{ds.status}</span>
                                <span class="mono">{ds.slug}</span>
                              </button>
                            {/each}
                          </div>
                        </div>
                      {:else if dag.dependents.length > 0}
                        <div class="dag-group">
                          <span class="dag-label">Unlocks</span>
                          <span class="muted mono">{dag.dependents.join(", ")}</span>
                        </div>
                      {/if}
                    </div>
                  {/if}
                </li>
              {/each}
            </ul>
            {#if upNextItems.length > 8}
              <p class="muted">+{upNextItems.length - 8} more queued items</p>
            {/if}
          {/if}
        </section>

        {#if blockedItems.length > 0}
          <details class="drawer-details">
            <summary class="section-label">Blocked ({blockedItems.length})</summary>
            <ul class="item-list">
              {#each (showAllBlocked ? blockedItems : blockedItems.slice(0, 15)) as item (item.item_id)}
                <li>
                  <button type="button" class="item-row" onclick={() => onSelectItem?.(item.item_id)} disabled={!onSelectItem}>
                    <span class="item-main">
                      <span class="badge blocked">blocked</span>
                      <span>{item.title}</span>
                    </span>
                    <span class="muted mono">{item.slug}</span>
                  </button>
                </li>
              {/each}
            </ul>
          </details>
        {/if}

        {#if completedItems.length > 0}
          <details class="drawer-details">
            <summary class="section-label">Completed ({completedItems.length} landed)</summary>
            <ul class="item-list">
              {#each (showAllCompleted ? completedItems : completedItems.slice(0, 20)) as item (item.item_id)}
                <li>
                  <button type="button" class="item-row" onclick={() => onSelectItem?.(item.item_id)} disabled={!onSelectItem}>
                    <span class="item-main">
                      <span class="badge ready">landed</span>
                      <span>{item.title}</span>
                    </span>
                    <span class="muted mono">{item.slug}</span>
                  </button>
                </li>
              {/each}
            </ul>
          </details>
        {/if}
      {/if}

      <div class="drawer-actions">
        {#if onAskSteward}
          <button type="button" class="btn-sm" onclick={handleTalkToSteward}>
            Talk to Steward about this initiative
          </button>
        {/if}
      </div>
    </div>
  </div>
{/if}

<style>
  .drawer-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: flex;
    justify-content: flex-end;
    z-index: 40;
  }
  .drawer {
    width: min(500px, 100%);
    height: 100%;
    overflow-y: auto;
    background: var(--lung-surface);
    border-left: 1px solid var(--lung-border);
    padding: 22px;
    display: grid;
    align-content: start;
    gap: 18px;
  }
  .drawer h3 {
    margin: 6px 0 4px;
    font-size: 16px;
    color: var(--lung-text);
  }
  .badge-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .drawer-section {
    display: grid;
    gap: 8px;
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
  }
  .section-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--lung-text-muted);
  }
  .section-body {
    margin: 0;
    font-size: 13px;
    line-height: 1.5;
  }
  .detail-kv {
    display: grid;
    grid-template-columns: 120px 1fr;
    gap: 8px 12px;
    margin: 0;
    font-size: 13px;
    min-width: 0;
  }
  .detail-kv dt {
    color: var(--lung-text-muted);
  }
  .detail-kv dd {
    margin: 0;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .item-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
  }
  .ask-banner {
    background: var(--lung-status-warn-bg);
    border: 1px solid var(--lung-status-warn);
    border-radius: 6px;
    padding: 10px 12px;
    display: grid;
    gap: 8px;
  }
  .ask-question {
    margin: 0;
    font-size: 13px;
    line-height: 1.45;
  }
  .ask-actions {
    display: flex;
    justify-content: flex-end;
  }
  .item-row {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 8px 10px;
    font-weight: 500;
    cursor: pointer;
  }
  .item-row:hover:not(:disabled) {
    border-color: var(--lung-accent);
  }
  .item-row:disabled {
    cursor: default;
    opacity: 1;
  }
  .item-main {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    min-width: 0;
  }
  .drawer-actions {
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    justify-content: flex-end;
  }
  .ini-progress-track {
    height: 6px;
    background: var(--lung-surface-muted);
    border-radius: 999px;
    overflow: hidden;
  }
  .ini-progress-fill {
    height: 100%;
    background: var(--lung-status-ok);
    border-radius: 999px;
  }
  .drawer-details {
    display: grid;
    gap: 8px;
  }
  .drawer-details > summary {
    cursor: pointer;
    user-select: none;
  }
  .row-actions {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .edit-form {
    display: grid;
    gap: 8px;
    margin-top: 8px;
  }
  .edit-form label {
    display: grid;
    gap: 4px;
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .dag-summary-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .dag-item-card {
    display: grid;
    gap: 6px;
  }
  .dag-causality {
    display: grid;
    gap: 4px;
    padding: 6px 10px;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
  }
  .dag-group {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 6px;
  }
  .dag-label {
    font-size: 10px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--lung-text-muted);
    min-width: 66px;
  }
  .dag-chips {
    display: flex;
    flex-wrap: wrap;
    gap: 4px;
  }
  .dag-chip {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    background: var(--lung-surface);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 2px 6px;
    font-size: 11px;
    cursor: pointer;
  }
  .dag-chip:hover:not(:disabled) {
    border-color: var(--lung-accent);
  }
  .dag-chip:disabled {
    cursor: default;
  }
</style>
