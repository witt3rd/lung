<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    type ItemDetailData,
    type OversightWorkUnit,
  } from "./gateway";
  import Markdown from "./Markdown.svelte";
  import WorkerTailViewer from "./WorkerTailViewer.svelte";
  import { fullTaskTitle, taskPromptBody } from "./taskTitle";

  let {
    client,
    itemId = null,
    workUnit = null,
    cancellingId = null,
    onClose,
    onCancel,
    onMutated,
    onSelectIncident,
    onSelectProject,
    onSelectInitiative,
    onAskSteward,
  }: {
    client: GatewayClient;
    itemId?: string | null;
    workUnit?: OversightWorkUnit | null;
    cancellingId?: string | null;
    onClose: () => void;
    onCancel?: (id: string) => Promise<void>;
    onMutated?: () => Promise<void> | void;
    onSelectIncident?: (incidentId: string) => void;
    onSelectProject?: (projectSlug: string) => void;
    onSelectInitiative?: (initiativeSlug: string) => void;
    onAskSteward?: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let itemDetail = $state.raw<ItemDetailData | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);
  let confirmCancel = $state(false);
  let tailOpen = $state(false);
  let mutating = $state(false);
  let actionError = $state<string | null>(null);
  let actionNotice = $state<string | null>(null);
  let steerOpen = $state(false);
  let steerText = $state("");

  const activeItemId = $derived(itemId ?? workUnit?.item_id ?? null);
  const isOpen = $derived(Boolean(activeItemId));

  $effect(() => {
    const id = activeItemId;
    itemDetail = null;
    loadError = null;
    confirmCancel = false;
    tailOpen = false;
    mutating = false;
    actionError = null;
    actionNotice = null;
    steerOpen = false;
    steerText = "";
    if (!id) return;

    let cancelled = false;
    loading = true;
    client
      .itemDetail(id)
      .then((res) => {
        if (!cancelled) itemDetail = res.data;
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

  const canCancelItem = $derived(
    Boolean(
      onCancel &&
        itemDetail &&
        (itemDetail.item.status === "ready" ||
          itemDetail.item.status === "queued" ||
          itemDetail.item.status === "claimed" ||
          itemDetail.item.status === "running"),
    ),
  );

  const canRetryItem = $derived(
    Boolean(itemDetail && itemDetail.item.status === "blocked"),
  );

  const canSteerItem = $derived(
    Boolean(
      itemDetail &&
        (itemDetail.item.status === "claimed" || itemDetail.item.status === "running"),
    ),
  );

  function statusBadgeClass(status: string): string {
    if (status === "landed") return "ready";
    if (status === "claimed" || status === "running" || status === "planning") return "running";
    if (status === "blocked") return "blocked";
    return "warn";
  }

  async function refreshDetail(id: string) {
    const res = await client.itemDetail(id);
    itemDetail = res.data;
    await onMutated?.();
  }

  async function handleConfirmCancel() {
    if (!onCancel || !itemDetail) return;
    await onCancel(itemDetail.item.id);
    confirmCancel = false;
    onClose();
  }

  async function handleRetry() {
    if (!itemDetail || mutating) return;
    const id = itemDetail.item.id;
    mutating = true;
    actionError = null;
    actionNotice = null;
    try {
      const res = await client.retryItem(id);
      actionNotice = `Retry queued (${res.retry_id}).`;
      await refreshDetail(id);
    } catch (err) {
      actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      mutating = false;
    }
  }

  async function handleSteerSubmit() {
    if (!itemDetail || mutating) return;
    const text = steerText.trim();
    if (!text) return;
    const id = itemDetail.item.id;
    mutating = true;
    actionError = null;
    actionNotice = null;
    try {
      const res = await client.steerItem(id, text);
      steerText = "";
      steerOpen = false;
      actionNotice = `Steer sent (${res.steer_id}).`;
      await refreshDetail(id);
    } catch (err) {
      actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      mutating = false;
    }
  }

  function handleAskSteward() {
    if (!onAskSteward || !itemDetail) return;
    const it = itemDetail.item;
    onAskSteward({
      project: it.project ?? null,
      label: `Work Unit ${it.id}`,
      prompt: `Inspect work unit ${it.id} (${it.slug}, status: ${it.status}): "${it.title}".`,
    });
  }
</script>

{#if isOpen}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Work unit details">
    <div class="drawer">
      <div class="panel-head">
        <div>
          {#if itemDetail}
            <div class="badge-row">
              <span class="badge {statusBadgeClass(itemDetail.item.status)}">
                {workUnit?.state_label ?? itemDetail.item.status}
              </span>
              <span class="badge">p{itemDetail.item.priority}</span>
              {#if itemDetail.item.initiative_slug}
                <span class="badge mono">{itemDetail.item.initiative_slug}</span>
              {/if}
            </div>
            <h3>{fullTaskTitle(itemDetail.item.title) || itemDetail.item.slug}</h3>
            <div class="muted mono">{itemDetail.item.id}</div>
          {:else if workUnit}
            <div class="badge-row">
              <span class="badge {statusBadgeClass(workUnit.state)}">{workUnit.state_label}</span>
              <span class="badge">p{workUnit.priority}</span>
            </div>
            <h3>{fullTaskTitle(workUnit.title) || workUnit.slug}</h3>
            <div class="muted mono">{workUnit.item_id}</div>
          {:else}
            <h3>Work Unit {activeItemId}</h3>
          {/if}
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      {#if loading}
        <p class="muted">Loading work unit…</p>
      {:else if loadError}
        <div class="banner-error" role="alert">{loadError}</div>
      {/if}

      {#if actionError}
        <div class="banner-error" role="alert">{actionError}</div>
      {/if}
      {#if actionNotice}
        <div class="banner-ok" role="status">{actionNotice}</div>
      {/if}

      {#if itemDetail}
        <section class="drawer-section">
          <div class="section-label">{workUnit?.state_label ?? "Work Unit"}</div>
          <dl class="detail-kv">
            {#if itemDetail.item.project}
              <dt>Project</dt>
              <dd class="mono">
                {#if onSelectProject}
                  <button
                    type="button"
                    class="drawer-link mono"
                    onclick={() => itemDetail?.item.project && onSelectProject(itemDetail.item.project)}
                  >
                    {itemDetail.item.project} →
                  </button>
                {:else}
                  {itemDetail.item.project}
                {/if}
              </dd>
            {/if}
            {#if itemDetail.item.initiative_title || itemDetail.item.initiative_slug}
              <dt>Initiative</dt>
              <dd>
                {#if onSelectInitiative && itemDetail.item.initiative_slug}
                  <button
                    type="button"
                    class="drawer-link"
                    onclick={() => itemDetail?.item.initiative_slug && onSelectInitiative(itemDetail.item.initiative_slug)}
                  >
                    {itemDetail.item.initiative_title ?? itemDetail.item.initiative_slug} →
                  </button>
                {:else}
                  {itemDetail.item.initiative_title ?? itemDetail.item.initiative_slug}
                {/if}
              </dd>
            {/if}
            {#if itemDetail.item.host || itemDetail.item.holder}
              <dt>Running on</dt>
              <dd class="mono">
                {itemDetail.item.host ?? itemDetail.item.holder}
                {#if itemDetail.item.lease_age_seconds != null}
                  <span class="muted"> ({formatDuration(itemDetail.item.lease_age_seconds)} elapsed)</span>
                {/if}
              </dd>
            {/if}
            {#if itemDetail.outcome}
              <dt>Result</dt>
              <dd>{itemDetail.outcome.outcome ?? "—"}{itemDetail.outcome.kind ? ` · ${itemDetail.outcome.kind}` : ""}</dd>
              <dt>Host</dt>
              <dd class="mono">{itemDetail.outcome.host}</dd>
              <dt>Duration</dt>
              <dd>{formatDuration(itemDetail.outcome.wall_seconds)}</dd>
              <dt>Spend</dt>
              <dd class="mono">{formatPicoUsd(itemDetail.outcome.spent_pico)}</dd>
              {#if itemDetail.outcome.landed_sha}
                <dt>Commit</dt>
                <dd class="mono">{itemDetail.outcome.landed_sha}</dd>
              {/if}
            {/if}
            {#if itemDetail.item.files.length > 0}
              <dt>Files</dt>
              <dd class="mono">{itemDetail.item.files.join(", ")}</dd>
            {/if}
          </dl>
        </section>

        {#if itemDetail.incident && onSelectIncident}
          <section class="drawer-section">
            <div class="section-label">Linked Incident Case</div>
            <button
              type="button"
              class="btn-ghost btn-sm"
              onclick={() => itemDetail?.incident && onSelectIncident?.(itemDetail.incident.incident_id)}
            >
              Open Incident {itemDetail.incident.pattern_key} →
            </button>
          </section>
        {/if}

        {@const headingText = fullTaskTitle(itemDetail.item.title) || itemDetail.item.slug}
        {@const rawBrief = taskPromptBody(itemDetail.item.prompt ?? itemDetail.item.intent, itemDetail.item.title)}
        {@const promptBody = rawBrief && rawBrief.trim() !== headingText.trim() ? rawBrief : ""}
        {#if promptBody}
          <section class="drawer-section">
            <details class="brief-details" open>
              <summary class="brief-summary">Task brief &amp; intent</summary>
              <div class="brief-body">
                <Markdown text={promptBody} />
              </div>
            </details>
          </section>
        {/if}
        {#if itemDetail.lineage && itemDetail.lineage.length > 0}
          <section class="drawer-section">
            <details class="brief-details">
              <summary class="brief-summary">Lineage ({itemDetail.lineage.length})</summary>
              <div class="brief-body">
                <ul class="detail-list">
                  {#each itemDetail.lineage as lin (lin.lineage_id)}
                    <li class="muted mono">{lin.remediation_note || lin.resolved_by_commit || lin.lineage_id}</li>
                  {/each}
                </ul>
              </div>
            </details>
          </section>
        {/if}
      {/if}

      {#if tailOpen && itemDetail}
        <section class="drawer-section">
          <WorkerTailViewer
            {client}
            itemId={itemDetail.item.id}
            host={itemDetail.item.host ?? itemDetail.outcome?.host ?? null}
            onClose={() => (tailOpen = false)}
          />
        </section>
      {/if}

      {#if steerOpen && canSteerItem && itemDetail}
        <section class="drawer-section">
          <form
            class="steer-form"
            onsubmit={(e) => {
              e.preventDefault();
              void handleSteerSubmit();
            }}
          >
            <label for="work-unit-steer-text" class="section-label">Steer running worker</label>
            <textarea
              id="work-unit-steer-text"
              rows="3"
              placeholder="Instruction for the running worker…"
              bind:value={steerText}
              disabled={mutating}
              required
            ></textarea>
            <div class="steer-form-actions">
              <button type="submit" class="btn-sm" disabled={mutating || !steerText.trim()}>
                {mutating ? "Sending…" : "Send steer"}
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => {
                  steerOpen = false;
                  steerText = "";
                }}
                disabled={mutating}
              >
                Cancel
              </button>
            </div>
          </form>
        </section>
      {/if}

      <div class="drawer-actions">
        {#if itemDetail}
          <button type="button" class="btn-ghost btn-sm" onclick={() => (tailOpen = !tailOpen)}>
            {tailOpen ? "Hide Live Tail" : "Live Worker Tail"}
          </button>
        {/if}
        {#if canRetryItem && itemDetail}
          <button
            type="button"
            class="btn-sm"
            onclick={handleRetry}
            disabled={mutating}
          >
            {mutating ? "Retrying…" : "Retry"}
          </button>
        {/if}
        {#if canSteerItem && itemDetail}
          <button
            type="button"
            class="btn-ghost btn-sm"
            onclick={() => {
              steerOpen = !steerOpen;
              actionError = null;
            }}
            disabled={mutating}
          >
            {steerOpen ? "Hide Steer" : "Steer"}
          </button>
        {/if}
        {#if canCancelItem && itemDetail}
          {#if confirmCancel}
            <span class="confirm-row">
              <span class="muted">Cancel this task?</span>
              <button
                type="button"
                class="btn-danger btn-sm"
                onclick={handleConfirmCancel}
                disabled={cancellingId === itemDetail.item.id}
              >
                {cancellingId === itemDetail.item.id ? "Cancelling…" : "Confirm"}
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => (confirmCancel = false)}
                disabled={cancellingId === itemDetail.item.id}
              >
                Keep
              </button>
            </span>
          {:else}
            <button type="button" class="btn-danger btn-sm" onclick={() => (confirmCancel = true)}>
              Cancel task
            </button>
          {/if}
        {/if}

        {#if onAskSteward && itemDetail}
          <button type="button" class="btn-sm" onclick={handleAskSteward}>
            Ask Steward about this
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
    gap: 10px;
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
  .brief-details {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 8px 12px;
  }
  .brief-summary {
    cursor: pointer;
    font-size: 12px;
    font-weight: 600;
    color: var(--lung-text-muted);
    user-select: none;
  }
  .brief-details[open] .brief-summary {
    color: var(--lung-text);
    margin-bottom: 10px;
  }
  .brief-body {
    font-size: 13px;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .drawer-actions {
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    justify-content: flex-end;
    flex-wrap: wrap;
    gap: 8px;
  }
  .drawer-link {
    background: transparent;
    border: none;
    padding: 0;
    color: var(--lung-text);
    text-decoration: underline;
    text-underline-offset: 3px;
    font: inherit;
    font-weight: 500;
    cursor: pointer;
    text-align: left;
  }
  .drawer-link:hover {
    color: var(--lung-status-running);
  }
  .steer-form {
    display: grid;
    gap: 8px;
  }
  .steer-form textarea {
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 6px 10px;
    font-family: inherit;
    font-size: 13px;
    resize: vertical;
    min-width: 0;
    max-width: 100%;
  }
  .steer-form-actions {
    display: flex;
    justify-content: flex-end;
    gap: 8px;
    flex-wrap: wrap;
  }
  .banner-ok {
    background: var(--lung-status-ready-bg);
    border: 1px solid var(--lung-status-ready);
    color: var(--lung-status-ready-text);
    padding: 10px 14px;
    border-radius: var(--lung-radius);
    font-size: 13px;
  }
</style>
