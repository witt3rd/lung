<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    type IncidentDetailData,
    type ItemDetailData,
  } from "./gateway";
  import CaseNarrativeCard from "./CaseNarrativeCard.svelte";
  import Markdown from "./Markdown.svelte";
  import WorkerTailViewer from "./WorkerTailViewer.svelte";
  import { shortTaskTitle, taskPromptBody } from "./taskTitle";

  interface TimelineStep {
    stage: string;
    label: string;
    detail: string;
    tone: "blocked" | "warn" | "running" | "ready";
  }

  let {
    client,
    incidentId = null,
    itemId = null,
    cancellingId = null,
    onClose,
    onCancel,
    onAskSteward,
  }: {
    client: GatewayClient;
    incidentId?: string | null;
    itemId?: string | null;
    cancellingId?: string | null;
    onClose: () => void;
    onCancel?: (id: string) => Promise<void>;
    onAskSteward?: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let incidentDetail = $state.raw<IncidentDetailData | null>(null);
  let itemDetail = $state.raw<ItemDetailData | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);
  let confirmCancel = $state(false);
  let tailOpen = $state(false);

  const isOpen = $derived(Boolean(incidentId || itemId));

  $effect(() => {
    const incId = incidentId;
    const itId = itemId;
    incidentDetail = null;
    itemDetail = null;
    loadError = null;
    confirmCancel = false;
    tailOpen = false;
    if (!incId && !itId) return;

    let cancelled = false;
    loading = true;

    const load = async () => {
      try {
        if (incId) {
          const res = await client.incidentDetail(incId);
          if (!cancelled) incidentDetail = res.data;
        } else if (itId) {
          const res = await client.itemDetail(itId);
          if (cancelled) return;
          itemDetail = res.data;
          if (res.data.incident?.incident_id) {
            const incRes = await client.incidentDetail(res.data.incident.incident_id).catch(() => null);
            if (!cancelled && incRes) incidentDetail = incRes.data;
          }
        }
      } catch (err) {
        if (!cancelled) {
          loadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
      } finally {
        if (!cancelled) loading = false;
      }
    };

    void load();
    return () => {
      cancelled = true;
    };
  });

  const timelineSteps = $derived.by((): TimelineStep[] => {
    const steps: TimelineStep[] = [];

    if (itemDetail) {
      const out = itemDetail.outcome;
      if (out && (out.outcome === "blocked" || out.outcome === "needsClarification")) {
        steps.push({
          stage: "Blocked",
          label: out.kind ?? out.outcome,
          detail: out.what ?? `msg ${out.msg_id} on ${out.host}`,
          tone: "blocked",
        });
      } else if (itemDetail.item.status === "claimed") {
        steps.push({
          stage: "Running",
          label: shortTaskTitle(itemDetail.item.title) || itemDetail.item.slug || itemDetail.item.id,
          detail: `status: ${itemDetail.item.status}`,
          tone: "running",
        });
      }

      for (const lin of itemDetail.lineage) {
        steps.push({
          stage: "Remediation",
          label: lin.remediation_note || "Auto-remediated",
          detail: lin.resolved_by_commit ? `commit ${lin.resolved_by_commit}` : `lineage ${lin.lineage_id}`,
          tone: "warn",
        });
        if (lin.resolved_by_item_id || lin.item_id !== itemDetail.item.id) {
          steps.push({
            stage: "Restarted",
            label: lin.resolved_by_item_id ?? lin.item_id,
            detail: lin.supersedes_item_id ? `supersedes ${lin.supersedes_item_id}` : "requeued",
            tone: "running",
          });
        }
        if (lin.resolved_by_commit) {
          steps.push({
            stage: "Landed",
            label: lin.resolved_by_commit,
            detail: "Resolved via lineage",
            tone: "ready",
          });
        }
      }

      if (out?.landed_sha && !steps.some((s) => s.stage === "Landed")) {
        steps.push({
          stage: "Landed",
          label: out.landed_sha,
          detail: `host ${out.host}`,
          tone: "ready",
        });
      }
    }

    if (incidentDetail && steps.length === 0) {
      const inc = incidentDetail.incident;
      steps.push({
        stage: "Blocked",
        label: `${incidentDetail.occurrences.length} occurrence(s) · ${inc.pattern_key}`,
        detail: shortTaskTitle(inc.title) || inc.pattern_key,
        tone: "blocked",
      });
      if (incidentDetail.fix_item) {
        steps.push({
          stage: "Remediation",
          label: shortTaskTitle(incidentDetail.fix_item.title) || incidentDetail.fix_item.slug,
          detail: `${incidentDetail.fix_item.item_id} (${incidentDetail.fix_item.status})`,
          tone: incidentDetail.fix_item.status === "landed" ? "ready" : "warn",
        });
      } else if (inc.status === "investigating" || inc.status === "fix_queued") {
        steps.push({
          stage: "Remediation",
          label: inc.status === "investigating" ? "Investigator running" : "Fix queued",
          detail: inc.fix_item_id ?? inc.pattern_key,
          tone: "warn",
        });
      }
      if (inc.status === "resolved" || inc.resolved_by_commit) {
        steps.push({
          stage: "Landed",
          label: inc.resolved_by_commit ?? "Resolved",
          detail: inc.status === "resolved" ? "Verified & resolved" : inc.status,
          tone: "ready",
        });
      }
    }

    return steps;
  });

  const canCancelItem = $derived(
    Boolean(
      onCancel &&
        itemDetail &&
        (itemDetail.item.status === "ready" ||
          itemDetail.item.status === "queued" ||
          itemDetail.item.status === "claimed"),
    ),
  );

  const activeNarrative = $derived(incidentDetail?.case_narrative ?? itemDetail?.case_narrative ?? null);
  const isIncidentOrBlocked = $derived(
    Boolean(
      incidentDetail ||
      itemDetail?.incident ||
      (itemDetail?.lineage?.length ?? 0) > 0 ||
      itemDetail?.item.status === "blocked" ||
      itemDetail?.outcome?.outcome === "blocked",
    ),
  );

  const narrativeKindLabel = $derived.by(() => {
    if (incidentDetail || itemDetail?.incident || (itemDetail?.lineage?.length ?? 0) > 0) {
      return "Self-Healing Case";
    }
    if (itemDetail?.item.status === "blocked" || itemDetail?.outcome?.outcome === "blocked") {
      return "Blocked Case";
    }
    const idOrSlug = itemDetail?.item.slug || itemDetail?.item.id || itemId || "";
    if (idOrSlug.startsWith("plan-")) return "Planning Run";
    return "Work Unit";
  });

  function statusBadgeClass(status: string): string {
    if (status === "resolved" || status === "landed") return "ready";
    if (status === "investigating" || status === "fix_queued" || status === "claimed") return "running";
    if (status === "open" || status === "blocked") return "blocked";
    return "warn";
  }

  async function handleConfirmCancel() {
    if (!onCancel || !itemDetail) return;
    await onCancel(itemDetail.item.id);
    confirmCancel = false;
    onClose();
  }

  function handleAskSteward() {
    if (!onAskSteward) return;
    const itemProject = itemDetail?.item.project ?? null;
    if (incidentDetail && !itemDetail) {
      const inc = incidentDetail.incident;
      onAskSteward({
        project: itemProject,
        label: `Incident ${inc.incident_id}`,
        prompt: `Investigate incident ${inc.incident_id} (${inc.pattern_key}, status: ${inc.status}): "${inc.title}". Occurrences: ${incidentDetail.occurrences.length}.`,
      });
      return;
    }
    if (itemDetail) {
      const it = itemDetail.item;
      onAskSteward({
        project: itemProject,
        label: `Item ${it.id}`,
        prompt: `Inspect item ${it.id} (${it.slug}, status: ${it.status}): "${it.title}".`,
      });
    }
  }
</script>

{#if isOpen}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Incident and item lineage">
    <div class="drawer">
      <div class="panel-head">
        <div>
          {#if incidentDetail}
            <div class="badge-row">
              <span class="badge {statusBadgeClass(incidentDetail.incident.status)}">
                {incidentDetail.incident.status}
              </span>
              <span class="badge">{incidentDetail.occurrences.length} occurrences</span>
              <span class="badge mono">{incidentDetail.incident.pattern_key}</span>
            </div>
            <h3>{shortTaskTitle(incidentDetail.incident.title) || incidentDetail.incident.incident_id}</h3>
            <div class="muted mono">{incidentDetail.incident.incident_id}</div>
          {:else if itemDetail}
            <div class="badge-row">
              <span class="badge {statusBadgeClass(itemDetail.item.status)}">{itemDetail.item.status}</span>
              <span class="badge">p{itemDetail.item.priority}</span>
              {#if itemDetail.item.initiative_slug}
                <span class="badge mono">{itemDetail.item.initiative_slug}</span>
              {/if}
            </div>
            <h3>{shortTaskTitle(itemDetail.item.title) || itemDetail.item.slug}</h3>
            <div class="muted mono">{itemDetail.item.id}</div>
          {:else}
            <h3>{incidentId ? `Incident ${incidentId}` : `Task ${itemId}`}</h3>
          {/if}
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      {#if loading}
        <p class="muted">Loading causal lineage…</p>
      {:else if loadError}
        <div class="banner-error" role="alert">{loadError}</div>
      {/if}

      {#if isIncidentOrBlocked && activeNarrative}
        <section class="drawer-section">
          <CaseNarrativeCard narrative={activeNarrative} label={narrativeKindLabel} />
        </section>
      {:else if isIncidentOrBlocked && timelineSteps.length > 0}
        <section class="drawer-section">
          <div class="section-label">Causal timeline</div>
          <ol class="timeline">
            {#each timelineSteps as step, idx (`${step.stage}-${idx}`)}
              <li class="timeline-step">
                <span class="badge {step.tone}">{step.stage}</span>
                <div class="timeline-content">
                  <div class="timeline-label"><Markdown text={step.label} /></div>
                  <div class="muted mono"><Markdown text={step.detail} /></div>
                </div>
              </li>
            {/each}
          </ol>
        </section>
      {/if}

      {#if itemDetail}
        <section class="drawer-section">
          <div class="section-label">{narrativeKindLabel}</div>
          <dl class="detail-kv">
            {#if itemDetail.item.project}
              <dt>Project</dt>
              <dd class="mono">{itemDetail.item.project}</dd>
            {/if}
            {#if itemDetail.item.initiative_title || itemDetail.item.initiative_slug}
              <dt>Initiative</dt>
              <dd>{itemDetail.item.initiative_title ?? itemDetail.item.initiative_slug}</dd>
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

        {@const promptBody = taskPromptBody(itemDetail.item.prompt ?? itemDetail.item.intent, itemDetail.item.title)}
        {#if promptBody}
          <section class="drawer-section">
            <details class="brief-details">
              <summary class="brief-summary">Task brief</summary>
              <div class="brief-body">
                <Markdown text={promptBody} />
              </div>
            </details>
          </section>
        {/if}
      {/if}

      {#if incidentDetail && incidentDetail.occurrences.length > 0}
        <section class="drawer-section">
          <div class="section-label">Occurrences ({incidentDetail.occurrences.length})</div>
          <ul class="occ-list">
            {#each incidentDetail.occurrences.slice(0, 8) as occ (occ.occurrence_id)}
              <li class="occ-row">
                <span class="mono">{occ.item_id}</span>
                <span class="muted mono">
                  {occ.q}{occ.msg_id !== null ? ` #${occ.msg_id}` : ""}
                </span>
              </li>
            {/each}
          </ul>
        </section>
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

      <div class="drawer-actions">
        {#if itemDetail}
          <button type="button" class="btn-ghost btn-sm" onclick={() => (tailOpen = !tailOpen)}>
            {tailOpen ? "Hide Live Tail" : "Live Worker Tail"}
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

        {#if onAskSteward && (incidentDetail || itemDetail)}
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
  .timeline {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 10px;
  }
  .timeline-step {
    display: flex;
    align-items: flex-start;
    gap: 10px;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
  }
  .timeline-content {
    display: grid;
    gap: 2px;
    min-width: 0;
  }
  .timeline-label {
    font-weight: 500;
    font-size: 13px;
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
  .occ-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 6px;
  }
  .occ-row {
    display: flex;
    justify-content: space-between;
    gap: 10px;
    padding: 6px 10px;
    border-radius: 6px;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    font-size: 12px;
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
  .narrative-box {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    display: grid;
    gap: 8px;
  }
  .narrative-headline {
    font-size: 13px;
    font-weight: 600;
    color: var(--lung-text);
  }
  .drawer-actions {
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    justify-content: flex-end;
    flex-wrap: wrap;
    gap: 8px;
  }
</style>
