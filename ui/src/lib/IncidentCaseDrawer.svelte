<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type IncidentDetailData,
    type OversightIncidentCase,
  } from "./gateway";
  import CaseNarrativeCard from "./CaseNarrativeCard.svelte";
  import { fullTaskTitle } from "./taskTitle";

  let {
    client,
    incidentId = null,
    incidentCase = null,
    onClose,
    onSelectWorkUnit,
    onAskSteward,
  }: {
    client: GatewayClient;
    incidentId?: string | null;
    incidentCase?: OversightIncidentCase | null;
    onClose: () => void;
    onSelectWorkUnit?: (itemId: string) => void;
    onAskSteward?: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let incidentDetail = $state.raw<IncidentDetailData | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);

  const activeIncidentId = $derived(incidentId ?? incidentCase?.incident_id ?? null);
  const isOpen = $derived(Boolean(activeIncidentId));

  $effect(() => {
    const id = activeIncidentId;
    incidentDetail = null;
    loadError = null;
    if (!id) return;

    let cancelled = false;
    loading = true;
    client
      .incidentDetail(id)
      .then((res) => {
        if (!cancelled) incidentDetail = res.data;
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

  function statusBadgeClass(status: string): string {
    if (status === "resolved") return "ready";
    if (status === "investigating" || status === "remediated" || status === "fix_queued") return "running";
    if (status === "open" || status === "blocked") return "blocked";
    return "warn";
  }

  function handleAskSteward() {
    if (!onAskSteward) return;
    if (incidentDetail) {
      const inc = incidentDetail.incident;
      onAskSteward({
        label: `Incident ${inc.incident_id}`,
        prompt: `Investigate incident ${inc.incident_id} (${inc.pattern_key}, status: ${inc.status}): "${inc.title}". Occurrences: ${incidentDetail.occurrences.length}.`,
      });
    } else if (incidentCase) {
      onAskSteward({
        label: `Incident ${incidentCase.incident_id}`,
        prompt: `Investigate incident ${incidentCase.incident_id} (${incidentCase.pattern_key}, status: ${incidentCase.status}): "${incidentCase.title}".`,
      });
    }
  }
</script>

{#if isOpen}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Incident case details">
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
            <h3>{fullTaskTitle(incidentDetail.incident.title) || incidentDetail.incident.incident_id}</h3>
            <div class="muted mono">{incidentDetail.incident.incident_id}</div>
          {:else if incidentCase}
            <div class="badge-row">
              <span class="badge {statusBadgeClass(incidentCase.status)}">{incidentCase.status}</span>
              <span class="badge">{incidentCase.occurrence_count} occurrences</span>
              <span class="badge mono">{incidentCase.pattern_key}</span>
            </div>
            <h3>{fullTaskTitle(incidentCase.title) || incidentCase.incident_id}</h3>
            <div class="muted mono">{incidentCase.incident_id}</div>
          {:else}
            <h3>Incident {activeIncidentId}</h3>
          {/if}
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      {#if loading}
        <p class="muted">Loading incident case…</p>
      {:else if loadError && !incidentCase}
        <div class="banner-error" role="alert">{loadError}</div>
      {/if}

      {#if incidentCase}
        <section class="drawer-section">
          <div class="section-label">Self-Healing Case</div>
          <ol class="case-slots">
            {#each incidentCase.stages as st (st.slot)}
              <li class="case-slot">
                <span class="badge insight">{st.slot_label}</span>
                <div class="slot-title">{st.title}</div>
                {#if st.detail}
                  <div class="muted mono">{st.detail}</div>
                {/if}
              </li>
            {/each}
          </ol>
        </section>
      {:else if incidentDetail?.case_narrative}
        <section class="drawer-section">
          <CaseNarrativeCard narrative={incidentDetail.case_narrative} label="Self-Healing Case" />
        </section>
      {/if}

      {#if incidentDetail?.fix_item && onSelectWorkUnit}
        <section class="drawer-section">
          <div class="section-label">Remediation Work Unit</div>
          <button
            type="button"
            class="btn-ghost btn-sm"
            onclick={() => incidentDetail?.fix_item && onSelectWorkUnit?.(incidentDetail.fix_item.item_id)}
          >
            {incidentDetail.fix_item.slug}: {incidentDetail.fix_item.title} ({incidentDetail.fix_item.status}) →
          </button>
        </section>
      {/if}

      {#if incidentDetail && incidentDetail.occurrences.length > 0}
        <section class="drawer-section">
          <div class="section-label">Occurrences ({incidentDetail.occurrences.length})</div>
          <ul class="occ-list">
            {#each (showAllOccurrences ? incidentDetail.occurrences : incidentDetail.occurrences.slice(0, 8)) as occ (occ.occurrence_id)}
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

      <div class="drawer-actions">
        {#if onAskSteward && (incidentDetail || incidentCase)}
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
  .case-slots {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
  }
  .case-slot {
    display: grid;
    gap: 4px;
    padding: 10px 12px;
    border-radius: 6px;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    font-size: 13px;
  }
  .slot-title {
    font-weight: 500;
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
  .drawer-actions {
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    justify-content: flex-end;
    flex-wrap: wrap;
    gap: 8px;
  }
</style>
