<script lang="ts">
  import type { OversightScopeCrumb, UtilitySection } from "./gateway";

  export type { UtilitySection };

  let {
    breadcrumbs,
    queueTotal = 0,
    activeUtility,
    selectedGoalSlug = null,
    selectedInitiativeSlug = null,
    selectedWorkUnitId = null,
    awayActive = false,
    fleetHeld = false,
    projectHeld = false,
    scopedProjectSlug = null,
    holdBusy = false,
    onSelectRoot,
    onSelectCrumb,
    onClearInitiative,
    onSetUtility,
    onToggleAway,
    onToggleHold,
  }: {
    breadcrumbs: OversightScopeCrumb[];
    queueTotal?: number;
    activeUtility: UtilitySection;
    selectedGoalSlug?: string | null;
    selectedInitiativeSlug?: string | null;
    selectedWorkUnitId?: string | null;
    awayActive?: boolean;
    fleetHeld?: boolean;
    projectHeld?: boolean;
    scopedProjectSlug?: string | null;
    holdBusy?: boolean;
    onSelectRoot: () => void;
    onSelectCrumb: (scopeId: string) => void;
    onClearInitiative: () => void;
    onSetUtility: (section: UtilitySection) => void;
    onToggleAway?: () => void;
    onToggleHold?: () => void;
  } = $props();

  const holdActive = $derived(scopedProjectSlug ? projectHeld : fleetHeld);
  const holdLabel = $derived(
    scopedProjectSlug
      ? (projectHeld ? "Project Held" : "Hold Project")
      : (fleetHeld ? "Fleet Held" : "Hold Fleet"),
  );
  const holdTitle = $derived(
    scopedProjectSlug
      ? (projectHeld ? `Release hold on ${scopedProjectSlug}` : `Place hold on ${scopedProjectSlug}`)
      : (fleetHeld ? "Release fleet hold" : "Place fleet hold"),
  );
</script>

<nav class="scope-breadcrumbs" aria-label="Scope zoom breadcrumbs">
  <button
    type="button"
    class="crumb-btn"
    class:active={breadcrumbs.length <= 1 && activeUtility === "none" && !selectedGoalSlug}
    onclick={onSelectRoot}
  >
    Root Portfolio
  </button>

  {#each breadcrumbs as crumb (crumb.scope_id)}
    {#if crumb.kind !== "portfolio"}
      <span class="crumb-sep" aria-hidden="true">→</span>
      <button
        type="button"
        class="crumb-btn"
        class:active={crumb.active && !selectedGoalSlug && !selectedInitiativeSlug && !selectedWorkUnitId}
        onclick={() => onSelectCrumb(crumb.scope_id)}
      >
        {crumb.title || crumb.slug}
      </button>
    {/if}
  {/each}

  {#if selectedGoalSlug}
    <span class="crumb-sep" aria-hidden="true">→</span>
    <button
      type="button"
      class="crumb-btn"
      class:active={!selectedInitiativeSlug && !selectedWorkUnitId}
      onclick={onClearInitiative}
    >
      {selectedGoalSlug}
    </button>
  {/if}

  {#if selectedInitiativeSlug}
    <span class="crumb-sep" aria-hidden="true">→</span>
    <span class="crumb-btn" class:active={!selectedWorkUnitId}>{selectedInitiativeSlug}</span>
  {/if}

  {#if selectedWorkUnitId}
    <span class="crumb-sep" aria-hidden="true">→</span>
    <span class="crumb-btn active mono">{selectedWorkUnitId}</span>
  {/if}

  <div class="utility-pills">
    {#if onToggleAway}
      <button
        type="button"
        class="btn-ghost btn-sm"
        class:away-active={awayActive}
        aria-pressed={awayActive}
        disabled={holdBusy}
        title={awayActive ? "Away mode active — click to resume" : "Enable Away mode"}
        onclick={onToggleAway}
      >
        {awayActive ? "Away: On" : "Away"}
      </button>
    {/if}
    {#if onToggleHold}
      <button
        type="button"
        class="btn-ghost btn-sm"
        class:hold-active={holdActive}
        aria-pressed={holdActive}
        disabled={holdBusy}
        title={holdTitle}
        onclick={onToggleHold}
      >
        {holdLabel}
      </button>
    {/if}
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "causality"} onclick={() => onSetUtility(activeUtility === "causality" ? "none" : "causality")}>
      Causality
    </button>
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "queue"} onclick={() => onSetUtility(activeUtility === "queue" ? "none" : "queue")}>
      Queue
    </button>
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "decisions"} onclick={() => onSetUtility(activeUtility === "decisions" ? "none" : "decisions")}>
      Decisions
    </button>
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "graveyard"} onclick={() => onSetUtility(activeUtility === "graveyard" ? "none" : "graveyard")}>
      Graveyard
    </button>
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "providers"} onclick={() => onSetUtility(activeUtility === "providers" ? "none" : "providers")}>
      Providers
    </button>
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "users"} onclick={() => onSetUtility(activeUtility === "users" ? "none" : "users")}>
      Users
    </button>
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "under-hood"} onclick={() => onSetUtility(activeUtility === "under-hood" ? "none" : "under-hood")}>
      Hood
    </button>
  </div>
</nav>

<style>
  .scope-breadcrumbs {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 6px;
    padding: 10px 14px;
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    min-width: 0;
  }
  .crumb-btn {
    background: transparent;
    color: var(--lung-text-muted);
    border: 1px solid transparent;
    padding: 4px 8px;
    border-radius: var(--lung-radius-sm);
    font-size: 13px;
    font-weight: 500;
  }
  .crumb-btn:hover {
    background: var(--lung-surface-muted);
    color: var(--lung-text);
  }
  .crumb-btn.active {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    color: var(--lung-text);
    font-weight: 600;
  }
  .crumb-sep {
    color: var(--lung-text-subtle);
    font-size: 12px;
  }
  .utility-pills {
    margin-left: auto;
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .pill-active {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    color: var(--lung-text);
  }
  .away-active {
    background: var(--lung-semantic-cost-bg);
    border-color: var(--lung-semantic-cost);
    color: var(--lung-semantic-cost-text);
  }
  .hold-active {
    background: var(--lung-semantic-failure-bg);
    border-color: var(--lung-semantic-failure);
    color: var(--lung-semantic-failure-text);
  }
  @media (max-width: 640px) {
    .scope-breadcrumbs {
      padding: 8px 10px;
      gap: 6px;
    }
    .utility-pills {
      margin-left: 0;
      width: 100%;
      flex-wrap: wrap;
      gap: 4px;
    }
    .utility-pills > button {
      padding: 4px 8px;
      font-size: 11px;
    }
  }
</style>
