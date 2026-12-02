<script lang="ts">
  import type { OversightScopeCrumb } from "./gateway";

  export type UtilitySection =
    | "none"
    | "causality"
    | "queue"
    | "decisions"
    | "graveyard"
    | "providers"
    | "users"
    | "under-hood";

  let {
    breadcrumbs,
    queueTotal = 0,
    activeUtility,
    selectedGoalSlug = null,
    selectedInitiativeSlug = null,
    selectedWorkUnitId = null,
    onSelectRoot,
    onSelectCrumb,
    onClearInitiative,
    onSetUtility,
  }: {
    breadcrumbs: OversightScopeCrumb[];
    queueTotal?: number;
    activeUtility: UtilitySection;
    selectedGoalSlug?: string | null;
    selectedInitiativeSlug?: string | null;
    selectedWorkUnitId?: string | null;
    onSelectRoot: () => void;
    onSelectCrumb: (scopeId: string) => void;
    onClearInitiative: () => void;
    onSetUtility: (section: UtilitySection) => void;
  } = $props();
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
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "causality"} onclick={() => onSetUtility(activeUtility === "causality" ? "none" : "causality")}>
      Causality
    </button>
    <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "queue"} onclick={() => onSetUtility(activeUtility === "queue" ? "none" : "queue")}>
      Queue ({queueTotal})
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
</style>
