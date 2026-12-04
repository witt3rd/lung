<script lang="ts">
  import type { WorkDeliverable } from "./gateway";

  let {
    deliverables = [],
    embedded = false,
    onSelectItem,
    onAskSteward,
  }: {
    deliverables: WorkDeliverable[];
    embedded?: boolean;
    onSelectItem?: (itemId: string) => void;
    onAskSteward?: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let expandedId = $state<string | null>(null);
  let page = $state(0);
  const pageSize = 5;
  const totalPages = $derived(Math.max(1, Math.ceil(deliverables.length / pageSize)));
  const pagedDeliverables = $derived(
    deliverables.slice(page * pageSize, page * pageSize + pageSize),
  );
  $effect(() => {
    void deliverables;
    if (page >= totalPages) page = 0;
  });

  function toggleDeliverable(id: string) {
    expandedId = expandedId === id ? null : id;
  }

  function formatTimestamp(raw: string): string {
    if (!raw) return "—";
    const d = new Date(raw);
    return Number.isNaN(d.getTime()) ? raw : d.toLocaleString();
  }
</script>

<section class:panel={!embedded} aria-label="Deliverables">
  {#if !embedded}
    <div class="panel-head">
      <div>
        <h2>Deliverables</h2>
        <p class="muted">Verified commits, changed files, updated docs, and unlocked downstream work.</p>
      </div>
      <span class="badge progress">{deliverables.length} recorded</span>
    </div>
  {:else}
    <p class="muted" style="margin: 0 0 10px; font-size: 12px;">
      Verified commits, changed files, updated docs, and unlocked downstream work.
    </p>
  {/if}

  {#if deliverables.length === 0}
    <p class="muted">No deliverables recorded in this scope yet.</p>
  {:else}
    <ul class="deliverable-list">
      {#each pagedDeliverables as d (d.deliverable_id)}
        {@const isOpen = expandedId === d.deliverable_id}
        <li class="deliverable-card">
          <button
            type="button"
            class="deliverable-head"
            aria-expanded={isOpen}
            onclick={() => toggleDeliverable(d.deliverable_id)}
          >
            <div class="deliverable-main">
              <span class="badge progress mono">{d.commit_sha.slice(0, 8)}</span>
              <span class="deliverable-title">{d.commit_summary || d.commit_sha}</span>
            </div>
            <div class="deliverable-meta muted">
              <span>{d.files_changed.length} files</span>
              {#if d.docs_updated.length > 0}
                <span class="badge insight">{d.docs_updated.length} docs</span>
              {/if}
              {#if d.unlocked_items.length > 0}
                <span class="badge progress">+{d.unlocked_items.length} unlocked</span>
              {/if}
              <span>{formatTimestamp(d.recorded_at)}</span>
            </div>
          </button>

          {#if isOpen}
            <div class="deliverable-body">
              <div class="deliverable-grid">
                <div>
                  <div class="sub-label">Files changed ({d.files_changed.length})</div>
                  {#if d.files_changed.length === 0}
                    <p class="muted">—</p>
                  {:else}
                    <ul class="path-list">
                      {#each d.files_changed as f (f)}
                        <li class="mono">{f}</li>
                      {/each}
                    </ul>
                  {/if}
                </div>
                <div>
                  <div class="sub-label">Docs updated ({d.docs_updated.length})</div>
                  {#if d.docs_updated.length === 0}
                    <p class="muted">—</p>
                  {:else}
                    <ul class="path-list">
                      {#each d.docs_updated as doc (doc)}
                        <li class="mono">{doc}</li>
                      {/each}
                    </ul>
                  {/if}
                </div>
              </div>

              {#if d.unlocked_items.length > 0}
                <div>
                  <div class="sub-label">Unlocked work ({d.unlocked_items.length})</div>
                  <div class="chip-row">
                    {#each d.unlocked_items as uid (uid)}
                      <button
                        type="button"
                        class="btn-ghost btn-sm mono"
                        onclick={() => onSelectItem?.(uid)}
                        disabled={!onSelectItem}
                      >
                        {uid}
                      </button>
                    {/each}
                  </div>
                </div>
              {/if}

              <div class="deliverable-actions">
                {#if d.item_id && onSelectItem}
                  <button type="button" class="btn-ghost btn-sm" onclick={() => onSelectItem?.(d.item_id!)}>
                    Open Work Unit
                  </button>
                {/if}
                {#if onAskSteward}
                  <button
                    type="button"
                    class="btn-ghost btn-sm"
                    onclick={() =>
                      onAskSteward?.({
                        label: `Deliverable ${d.commit_sha.slice(0, 8)}`,
                        prompt: `Review deliverable commit ${d.commit_sha}: "${d.commit_summary}" (${d.files_changed.length} files changed).`,
                      })}
                  >
                    Ask Steward
                  </button>
                {/if}
              </div>
            </div>
          {/if}
        </li>
      {/each}
    </ul>
    {#if totalPages > 1}
      <div class="pager">
        <span class="muted">Showing {page * pageSize + 1}–{Math.min((page + 1) * pageSize, deliverables.length)} of {deliverables.length}</span>
        <div class="pager-actions">
          <button type="button" class="btn-ghost btn-sm" disabled={page === 0} onclick={() => (page = Math.max(0, page - 1))}>Previous</button>
          <span class="muted">Page {page + 1} / {totalPages}</span>
          <button type="button" class="btn-ghost btn-sm" disabled={page + 1 >= totalPages} onclick={() => (page = Math.min(totalPages - 1, page + 1))}>Next</button>
        </div>
      </div>
    {/if}
  {/if}
</section>

<style>
  .deliverable-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .deliverable-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    overflow: hidden;
    min-width: 0;
  }
  .deliverable-head {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 10px;
    padding: 10px 12px;
    background: transparent;
    border: 0;
    color: var(--lung-text);
    text-align: left;
    font: inherit;
    cursor: pointer;
    min-width: 0;
  }
  .deliverable-head:hover {
    background: var(--lung-hover-tint);
  }
  .deliverable-main {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    min-width: 0;
    flex: 1 1 240px;
  }
  .deliverable-title {
    font-weight: 500;
    font-size: 13px;
    overflow-wrap: break-word;
  }
  .deliverable-meta {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    font-size: 12px;
  }
  .deliverable-body {
    border-top: 1px solid var(--lung-border);
    background: var(--lung-bg);
    padding: 12px 14px;
    display: grid;
    gap: 12px;
  }
  .deliverable-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
    gap: 12px;
  }
  .sub-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--lung-text-muted);
    margin-bottom: 6px;
  }
  .path-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 4px;
    font-size: 12px;
  }
  .chip-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }
  .deliverable-actions {
    display: flex;
    justify-content: flex-end;
    flex-wrap: wrap;
    gap: 8px;
  }
</style>
