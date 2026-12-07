<script lang="ts">
  import { GatewayClient, GatewayError, type AnnotationKind, type AnnotationRow } from "./gateway";
  import Markdown from "./Markdown.svelte";

  interface Props {
    client: GatewayClient;
    targetKind: "goal" | "initiative" | "scope" | "item";
    targetId: string;
    heading?: string;
  }

  let { client, targetKind, targetId, heading = "Notes & rationale" }: Props = $props();

  let loading = $state(false);
  let annotations = $state.raw<AnnotationRow[]>([]);
  let errorMsg = $state<string | null>(null);

  let composerOpen = $state(false);
  let body = $state("");
  let kind = $state<AnnotationKind>("rationale");
  let pinned = $state(true);
  let saving = $state(false);
  let deletingId = $state<string | null>(null);

  const KIND_LABEL: Record<AnnotationKind, string> = {
    rationale: "Rationale",
    blocker: "Blocker",
    handoff: "Handoff",
    note: "Note",
  };

  async function refresh(tk: Props["targetKind"], tid: string) {
    if (!tid) return;
    loading = true;
    errorMsg = null;
    try {
      annotations = await client.listAnnotations(tk, tid);
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      loading = false;
    }
  }

  $effect(() => {
    const tk = targetKind;
    const tid = targetId;
    annotations = [];
    void refresh(tk, tid);
  });

  async function handleSave(e: Event) {
    e.preventDefault();
    if (!body.trim() || saving) return;
    saving = true;
    errorMsg = null;
    try {
      const created = await client.createAnnotation({
        target_kind: targetKind,
        target_id: targetId,
        body: body.trim(),
        kind,
        pinned,
      });
      annotations = created.pinned ? [created, ...annotations] : [...annotations, created];
      body = "";
      composerOpen = false;
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      saving = false;
    }
  }

  async function handleDelete(id: string) {
    deletingId = id;
    errorMsg = null;
    try {
      await client.deleteAnnotation(id);
      annotations = annotations.filter((a) => a.annotation_id !== id);
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      deletingId = null;
    }
  }
</script>

<section class="ann-panel" aria-label={heading}>
  <div class="ann-head">
    <div class="ann-title-row">
      <span class="ann-title">{heading}</span>
      {#if annotations.length > 0}
        <span class="ann-count mono">{annotations.length}</span>
      {/if}
    </div>
    <button
      type="button"
      class="btn-ghost btn-sm"
      onclick={() => {
        errorMsg = null;
        composerOpen = !composerOpen;
      }}
    >
      {composerOpen ? "Cancel" : "+ Add note"}
    </button>
  </div>

  {#if errorMsg}
    <div class="banner-error" role="alert">{errorMsg}</div>
  {/if}

  {#if composerOpen}
    <form class="ann-form" onsubmit={handleSave}>
      <div class="ann-controls">
        <select bind:value={kind} disabled={saving} aria-label="Annotation kind">
          <option value="rationale">Rationale</option>
          <option value="blocker">Blocker</option>
          <option value="handoff">Handoff</option>
          <option value="note">Note</option>
        </select>
        <label class="ann-pin-toggle">
          <input type="checkbox" bind:checked={pinned} disabled={saving} />
          <span>Pin to top</span>
        </label>
      </div>
      <textarea
        rows="4"
        placeholder="Explain why this is paused, what is needed to move forward, or leave a Markdown handoff note…"
        bind:value={body}
        disabled={saving}
        required
      ></textarea>
      <div class="ann-actions">
        <button type="submit" class="btn-primary btn-sm" disabled={saving || !body.trim()}>
          {saving ? "Saving…" : "Save note"}
        </button>
      </div>
    </form>
  {/if}

  {#if loading && annotations.length === 0}
    <p class="ann-muted">Loading notes…</p>
  {:else if annotations.length === 0 && !composerOpen}
    <p class="ann-muted">No notes yet. Add rationale, blockers, or handoff context.</p>
  {:else if annotations.length > 0}
    <ul class="ann-list">
      {#each annotations as ann (ann.annotation_id)}
        <li class="ann-card" class:ann-pinned={ann.pinned}>
          <div class="ann-meta">
            <span class="ann-kind badge">{KIND_LABEL[ann.kind] ?? ann.kind}</span>
            {#if ann.pinned}
              <span class="ann-pin-badge">Pinned</span>
            {/if}
            <span class="ann-author">{ann.author_name || ann.author_email || "Operator"}</span>
            <span class="ann-date mono">
              {ann.created_at ? new Date(ann.created_at).toLocaleDateString() : ""}
            </span>
            <button
              type="button"
              class="btn-ghost btn-sm ann-del"
              onclick={() => handleDelete(ann.annotation_id)}
              disabled={deletingId === ann.annotation_id}
              aria-label="Remove note"
            >{deletingId === ann.annotation_id ? "…" : "Remove"}</button>
          </div>
          <div class="ann-body">
            <Markdown text={ann.body} />
          </div>
        </li>
      {/each}
    </ul>
  {/if}
</section>

<style>
  .ann-panel {
    display: grid;
    gap: 10px;
    padding: 12px 14px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-md);
    background: var(--lung-surface);
  }
  .ann-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
  }
  .ann-title-row {
    display: inline-flex;
    align-items: center;
    gap: 6px;
  }
  .ann-title {
    font-size: 12px;
    font-weight: 600;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--lung-text-muted);
  }
  .ann-count {
    font-size: 11px;
    padding: 1px 6px;
    border-radius: 999px;
    background: var(--lung-bg);
    color: var(--lung-text-muted);
    border: 1px solid var(--lung-border);
  }
  .ann-muted {
    margin: 0;
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .ann-form {
    display: grid;
    gap: 8px;
    padding: 10px;
    border: 1px dashed var(--lung-border-strong);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-bg);
  }
  .ann-controls {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 12px;
    font-size: 12px;
  }
  .ann-controls select {
    padding: 4px 8px;
    font-size: 12px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-surface);
    color: var(--lung-text);
  }
  .ann-pin-toggle {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    color: var(--lung-text-muted);
    cursor: pointer;
  }
  .ann-form textarea {
    width: 100%;
    padding: 8px 10px;
    font-size: 12.5px;
    font-family: inherit;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-surface);
    color: var(--lung-text);
    resize: vertical;
  }
  .ann-actions {
    display: flex;
    justify-content: flex-end;
  }
  .ann-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
  }
  .ann-card {
    display: grid;
    gap: 6px;
    padding: 10px 12px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-bg);
  }
  .ann-card.ann-pinned {
    border-left: 3px solid var(--lung-accent);
  }
  .ann-meta {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px;
    font-size: 11px;
    color: var(--lung-text-muted);
  }
  .ann-kind {
    font-size: 10px;
    padding: 1px 6px;
  }
  .ann-pin-badge {
    font-size: 10px;
    font-weight: 600;
    color: var(--lung-accent);
  }
  .ann-author {
    font-weight: 500;
    color: var(--lung-text);
  }
  .ann-del {
    margin-left: auto;
    padding: 1px 6px;
    font-size: 11px;
    color: var(--lung-status-err);
  }
  .ann-body {
    font-size: 12.5px;
    line-height: 1.5;
    color: var(--lung-text);
  }
</style>
