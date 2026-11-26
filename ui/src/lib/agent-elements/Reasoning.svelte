<script lang="ts">
  let {
    text = null,
    tokens = null,
    defaultOpen = false,
  }: {
    text?: string | null;
    tokens?: number | null;
    defaultOpen?: boolean;
  } = $props();

  let open = $state(defaultOpen);
</script>

<div class="ae-reasoning">
  <button
    type="button"
    class="ae-disclosure-btn"
    aria-expanded={open}
    onclick={() => (open = !open)}
  >
    <span class="ae-disclosure-label">
      <span class="ae-chevron">{open ? "▾" : "▸"}</span>
      <span>Reasoning</span>
    </span>
    {#if tokens !== null && tokens !== undefined}
      <span class="ae-pill">{tokens.toLocaleString()} tok</span>
    {/if}
  </button>

  {#if open}
    <div class="ae-reasoning-body">
      {#if text}
        <pre class="ae-reasoning-text">{text}</pre>
      {:else}
        <span class="ae-muted">Reasoning recorded out of line (digest only).</span>
      {/if}
    </div>
  {/if}
</div>

<style>
  .ae-reasoning {
    border: 1px solid var(--ui-border, var(--lung-border));
    border-radius: 6px;
    background: var(--ui-bg, var(--lung-bg));
    overflow: hidden;
    min-width: 0;
  }
  .ae-disclosure-btn {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    padding: 7px 10px;
    background: transparent;
    color: var(--ui-text-muted, var(--lung-text-muted));
    border: 0;
    border-radius: 0;
    font-size: 12px;
    font-weight: 600;
    text-align: left;
  }
  .ae-disclosure-btn:hover {
    color: var(--ui-text, var(--lung-text));
  }
  .ae-disclosure-label {
    display: inline-flex;
    align-items: center;
    gap: 6px;
  }
  .ae-chevron {
    font-size: 10px;
  }
  .ae-pill {
    padding: 1px 7px;
    border-radius: 999px;
    font-size: 11px;
    border: 1px solid var(--ui-border, var(--lung-border));
    background: var(--ui-surface, var(--lung-surface));
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
  .ae-reasoning-body {
    padding: 8px 10px 10px;
    border-top: 1px solid var(--ui-border, var(--lung-border));
  }
  .ae-reasoning-text {
    margin: 0;
    white-space: pre-wrap;
    overflow-wrap: anywhere;
    font-family: var(--ui-font-mono, var(--lung-font-mono));
    font-size: 12px;
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
  .ae-muted {
    font-size: 12px;
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
</style>
