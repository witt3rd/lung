<script lang="ts">
  import type { Snippet } from "svelte";

  let {
    emptyTitle = "No messages yet",
    emptyDescription = "Start a conversation below.",
    itemCount = 0,
    scrollKey = 0,
    children,
  }: {
    emptyTitle?: string;
    emptyDescription?: string;
    itemCount?: number;
    scrollKey?: number | string;
    children?: Snippet;
  } = $props();

  let viewport = $state<HTMLDivElement | null>(null);
  let pinnedToBottom = $state(true);

  function handleScroll() {
    if (!viewport) return;
    const distance = viewport.scrollHeight - viewport.scrollTop - viewport.clientHeight;
    pinnedToBottom = distance < 48;
  }

  $effect(() => {
    void itemCount;
    void scrollKey;
    if (!viewport || !pinnedToBottom) return;
    viewport.scrollTop = viewport.scrollHeight;
  });
</script>

<div
  class="ae-conversation"
  bind:this={viewport}
  onscroll={handleScroll}
  role="log"
  aria-live="polite"
>
  {#if itemCount === 0}
    <div class="ae-empty">
      <div class="ae-empty-title">{emptyTitle}</div>
      <div class="ae-empty-desc">{emptyDescription}</div>
    </div>
  {:else}
    <div class="ae-thread">
      {@render children?.()}
    </div>
  {/if}
</div>

<style>
  .ae-conversation {
    display: flex;
    flex-direction: column;
    min-width: 0;
    max-width: 100%;
    min-height: 280px;
    max-height: 62vh;
    overflow-x: hidden;
    overflow-y: auto;
    padding: 14px;
    background: var(--ui-bg, var(--lung-bg));
    border: 1px solid var(--ui-border, var(--lung-border));
    border-radius: var(--ui-radius, var(--lung-radius));
  }
  .ae-thread {
    display: grid;
    gap: 12px;
    align-content: start;
    min-width: 0;
  }
  .ae-empty {
    margin: auto;
    text-align: center;
    padding: 32px 16px;
    display: grid;
    gap: 6px;
  }
  .ae-empty-title {
    font-weight: 600;
    color: var(--ui-text, var(--lung-text));
  }
  .ae-empty-desc {
    font-size: 13px;
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
</style>
