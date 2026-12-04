<script lang="ts">
  import type { Snippet } from "svelte";

  let {
    title,
    subtitle = "",
    badgeLabel = "",
    badgeTone = "",
    open = $bindable(false),
    ariaLabel,
    el = $bindable<HTMLElement | null>(null),
    actions,
    children,
  }: {
    title: string;
    subtitle?: string;
    badgeLabel?: string;
    badgeTone?: "running" | "progress" | "insight" | "cost" | "failure" | "queued" | "";
    open?: boolean;
    ariaLabel?: string;
    el?: HTMLElement | null;
    actions?: Snippet;
    children: Snippet;
  } = $props();
</script>

<details class="panel accordion-panel" bind:open bind:this={el} aria-label={ariaLabel ?? title}>
  <summary class="accordion-head">
    <span class="accordion-title-group">
      <span class="accordion-chevron" aria-hidden="true">▸</span>
      <strong class="accordion-title">{title}</strong>
      {#if subtitle}
        <span class="muted accordion-sub">· {subtitle}</span>
      {/if}
    </span>
    <span class="accordion-right">
      {#if actions}
        <span
          class="accordion-actions"
          role="presentation"
          onclick={(e) => e.stopPropagation()}
        >
          {@render actions()}
        </span>
      {/if}
      {#if badgeLabel}
        <span class="badge {badgeTone}">{badgeLabel}</span>
      {/if}
    </span>
  </summary>
  <div class="accordion-body">
    {@render children()}
  </div>
</details>

<style>
  .accordion-panel {
    display: grid;
    gap: 0;
  }
  .accordion-head {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    flex-wrap: wrap;
    cursor: pointer;
    list-style: none;
    outline: none;
    user-select: none;
  }
  .accordion-head::-webkit-details-marker {
    display: none;
  }
  .accordion-title-group {
    display: inline-flex;
    align-items: baseline;
    flex-wrap: wrap;
    gap: 6px;
    min-width: 0;
    font-size: 14px;
  }
  .accordion-chevron {
    display: inline-block;
    font-size: 12px;
    color: var(--lung-text-muted);
    transition: transform 0.15s ease;
    width: 12px;
    flex-shrink: 0;
  }
  .accordion-panel[open] > .accordion-head .accordion-chevron {
    transform: rotate(90deg);
  }
  .accordion-title {
    font-weight: 600;
    color: var(--lung-text);
  }
  .accordion-sub {
    font-size: 12px;
    font-weight: 400;
  }
  .accordion-right {
    display: inline-flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
    flex-shrink: 0;
  }
  .accordion-actions {
    display: inline-flex;
    align-items: center;
    gap: 6px;
  }
  .accordion-body {
    margin-top: 12px;
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
  }
</style>
