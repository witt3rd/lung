<script lang="ts">
  let {
    promptTokens = 0,
    cachedTokens = 0,
    outputTokens = 0,
    spentPico = null,
    cacheShareMillionths = null,
  }: {
    promptTokens?: number;
    cachedTokens?: number;
    outputTokens?: number;
    spentPico?: string | null;
    cacheShareMillionths?: number | null;
  } = $props();

  function formatSpend(pico: string | null): string {
    if (pico === null || !/^\d+$/.test(pico)) return "—";
    const v = BigInt(pico);
    const whole = v / 1_000_000_000_000n;
    const rem = v % 1_000_000_000_000n;
    const cents = rem / 10_000_000_000n;
    const sub = (rem / 100_000_000n) % 100n;
    if (whole === 0n && cents === 0n && v > 0n) {
      return `$0.00${String(sub).padStart(2, "0")}`;
    }
    return `$${whole}.${String(cents).padStart(2, "0")}`;
  }

  const cachePct = $derived.by(() => {
    if (cacheShareMillionths !== null && cacheShareMillionths !== undefined) {
      return Math.round(cacheShareMillionths / 10_000);
    }
    if (promptTokens > 0) {
      return Math.round((cachedTokens * 100) / promptTokens);
    }
    return null;
  });

  const spendUsd = $derived(formatSpend(spentPico));
</script>

<div class="ae-meter" aria-label="Context and spend meter">
  <div class="ae-meter-item">
    <span class="ae-meter-label">Prompt</span>
    <span class="ae-meter-val">{promptTokens.toLocaleString()} tok</span>
  </div>
  <div class="ae-meter-item">
    <span class="ae-meter-label">Cached</span>
    <span class="ae-meter-val">
      {cachedTokens.toLocaleString()}
      {#if cachePct !== null}
        <span class="ae-meter-pct">({cachePct}%)</span>
      {:else}
        <span class="ae-meter-pct">(—)</span>
      {/if}
    </span>
  </div>
  {#if outputTokens > 0}
    <div class="ae-meter-item">
      <span class="ae-meter-label">Output</span>
      <span class="ae-meter-val">{outputTokens.toLocaleString()} tok</span>
    </div>
  {/if}
  <div class="ae-meter-item">
    <span class="ae-meter-label">Spend</span>
    <span class="ae-meter-val">{spendUsd}</span>
  </div>
  {#if cachePct !== null}
    <div class="ae-meter-bar" title="Cache hit rate: {cachePct}%">
      <div class="ae-meter-fill" style="width: {Math.min(100, Math.max(0, cachePct))}%"></div>
    </div>
  {/if}
</div>

<style>
  .ae-meter {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 8px 16px;
    padding: 8px 12px;
    background: var(--ui-surface-muted, var(--lung-surface-muted));
    border: 1px solid var(--ui-border, var(--lung-border));
    border-radius: 6px;
    font-size: 12px;
  }
  .ae-meter-item {
    display: inline-flex;
    align-items: baseline;
    gap: 6px;
    white-space: nowrap;
    flex-shrink: 0;
  }
  .ae-meter-label {
    color: var(--ui-text-muted, var(--lung-text-muted));
    font-weight: 600;
  }
  .ae-meter-val {
    font-family: var(--ui-font-mono, var(--lung-font-mono));
    color: var(--ui-text, var(--lung-text));
  }
  .ae-meter-pct {
    color: var(--ui-status-ok, var(--lung-status-ok));
  }
  .ae-meter-bar {
    flex: 1 1 80px;
    min-width: 64px;
    height: 5px;
    background: var(--ui-bg, var(--lung-bg));
    border-radius: 999px;
    overflow: hidden;
    border: 1px solid var(--ui-border, var(--lung-border));
  }
  .ae-meter-fill {
    height: 100%;
    background: var(--ui-status-ok, var(--lung-status-ok));
    transition: width 180ms ease;
  }
</style>
