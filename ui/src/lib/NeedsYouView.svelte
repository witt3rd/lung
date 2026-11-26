<script lang="ts">
  import type { AskRow } from "./gateway";

  let { asks }: { asks: AskRow[] | null } = $props();
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Needs you</h2>
      <p class="muted">Open asks waiting on an operator decision.</p>
    </div>
    {#if asks}
      <span class="muted">{asks.length} open</span>
    {/if}
  </div>

  {#if !asks}
    <p class="muted">Loading open asks…</p>
  {:else if asks.length === 0}
    <p class="muted">No open asks. The fleet is not waiting on you.</p>
  {:else}
    <ul class="stack-list">
      {#each asks as ask (ask.ask_id)}
        <li class="ask-card">
          <div class="row-between">
            <div class="ask-badges">
              <span class="badge warn">{ask.reason_code || "open ask"}</span>
              <span class="badge">priority {ask.priority_rank}</span>
              <span class="muted mono">{ask.ask_id}</span>
            </div>
            <span class="badge">{ask.status}</span>
          </div>
          <p class="ask-question">{ask.question}</p>
        </li>
      {/each}
    </ul>
  {/if}
</section>

<style>
  .stack-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 10px;
  }
  .ask-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 14px 16px;
    display: grid;
    gap: 8px;
    min-width: 0;
    overflow-wrap: anywhere;
    word-break: break-word;
  }
  .ask-badges {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }
  .ask-question {
    margin: 0;
    font-size: 15px;
    line-height: 1.5;
  }
</style>
