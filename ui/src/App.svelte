<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    formatDuration,
    formatPicoUsd,
    sumPico,
    type AskRow,
    type FleetData,
    type ProjectProviders,
    type RegisterData,
  } from "./lib/gateway";

  const baseUrl = (import.meta.env.VITE_GATEWAY_URL as string | undefined) ?? "";
  const client = new GatewayClient(baseUrl);

  let fleet = $state.raw<FleetData | null>(null);
  let register = $state.raw<RegisterData | null>(null);
  let asks = $state.raw<AskRow[]>([]);
  let projects = $state.raw<ProjectProviders[]>([]);
  let asOfMs = $state<number | null>(null);
  let loading = $state(false);
  let errorMsg = $state<string | null>(null);
  let autoRefresh = $state(true);

  const workers = $derived(fleet?.sections.workers.map((w) => w.row) ?? []);
  const queueRows = $derived(fleet?.sections.queue.map((q) => q.row) ?? []);
  const queued = $derived(queueRows.filter((r) => r.state === "ready" || r.state === "held"));
  const blocked = $derived(queueRows.filter((r) => r.state === "blocked"));
  const alerts = $derived(fleet?.sections.alerts.map((a) => a.row) ?? []);
  const portfolio = $derived(fleet?.sections.portfolio.map((p) => p.row) ?? []);
  const totalSpentPico = $derived(sumPico(portfolio.map((p) => p.spent_pico)));
  const goals = $derived(register?.goals ?? []);
  const initiatives = $derived(register?.initiatives ?? []);

  async function refresh() {
    loading = true;
    errorMsg = null;
    try {
      const [f, r, d, p] = await Promise.all([
        client.fleet(),
        client.register(),
        client.decisions(),
        client.providers(),
      ]);
      fleet = f.data;
      register = r.data;
      asks = d.data.open_asks;
      projects = p.data.projects;
      asOfMs = f.as_of_ms;
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      loading = false;
    }
  }

  $effect(() => {
    refresh();
    if (!autoRefresh) return;
    const id = setInterval(refresh, 5000);
    return () => clearInterval(id);
  });
</script>

<main class="shell">
  <header class="topbar">
    <div>
      <h1>Fleet Oversight</h1>
      <span class="muted">
        {fleet ? `tenant: ${fleet.tenant}` : "connecting…"}
        {#if asOfMs !== null}
          · updated {new Date(asOfMs).toLocaleTimeString()}
        {/if}
      </span>
    </div>
    <div class="controls">
      <label class="toggle">
        <input type="checkbox" bind:checked={autoRefresh} />
        Auto-refresh (5s)
      </label>
      <button onclick={refresh} disabled={loading}>
        {loading ? "Refreshing…" : "Refresh"}
      </button>
    </div>
  </header>

  {#if errorMsg}
    <div class="banner-error" role="alert">Gateway error: {errorMsg}</div>
  {/if}

  <div class="grid">
    <section class="card">
      <h2>In-flight workers ({workers.length})</h2>
      {#if workers.length === 0}
        <p class="muted">No active workers.</p>
      {:else}
        <table>
          <thead><tr><th>Host</th><th>Item</th><th>Phase</th><th>Age</th><th>Idle</th><th>Spend</th></tr></thead>
          <tbody>
            {#each workers as w (`${w.host}:${w.instance}`)}
              <tr>
                <td class="mono">{w.host}</td>
                <td class="mono">{w.item}</td>
                <td><span class="badge running">{w.phase}</span></td>
                <td>{formatDuration(w.since_seconds)}</td>
                <td>{formatDuration(w.idle_seconds)}</td>
                <td class="mono">{formatPicoUsd(w.spent_pico)}</td>
              </tr>
            {/each}
          </tbody>
        </table>
      {/if}
    </section>

    <section class="card">
      <h2>Spend summary</h2>
      <div class="metric">{formatPicoUsd(totalSpentPico)} <span class="muted mono">({totalSpentPico} pico)</span></div>
      {#if portfolio.length > 0}
        <table>
          <thead><tr><th>Project</th><th>Spent</th><th>Budget</th><th>Ready / Held / Run / Blk</th></tr></thead>
          <tbody>
            {#each portfolio as p (p.project)}
              <tr>
                <td class="mono">{p.project}</td>
                <td class="mono">{formatPicoUsd(p.spent_pico)}</td>
                <td class="mono">{formatPicoUsd(p.budget_pico)}</td>
                <td class="mono">{p.ready} / {p.held} / {p.running} / {p.blocked}</td>
              </tr>
            {/each}
          </tbody>
        </table>
      {/if}
    </section>

    <section class="card">
      <h2>Queue &amp; blocks ({queued.length} queued · {blocked.length} blocked)</h2>
      {#if alerts.length > 0}
        <ul class="list">
          {#each alerts as a (`${a.kind}:${a.subject}`)}
            <li><span class="badge blocked">{a.kind}</span> <code class="mono">{a.subject}</code> ({a.project}) — {a.title}</li>
          {/each}
        </ul>
      {/if}
      {#if blocked.length > 0}
        <h3>Blocked</h3>
        <ul class="list">
          {#each blocked as b (b.id)}
            <li><span class="badge blocked">{b.block_kind ?? "blocked"}</span> <code class="mono">{b.id}</code> — {b.title}</li>
          {/each}
        </ul>
      {/if}
      {#if queued.length > 0}
        <h3>Queued</h3>
        <ul class="list">
          {#each queued as q (q.id)}
            <li><span class="badge {q.state}">{q.state}</span> <code class="mono">{q.id}</code> <span class="muted">[{q.project}]</span> — {q.title}</li>
          {/each}
        </ul>
      {/if}
      {#if alerts.length === 0 && blocked.length === 0 && queued.length === 0}
        <p class="muted">Queue is empty and clear.</p>
      {/if}
    </section>

    <section class="card">
      <h2>Needs decision ({asks.length})</h2>
      {#if asks.length === 0}
        <p class="muted">No open asks.</p>
      {:else}
        <ul class="list">
          {#each asks as a (a.ask_id)}
            <li>
              <span class="badge warn">{a.reason_code || "ask"}</span>
              <code class="mono">{a.ask_id}</code> (p{a.priority_rank}): {a.question}
            </li>
          {/each}
        </ul>
      {/if}
    </section>

    <section class="card">
      <h2>Register ({goals.length} goals · {initiatives.length} initiatives)</h2>
      {#if goals.length === 0 && initiatives.length === 0}
        <p class="muted">No register entries.</p>
      {:else}
        {#if goals.length > 0}
          <h3>Goals</h3>
          <ul class="list">
            {#each goals as g (g.slug)}
              <li><code class="mono">{g.slug}</code> (p{g.priority}) — {g.title}</li>
            {/each}
          </ul>
        {/if}
        {#if initiatives.length > 0}
          <h3>Initiatives</h3>
          <table>
            <thead><tr><th>Slug</th><th>Goal</th><th>Status</th><th>Next</th><th>Waits on</th></tr></thead>
            <tbody>
              {#each initiatives as i (i.slug)}
                <tr>
                  <td class="mono">{i.slug}</td>
                  <td class="mono">{i.goal_slug ?? "—"}</td>
                  <td><span class="badge">{i.status}</span></td>
                  <td>{i.next_step}</td>
                  <td class="muted">{i.waits_on}</td>
                </tr>
              {/each}
            </tbody>
          </table>
        {/if}
      {/if}
    </section>

    <section class="card">
      <h2>Providers ({projects.length} projects)</h2>
      {#if projects.length === 0}
        <p class="muted">No provider configurations.</p>
      {:else}
        {#each projects as proj (proj.project_id)}
          <div class="subblock">
            <h3>{proj.project}</h3>
            <div class="muted">Providers: {proj.providers.map((p) => `${p.ref} (${p.kind})`).join(", ") || "—"}</div>
            <ul class="list">
              {#each Object.entries(proj.models) as [cls, val] (cls)}
                {#if Array.isArray(val)}
                  <li><code class="mono">{cls}</code> → {val.map((h) => `${h.providerRef}/${h.model}`).join(" → ")}</li>
                {/if}
              {/each}
            </ul>
          </div>
        {/each}
      {/if}
    </section>
  </div>
</main>

<style>
  .shell { max-width: 1280px; margin: 0 auto; padding: 20px; }
  .topbar { display: flex; justify-content: space-between; align-items: center; gap: 16px; margin-bottom: 18px; border-bottom: 1px solid var(--lung-border); padding-bottom: 12px; }
  h1 { margin: 0; font-size: 20px; }
  h2 { margin: 0 0 10px; font-size: 15px; }
  h3 { margin: 12px 0 6px; font-size: 13px; color: var(--lung-text-muted); }
  .controls { display: flex; align-items: center; gap: 12px; }
  .toggle { display: flex; align-items: center; gap: 6px; color: var(--lung-text-muted); cursor: pointer; }
  button { background: var(--lung-accent); color: #08111f; border: 0; border-radius: 6px; padding: 7px 14px; font-weight: 600; cursor: pointer; }
  button:disabled { opacity: 0.6; cursor: wait; }
  .banner-error { background: #3b1419; border: 1px solid var(--lung-status-blocked); color: #fecaca; padding: 10px 12px; border-radius: var(--lung-radius); margin-bottom: 16px; }
  .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(420px, 1fr)); gap: 16px; }
  .card { background: var(--lung-surface); border: 1px solid var(--lung-border); border-radius: var(--lung-radius); padding: 14px 16px; }
  .metric { font-size: 22px; font-weight: 700; margin-bottom: 10px; }
  .muted { color: var(--lung-text-muted); }
  table { width: 100%; border-collapse: collapse; font-size: 13px; }
  th, td { text-align: left; padding: 6px 8px; border-bottom: 1px solid var(--lung-border); }
  th { color: var(--lung-text-muted); font-weight: 600; }
  .list { list-style: none; margin: 0; padding: 0; display: grid; gap: 6px; }
  .badge { display: inline-block; padding: 1px 7px; border-radius: 999px; font-size: 11px; font-weight: 600; background: var(--lung-surface-muted); border: 1px solid var(--lung-border); }
  .badge.running { color: var(--lung-status-running); border-color: var(--lung-status-running); }
  .badge.blocked { color: var(--lung-status-blocked); border-color: var(--lung-status-blocked); }
  .badge.warn { color: var(--lung-status-warn); border-color: var(--lung-status-warn); }
  .badge.ready { color: var(--lung-status-ok); border-color: var(--lung-status-ok); }
  .subblock + .subblock { margin-top: 12px; padding-top: 10px; border-top: 1px solid var(--lung-border); }
</style>
