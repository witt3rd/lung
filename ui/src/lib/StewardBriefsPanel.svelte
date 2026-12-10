<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type ReportsViewData,
    type StewardCursorRow,
  } from "./gateway";

  let {
    client,
    activeScope = "all",
  }: {
    client: GatewayClient;
    activeScope?: string;
    scopes?: Array<{ slug: string; label: string }>;
  } = $props();

  let data = $state.raw<ReportsViewData | null>(null);
  let loading = $state(false);
  let error = $state<string | null>(null);
  let refreshSeq = $state(0);

  $effect(() => {
    const _seq = refreshSeq;
    const proj = activeScope && activeScope !== "all" ? activeScope : undefined;
    let cancelled = false;
    loading = true;
    error = null;
    client
      .reports({ project: proj, limit: 1, offset: 0 })
      .then((res) => {
        if (!cancelled) data = res.data;
      })
      .catch((e) => {
        if (!cancelled) error = e instanceof GatewayError ? `${e.code}: ${e.message}` : String(e);
      })
      .finally(() => {
        if (!cancelled) loading = false;
      });
    return () => {
      cancelled = true;
    };
  });

  type ParsedCursor = { health: string; ready: number; blocked: number; asks: number };

  function parseCursorStatus(raw: string | null | undefined): ParsedCursor | null {
    if (!raw) return null;
    const parts = raw.split("|").map((s) => s.trim()).filter(Boolean);
    if (parts.length === 0) return null;
    const health = parts[0] || "unknown";
    let ready = 0;
    let blocked = 0;
    let asks = 0;
    for (const p of parts.slice(1)) {
      const [k, v] = p.split("=");
      const n = Number(v);
      if (!Number.isFinite(n)) continue;
      if (k === "ready") ready = n;
      else if (k === "blocked") blocked = n;
      else if (k === "asks") asks = n;
    }
    return { health, ready, blocked, asks };
  }

  function formatRelTime(iso: string | null | undefined): string {
    if (!iso) return "—";
    const ms = Date.parse(iso);
    if (!Number.isFinite(ms)) return iso;
    const diffS = Math.max(0, Math.floor((Date.now() - ms) / 1000));
    if (diffS < 60) return `${diffS}s ago`;
    if (diffS < 3600) return `${Math.floor(diffS / 60)}m ago`;
    if (diffS < 86400) return `${Math.floor(diffS / 3600)}h ago`;
    return `${Math.floor(diffS / 86400)}d ago`;
  }

  const primaryCursors = $derived.by(() => {
    const all = data?.cursors ?? [];
    const byProject = new Map<string, StewardCursorRow>();
    for (const c of all) {
      const proj = c.project || c.project_id;
      if (!proj) continue;
      const expected = `steward:${proj}`;
      const existing = byProject.get(proj);
      if (!existing || (c.steward === expected && existing.steward !== expected)) {
        byProject.set(proj, c);
      }
    }
    return Array.from(byProject.entries()).map(([project, cursor]) => ({ project, cursor }));
  });
</script>

<div class="hood-card stewards-card">
  <div class="panel-head">
    <div>
      <h3>Project stewards</h3>
      <p class="muted">Last check-in status per project steward.</p>
    </div>
    <button type="button" class="btn-ghost btn-sm" onclick={() => (refreshSeq += 1)}>Refresh</button>
  </div>

  {#if error}
    <p class="error-text">{error}</p>
  {:else if loading && !data}
    <p class="muted">Loading steward status…</p>
  {:else if primaryCursors.length === 0}
    <p class="muted">No steward check-ins recorded yet.</p>
  {:else}
    <div class="cursor-strip" role="list" aria-label="Project stewards">
      {#each primaryCursors as { project, cursor } (project)}
        {@const parsed = parseCursorStatus(cursor.last_reported_status)}
        <div class="cursor-pill" role="listitem">
          <div class="cursor-pill-top">
            <strong>{project}</strong>
            {#if parsed}
              <span class="badge" class:ok={parsed.blocked === 0 && parsed.asks === 0} class:warn={parsed.blocked > 0 || parsed.asks > 0}>
                {parsed.blocked > 0 ? `${parsed.blocked} blocked` : parsed.asks > 0 ? `${parsed.asks} asks` : "Healthy"}
              </span>
            {/if}
          </div>
          <div class="cursor-pill-meta muted">
            {#if parsed}
              <span>{parsed.ready} ready · {parsed.blocked} blocked · {parsed.asks} asks</span>
            {:else}
              <span>{cursor.steward ?? "steward"}</span>
            {/if}
            <span>· {formatRelTime(cursor.last_reported_at)}</span>
          </div>
        </div>
      {/each}
    </div>
  {/if}
</div>

<style>
  .stewards-card {
    display: flex;
    flex-direction: column;
    gap: 0.75rem;
  }
  .cursor-strip {
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(220px, 1fr));
    gap: 0.5rem;
  }
  .cursor-pill {
    padding: 0.65rem 0.8rem;
    border-radius: 0.5rem;
    border: 1px solid var(--border);
    background: var(--bg-subtle);
    display: flex;
    flex-direction: column;
    gap: 0.25rem;
  }
  .cursor-pill-top {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 0.5rem;
  }
  .cursor-pill-meta {
    font-size: 0.78rem;
    display: flex;
    flex-wrap: wrap;
    gap: 0.35rem;
  }
</style>
