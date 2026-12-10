<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type ReportsViewData,
    type StewardCursorRow,
    type StewardReportItem,
  } from "./gateway";
  import Markdown from "./Markdown.svelte";

  const PAGE_SIZE = 20;

  let {
    client,
    activeScope = "all",
    scopes = [],
  }: {
    client: GatewayClient;
    activeScope?: string;
    scopes?: Array<{ slug: string; label: string }>;
  } = $props();

  let data = $state.raw<ReportsViewData | null>(null);
  let loading = $state(false);
  let error = $state<string | null>(null);
  let selectedProject = $state("");
  let changesOnly = $state(true);
  let queryDraft = $state("");
  let query = $state("");
  let offset = $state(0);
  let refreshSeq = $state(0);
  let expandedIds = $state<string[]>([]);

  $effect(() => {
    const scope = activeScope && activeScope !== "all" ? activeScope : "";
    selectedProject = scope;
    offset = 0;
  });

  $effect(() => {
    const _seq = refreshSeq;
    const proj = selectedProject || undefined;
    const q = query.trim() || undefined;
    const off = offset;
    let cancelled = false;
    loading = true;
    error = null;
    client
      .reports({ project: proj, q, limit: PAGE_SIZE, offset: off })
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

  type ParsedCursor = {
    health: string;
    ready: number;
    blocked: number;
    asks: number;
  };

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

  type ParsedBrief = {
    health: string;
    landed: number;
    blocked: number;
    other: number;
    proposals: number;
    openReady: number;
    openBlocked: number;
    openAsks: number;
    hasChange: boolean;
    narrative: string;
  };

  function parseBrief(r: StewardReportItem): ParsedBrief {
    const body = r.report_body ?? {};
    const raw =
      (typeof body.summary === "string" && body.summary) ||
      (typeof body.narrative === "string" && body.narrative) ||
      r.summary ||
      "";
    const num = (re: RegExp) => {
      const m = raw.match(re);
      return m ? Number(m[1]) || 0 : 0;
    };
    const healthM = raw.match(/scoreboard:\s*([a-zA-Z_-]+)/i);
    const health = healthM ? healthM[1].toLowerCase() : typeof body.status === "string" ? body.status : "recorded";
    const landed = num(/changed:[^|]*?(\d+)\s+landed/i);
    const blocked = num(/changed:[^|]*?(\d+)\s+blocked/i);
    const other = num(/changed:[^|]*?(\d+)\s+other/i);
    const proposals = num(/(\d+)\s+(?:shadow\s+)?proposals?/i);
    const openReady = num(/open:[^|]*?(\d+)\s+ready/i);
    const openBlocked = num(/open:[^|]*?(\d+)\s+blocked/i);
    const openAsks = num(/open:[^|]*?(\d+)\s+asks?/i);
    const isBoilerplate = /^scoreboard:\s*[a-zA-Z_-]+\s*\|/i.test(raw.trim());
    const hasChange = landed > 0 || blocked > 0 || other > 0 || openAsks > 0 || !isBoilerplate;
    const narrative = isBoilerplate ? "" : raw;
    return { health, landed, blocked, other, proposals, openReady, openBlocked, openAsks, hasChange, narrative };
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

  function briefHeadline(b: ParsedBrief): string {
    const bits: string[] = [];
    if (b.landed > 0) bits.push(`${b.landed} landed`);
    if (b.blocked > 0) bits.push(`${b.blocked} blocked`);
    if (b.other > 0) bits.push(`${b.other} updated`);
    if (b.openAsks > 0) bits.push(`${b.openAsks} open ${b.openAsks === 1 ? "ask" : "asks"}`);
    if (bits.length > 0) return bits.join(" · ");
    if (b.narrative) return b.narrative.split("\n")[0].slice(0, 120);
    return "No changes since previous check";
  }

  const primaryCursors = $derived.by(() => {
    const all = data?.cursors ?? [];
    const byProject = new Map<string, StewardCursorRow>();
    for (const c of all) {
      const proj = c.project || c.project_id;
      if (!proj) continue;
      const expectedSteward = `steward:${proj}`;
      const existing = byProject.get(proj);
      if (!existing) {
        byProject.set(proj, c);
      } else if (c.steward === expectedSteward && existing.steward !== expectedSteward) {
        byProject.set(proj, c);
      }
    }
    return Array.from(byProject.entries()).map(([project, cursor]) => ({ project, cursor }));
  });

  const projectOptions = $derived.by(() => {
    const out: Array<{ slug: string; label: string }> = [];
    const seen = new Set<string>();
    for (const s of scopes) {
      if (!s.slug || s.slug === "all" || seen.has(s.slug)) continue;
      seen.add(s.slug);
      out.push(s);
    }
    for (const { project } of primaryCursors) {
      if (!project || seen.has(project)) continue;
      seen.add(project);
      out.push({ slug: project, label: project });
    }
    return out;
  });

  const rawReports = $derived(data?.reports ?? []);
  const visibleReports = $derived.by(() => {
    return rawReports
      .map((r) => ({ row: r, parsed: parseBrief(r) }))
      .filter(({ parsed }) => !changesOnly || parsed.hasChange);
  });
  const totalReports = $derived(data?.total ?? 0);
  const hasPrev = $derived(offset > 0);
  const hasNext = $derived(offset + PAGE_SIZE < totalReports);

  function toggleExpand(id: string) {
    expandedIds = expandedIds.includes(id)
      ? expandedIds.filter((x) => x !== id)
      : [...expandedIds, id];
  }

  function selectProject(slug: string) {
    selectedProject = selectedProject === slug ? "" : slug;
    offset = 0;
  }

  function submitSearch(e: SubmitEvent) {
    e.preventDefault();
    query = queryDraft.trim();
    offset = 0;
  }
</script>

<div class="hood-card briefs-card">
  <div class="panel-head">
    <div>
      <h3>Steward briefs</h3>
      <p class="muted">Per-project steward check-ins and historical wake summaries.</p>
    </div>
    <div class="head-actions">
      <label class="toggle-chip">
        <input type="checkbox" bind:checked={changesOnly} />
        <span>Changes only</span>
      </label>
      <button type="button" class="btn-ghost btn-sm" onclick={() => (refreshSeq += 1)}>Refresh</button>
    </div>
  </div>

  {#if primaryCursors.length > 0}
    <div class="cursor-strip" role="list" aria-label="Project stewards">
      {#each primaryCursors as { project, cursor } (project)}
        {@const parsed = parseCursorStatus(cursor.last_reported_status)}
        {@const isSelected = selectedProject === project}
        <button
          type="button"
          class="cursor-pill"
          class:selected={isSelected}
          onclick={() => selectProject(project)}
        >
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
        </button>
      {/each}
    </div>
  {/if}

  <div class="briefs-controls">
    <select
      aria-label="Filter by project"
      value={selectedProject}
      onchange={(e) => {
        selectedProject = (e.currentTarget as HTMLSelectElement).value;
        offset = 0;
      }}
    >
      <option value="">All projects</option>
      {#each projectOptions as p (p.slug)}
        <option value={p.slug}>{p.label}</option>
      {/each}
    </select>
    <form class="briefs-search" onsubmit={submitSearch}>
      <input type="search" bind:value={queryDraft} placeholder="Search briefs..." />
      <button type="submit" class="btn-ghost btn-sm">Search</button>
    </form>
  </div>

  {#if error}
    <p class="error-text">{error}</p>
  {:else if loading && !data}
    <p class="muted">Loading steward briefs…</p>
  {:else if visibleReports.length === 0}
    <p class="muted">
      {#if changesOnly && rawReports.length > 0}
        No changes in this page ({rawReports.length} quiet check-ins hidden). Uncheck "Changes only" to inspect all wakes.
      {:else}
        No steward briefs recorded for this filter.
      {/if}
    </p>
  {:else}
    <div class="briefs-list">
      {#each visibleReports as { row, parsed } (row.report_id)}
        {@const isOpen = expandedIds.includes(row.report_id)}
        <article class="brief-row" class:open={isOpen}>
          <button
            type="button"
            class="brief-summary-btn"
            aria-expanded={isOpen}
            onclick={() => toggleExpand(row.report_id)}
          >
            <div class="brief-main">
              <div class="brief-badges">
                <span class="badge">{row.project ?? "project"}</span>
                {#if parsed.landed > 0}
                  <span class="badge ok">+{parsed.landed} landed</span>
                {/if}
                {#if parsed.blocked > 0}
                  <span class="badge warn">{parsed.blocked} blocked</span>
                {/if}
                {#if parsed.openAsks > 0}
                  <span class="badge warn">{parsed.openAsks} asks</span>
                {/if}
              </div>
              <span class="brief-headline">{briefHeadline(parsed)}</span>
            </div>
            <div class="brief-right muted">
              <span>{formatRelTime(row.created_at)}</span>
              <span class="chev">{isOpen ? "▾" : "▸"}</span>
            </div>
          </button>

          {#if isOpen}
            <div class="brief-detail">
              {#if parsed.narrative}
                <Markdown source={parsed.narrative} />
              {:else}
                <p class="muted">
                  Status: <strong>{parsed.health}</strong> ·
                  Changed: {parsed.landed} landed, {parsed.blocked} blocked, {parsed.other} other ·
                  Queue: {parsed.openReady} ready, {parsed.openBlocked} blocked, {parsed.openAsks} asks
                  {#if parsed.proposals > 0}· {parsed.proposals} proposals{/if}
                </p>
              {/if}
              <details class="brief-tech">
                <summary class="muted">Technical details</summary>
                <div class="mono muted brief-tech-meta">
                  <span>Steward: {row.steward || row.steward_identity_id}</span>
                  {#if row.cursor_msg_id != null}<span>· Cursor #{row.cursor_msg_id}</span>{/if}
                  <span>· {new Date(row.created_at).toLocaleString()}</span>
                </div>
                <pre class="json-pre">{JSON.stringify(row.report_body, null, 2)}</pre>
              </details>
            </div>
          {/if}
        </article>
      {/each}
    </div>

    <div class="briefs-pager">
      <span class="muted">
        Showing {visibleReports.length} of {rawReports.length} on this page ({totalReports} total wakes)
      </span>
      <div class="head-actions">
        <button
          type="button"
          class="btn-ghost btn-sm"
          disabled={!hasPrev}
          onclick={() => (offset = Math.max(0, offset - PAGE_SIZE))}
        >
          Newer
        </button>
        <button
          type="button"
          class="btn-ghost btn-sm"
          disabled={!hasNext}
          onclick={() => (offset = offset + PAGE_SIZE)}
        >
          Older
        </button>
      </div>
    </div>
  {/if}
</div>

<style>
  .briefs-card {
    display: flex;
    flex-direction: column;
    gap: 0.75rem;
  }
  .toggle-chip {
    display: inline-flex;
    align-items: center;
    gap: 0.4rem;
    font-size: 0.8rem;
    color: var(--text-muted);
    cursor: pointer;
  }
  .cursor-strip {
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(210px, 1fr));
    gap: 0.5rem;
  }
  .cursor-pill {
    text-align: left;
    padding: 0.6rem 0.75rem;
    border-radius: 0.5rem;
    border: 1px solid var(--border);
    background: var(--bg-subtle);
    color: inherit;
    cursor: pointer;
    display: flex;
    flex-direction: column;
    gap: 0.25rem;
  }
  .cursor-pill:hover {
    border-color: var(--accent);
  }
  .cursor-pill.selected {
    border-color: var(--accent);
    background: color-mix(in srgb, var(--accent) 12%, transparent);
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
  .briefs-controls {
    display: flex;
    flex-wrap: wrap;
    gap: 0.5rem;
    align-items: center;
  }
  .briefs-search {
    display: flex;
    gap: 0.4rem;
    flex: 1;
    min-width: 180px;
  }
  .briefs-search input {
    flex: 1;
  }
  .briefs-list {
    display: flex;
    flex-direction: column;
    gap: 0.4rem;
  }
  .brief-row {
    border: 1px solid var(--border);
    border-radius: 0.5rem;
    overflow: hidden;
  }
  .brief-summary-btn {
    width: 100%;
    text-align: left;
    background: transparent;
    border: 0;
    color: inherit;
    padding: 0.6rem 0.75rem;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 0.75rem;
    cursor: pointer;
  }
  .brief-summary-btn:hover {
    background: var(--bg-hover);
  }
  .brief-main {
    display: flex;
    flex-direction: column;
    gap: 0.25rem;
    min-width: 0;
  }
  .brief-badges {
    display: flex;
    flex-wrap: wrap;
    gap: 0.35rem;
    align-items: center;
  }
  .brief-headline {
    font-size: 0.88rem;
  }
  .brief-right {
    display: flex;
    align-items: center;
    gap: 0.5rem;
    font-size: 0.78rem;
    white-space: nowrap;
  }
  .brief-detail {
    padding: 0.65rem 0.75rem 0.75rem;
    border-top: 1px solid var(--border);
    background: var(--bg-subtle);
    display: flex;
    flex-direction: column;
    gap: 0.5rem;
  }
  .brief-tech summary {
    cursor: pointer;
    font-size: 0.78rem;
  }
  .brief-tech-meta {
    font-size: 0.75rem;
    margin: 0.4rem 0;
    display: flex;
    flex-wrap: wrap;
    gap: 0.35rem;
  }
  .briefs-pager {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 0.5rem;
    font-size: 0.8rem;
    padding-top: 0.25rem;
  }
</style>
