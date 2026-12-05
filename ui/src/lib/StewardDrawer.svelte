<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type ChatSessionRow,
    type ReportsViewData,
    type StewardCursorRow,
    type StewardReportItem,
  } from "./gateway";
  import Markdown from "./Markdown.svelte";
  import StewardChat from "./StewardChat.svelte";

  const REPORTS_PAGE_SIZE = 10;

  let {
    client,
    open = false,
    sessions,
    scopes,
    activeScope,
    seedContext = null,
    scopeLabel = "Root Portfolio",
    onClose,
    onSessionsRefresh,
  }: {
    client: GatewayClient;
    open: boolean;
    sessions: ChatSessionRow[] | null;
    scopes: Array<{ slug: string; label: string }>;
    activeScope: string;
    seedContext?: { id: number; project?: string | null; prompt: string; label?: string } | null;
    scopeLabel?: string;
    onClose: () => void;
    onSessionsRefresh: () => Promise<void>;
  } = $props();

  let activeTab = $state<"chat" | "reports">("chat");
  let reportsData = $state.raw<ReportsViewData | null>(null);
  let reportsLoading = $state(false);
  let reportsError = $state<string | null>(null);
  let reportProjectFilter = $state("");
  let reportStewardFilter = $state("");
  let reportQueryDraft = $state("");
  let reportQuery = $state("");
  let reportOffset = $state(0);
  let reportRefreshSeq = $state(0);
  let expandedReportIds = $state<string[]>([]);
  let lastSeedHandled = $state<number | null>(null);

  const reports = $derived(reportsData?.reports ?? []);
  const cursors = $derived(reportsData?.cursors ?? []);
  const totalReports = $derived(reportsData?.total ?? 0);
  const startIdx = $derived(totalReports === 0 ? 0 : reportOffset + 1);
  const endIdx = $derived(Math.min(reportOffset + reports.length, totalReports));
  const hasPrev = $derived(reportOffset > 0);
  const hasNext = $derived(reportOffset + REPORTS_PAGE_SIZE < totalReports);

  const filterProjects = $derived.by(() => {
    const out: Array<{ slug: string; label: string }> = [];
    const seen = new Set<string>();
    for (const s of scopes) {
      if (!s.slug || seen.has(s.slug)) continue;
      seen.add(s.slug);
      out.push(s);
    }
    for (const c of cursors) {
      const slug = c.project ?? c.project_id;
      if (!slug || seen.has(slug)) continue;
      seen.add(slug);
      out.push({ slug, label: slug });
    }
    return out;
  });

  const filterStewards = $derived.by(() => {
    const out: string[] = [];
    const seen = new Set<string>();
    for (const c of cursors) {
      const id = c.steward ?? c.steward_identity_id;
      if (!id || seen.has(id)) continue;
      seen.add(id);
      out.push(id);
    }
    for (const r of reports) {
      const id = r.steward || r.steward_identity_id;
      if (!id || seen.has(id)) continue;
      seen.add(id);
      out.push(id);
    }
    return out;
  });

  $effect(() => {
    if (seedContext && seedContext.id !== lastSeedHandled) {
      lastSeedHandled = seedContext.id;
      activeTab = "chat";
    }
  });

  $effect(() => {
    if (!open || activeTab !== "reports") return;
    const project = reportProjectFilter.trim() || undefined;
    const stewardId = reportStewardFilter.trim() || undefined;
    const q = reportQuery.trim() || undefined;
    const offset = reportOffset;
    const _seq = reportRefreshSeq;
    void _seq;

    let cancelled = false;
    reportsLoading = true;
    reportsError = null;

    client
      .reports({
        project,
        steward_id: stewardId,
        q,
        limit: REPORTS_PAGE_SIZE,
        offset,
      })
      .then((res) => {
        if (!cancelled) reportsData = res.data;
      })
      .catch((err) => {
        if (!cancelled) {
          reportsError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
      })
      .finally(() => {
        if (!cancelled) reportsLoading = false;
      });

    return () => {
      cancelled = true;
    };
  });

  function submitReportSearch(ev: SubmitEvent) {
    ev.preventDefault();
    reportQuery = reportQueryDraft.trim();
    reportOffset = 0;
  }

  function changeProjectFilter(value: string) {
    reportProjectFilter = value;
    reportOffset = 0;
  }

  function changeStewardFilter(value: string) {
    reportStewardFilter = value;
    reportOffset = 0;
  }

  function toggleExpanded(reportId: string) {
    if (expandedReportIds.includes(reportId)) {
      expandedReportIds = expandedReportIds.filter((id) => id !== reportId);
    } else {
      expandedReportIds = [...expandedReportIds, reportId];
    }
  }

  function formatEpoch(sec: number): string {
    if (!sec) return "—";
    return new Date(sec * 1000).toLocaleString();
  }

  function formatIso(iso: string | null): string {
    if (!iso) return "—";
    const d = new Date(iso);
    return Number.isNaN(d.getTime()) ? iso : d.toLocaleString();
  }

  function statusBadgeClass(status: string): string {
    const s = status.trim().toLowerCase();
    if (s === "active" || s === "ok" || s === "healthy") return "ready";
    if (s === "quiet" || s === "idle") return "";
    if (s === "blocked" || s === "error" || s === "critical") return "blocked";
    if (s === "warn" || s === "attention" || s === "degraded") return "warn";
    return "insight";
  }

  function reportStatus(r: StewardReportItem): string {
    const raw = r.report_body?.status;
    return typeof raw === "string" && raw.trim() ? raw.trim() : "recorded";
  }

  function reportMetrics(r: StewardReportItem): Array<[string, string]> {
    const out: Array<[string, string]> = [];
    for (const [k, v] of Object.entries(r.report_body ?? {})) {
      if (k === "status" || k === "steward" || k === "project" || k === "narrative" || k === "summary" || k === "mentioned_refs") continue;
      if (typeof v === "number" || typeof v === "string" || typeof v === "boolean") {
        out.push([k, String(v)]);
      }
    }
    return out;
  }

  function cursorLabel(c: StewardCursorRow): string {
    return c.steward ?? c.steward_identity_id;
  }
</script>

{#if open}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Contextual Steward Drawer">
    <div class="steward-drawer">
      <div class="panel-head">
        <div>
          <div class="badge-row">
            <span class="badge insight">Steward</span>
            <span class="badge mono">{scopeLabel}</span>
          </div>
          <h3>{activeTab === "reports" ? "Steward Reports Feed" : "Contextual Steward Chat"}</h3>
        </div>
        <div class="drawer-head-actions">
          <div class="tab-strip" role="tablist" aria-label="Steward drawer sections">
            <button
              type="button"
              role="tab"
              aria-selected={activeTab === "chat"}
              class="btn-ghost btn-sm tab-btn"
              class:active={activeTab === "chat"}
              onclick={() => (activeTab = "chat")}
            >
              Chat
            </button>
            <button
              type="button"
              role="tab"
              aria-selected={activeTab === "reports"}
              class="btn-ghost btn-sm tab-btn"
              class:active={activeTab === "reports"}
              onclick={() => (activeTab = "reports")}
            >
              Reports{#if totalReports > 0} ({totalReports}){/if}
            </button>
          </div>
          <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
        </div>
      </div>

      {#if activeTab === "chat"}
        <StewardChat
          {client}
          {sessions}
          {scopes}
          {activeScope}
          {seedContext}
          {onSessionsRefresh}
        />
      {:else}
        <section class="reports-feed" aria-label="Steward reports feed">
          <div class="panel-head">
            <div class="filters">
              <label class="filter-field">
                <span class="muted">Project</span>
                <select
                  value={reportProjectFilter}
                  onchange={(e) => changeProjectFilter((e.currentTarget as HTMLSelectElement).value)}
                >
                  <option value="">All projects</option>
                  {#each filterProjects as p (p.slug)}
                    <option value={p.slug}>{p.label}</option>
                  {/each}
                </select>
              </label>

              <label class="filter-field">
                <span class="muted">Steward</span>
                <select
                  value={reportStewardFilter}
                  onchange={(e) => changeStewardFilter((e.currentTarget as HTMLSelectElement).value)}
                >
                  <option value="">All stewards</option>
                  {#each filterStewards as st (st)}
                    <option value={st}>{st}</option>
                  {/each}
                </select>
              </label>

              <form class="search-form" onsubmit={submitReportSearch}>
                <input
                  type="search"
                  placeholder="Search reports…"
                  bind:value={reportQueryDraft}
                  aria-label="Search steward reports"
                />
                <button type="submit" class="btn-ghost btn-sm">Search</button>
              </form>
            </div>

            <button
              type="button"
              class="btn-ghost btn-sm"
              disabled={reportsLoading}
              onclick={() => (reportRefreshSeq += 1)}
            >
              {reportsLoading ? "Loading…" : "Refresh"}
            </button>
          </div>

          {#if reportsError}
            <div class="banner-error" role="alert">{reportsError}</div>
          {/if}

          {#if cursors.length > 0}
            <div class="cursors-strip" aria-label="Steward outcome cursors">
              {#each cursors as cur (`${cur.project_id}:${cur.steward_identity_id}`)}
                <div class="cursor-pill">
                  <div class="badge-row">
                    <span class="badge insight mono">{cursorLabel(cur)}</span>
                    {#if cur.project}
                      <span class="badge mono">{cur.project}</span>
                    {/if}
                    {#if cur.last_reported_status}
                      <span class="badge {statusBadgeClass(cur.last_reported_status)}">{cur.last_reported_status}</span>
                    {/if}
                  </div>
                  <div class="muted mono cursor-meta">
                    <span>msg #{cur.last_seen_outcome_msg_id}</span>
                    <span>· reported {formatIso(cur.last_reported_at)}</span>
                  </div>
                </div>
              {/each}
            </div>
          {/if}

          {#if reportsLoading && !reportsData}
            <p class="muted">Loading steward reports…</p>
          {:else if reports.length === 0}
            <p class="muted">No steward reports match the current filter.</p>
          {:else}
            <ul class="reports-list">
              {#each reports as rep (rep.report_id)}
                {@const isExpanded = expandedReportIds.includes(rep.report_id)}
                {@const metrics = reportMetrics(rep)}
                <li class="report-card">
                  <div class="panel-head">
                    <div class="badge-row">
                      <span class="badge insight mono">{rep.steward}</span>
                      {#if rep.project}
                        <span class="badge mono">{rep.project}</span>
                      {/if}
                      <span class="badge {statusBadgeClass(reportStatus(rep))}">{reportStatus(rep)}</span>
                      <span class="badge mono">cursor #{rep.cursor_outcome_msg_id}</span>
                    </div>
                    <span class="muted mono report-time">{formatEpoch(rep.reported_at)}</span>
                  </div>

                  <p class="report-summary">{rep.summary_text}</p>

                  {#if metrics.length > 0}
                    <div class="badge-row">
                      {#each metrics as [k, v] (k)}
                        <span class="badge mono">{k}: {v}</span>
                      {/each}
                    </div>
                  {/if}

                  {#if rep.mentioned_refs.length > 0}
                    <div class="badge-row">
                      {#each rep.mentioned_refs as ref (`${ref.kind}:${ref.id}`)}
                        <span class="badge mono">{ref.kind}: {ref.label}</span>
                      {/each}
                    </div>
                  {/if}

                  <div class="row-between">
                    <span class="muted mono report-id">{rep.report_id} · to {rep.recipient}</span>
                    {#if rep.narrative && rep.narrative !== rep.summary_text}
                      <button
                        type="button"
                        class="btn-ghost btn-sm"
                        aria-expanded={isExpanded}
                        onclick={() => toggleExpanded(rep.report_id)}
                      >
                        {isExpanded ? "Hide Narrative" : "Show Narrative"}
                      </button>
                    {/if}
                  </div>

                  {#if isExpanded}
                    <div class="report-narrative">
                      <Markdown text={rep.narrative} />
                    </div>
                  {/if}
                </li>
              {/each}
            </ul>

            <div class="pager">
              <span class="muted">Showing {startIdx}–{endIdx} of {totalReports}</span>
              <div class="pager-actions">
                <button
                  type="button"
                  class="btn-ghost btn-sm"
                  disabled={!hasPrev || reportsLoading}
                  onclick={() => (reportOffset = Math.max(0, reportOffset - REPORTS_PAGE_SIZE))}
                >
                  Previous
                </button>
                <button
                  type="button"
                  class="btn-ghost btn-sm"
                  disabled={!hasNext || reportsLoading}
                  onclick={() => (reportOffset = reportOffset + REPORTS_PAGE_SIZE)}
                >
                  Next
                </button>
              </div>
            </div>
          {/if}
        </section>
      {/if}
    </div>
  </div>
{/if}

<style>
  .drawer-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: flex;
    justify-content: flex-end;
    z-index: 50;
  }
  .steward-drawer {
    width: min(820px, 100%);
    height: 100%;
    overflow-y: auto;
    background: var(--lung-surface);
    border-left: 1px solid var(--lung-border);
    padding: 20px;
    display: grid;
    align-content: start;
    gap: 16px;
  }
  .steward-drawer h3 {
    margin: 6px 0 0;
    font-size: 16px;
    color: var(--lung-text);
  }
  .badge-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .drawer-head-actions {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    align-items: center;
  }
  .tab-strip {
    display: inline-flex;
    gap: 6px;
    align-items: center;
  }
  .tab-btn.active {
    background: var(--lung-accent);
    color: var(--lung-accent-fg);
    border-color: var(--lung-accent);
  }
  .reports-feed {
    display: grid;
    gap: 12px;
    min-width: 0;
  }
  .search-form {
    display: inline-flex;
    gap: 6px;
    align-items: center;
    min-width: 0;
  }
  .cursors-strip {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
    gap: 8px;
  }
  .cursor-pill {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 8px 10px;
    display: grid;
    gap: 4px;
    min-width: 0;
  }
  .cursor-meta {
    font-size: 11px;
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }
  .reports-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 10px;
    min-width: 0;
  }
  .report-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 12px 14px;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .report-time,
  .report-id {
    font-size: 11px;
  }
  .report-summary {
    margin: 0;
    color: var(--lung-text);
    overflow-wrap: break-word;
  }
  .report-narrative {
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 10px 12px;
    min-width: 0;
  }
  @media (max-width: 640px) {
    .steward-drawer {
      width: 100%;
      padding: 14px 12px;
      border-left: none;
    }
    .search-form {
      width: 100%;
    }
    .search-form input {
      flex: 1 1 auto;
      min-width: 0;
    }
  }
</style>
