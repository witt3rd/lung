<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    type BacklogEntry,
    type BacklogViewData,
    type GoalDetailData,
    type GoalDetailInitiative,
    type GoalOverviewRow,
    type InitiativeRow,
  } from "./gateway";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import StoryEvidence from "./StoryEvidence.svelte";
  import AnnotationsPanel from "./AnnotationsPanel.svelte";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import WorkUnitDrawer from "./WorkUnitDrawer.svelte";
  import { shortTaskTitle } from "./taskTitle";
  import { completionPct, formatCompletionSummary, formatKrTarget, formatKrValue, initiativeBadge, krStatusClass } from "./okr";

  let {
    client,
    goalId,
    summary = null,
    onBack,
    onRefresh,
    onAskSteward,
  }: {
    client: GatewayClient;
    goalId: string;
    summary?: GoalOverviewRow | null;
    onBack: () => void;
    onRefresh: () => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let detail = $state.raw<GoalDetailData | null>(null);
  let backlogData = $state.raw<BacklogViewData | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);

  let selectedInitiative = $state<InitiativeRow | null>(null);
  let historyId = $state<string | null>(null);
  let selectedAskId = $state<string | null>(null);
  let selectedItemId = $state<string | null>(null);
  let showAllWaiting = $state(false);
  let addKrOpen = $state(false);
  let krMetricKey = $state("block_rate_pm");
  let krCustomKey = $state("");
  let krLabel = $state("");
  let krComparator = $state<"<=" | ">=" | "==">("<=");
  let krTarget = $state(50);
  let krUnit = $state("permille");
  let krBusy = $state(false);
  let krError = $state<string | null>(null);

  const BUILTIN_METRICS: Array<{ key: string; label: string; unit: string; comp: "<=" | ">=" | "=="; target: number }> = [
    { key: "block_rate_pm", label: "Block rate (<5%)", unit: "permille", comp: "<=", target: 50 },
    { key: "p50_tier1_seconds", label: "Tier 1 p50 (<60s)", unit: "s", comp: "<=", target: 60 },
    { key: "wedged_workers", label: "Zero wedged workers", unit: "workers", comp: "==", target: 0 },
    { key: "active_telemetry_hosts", label: "Active telemetry hosts", unit: "hosts", comp: ">=", target: 4 },
    { key: "landed_24h", label: "Landed items (24h)", unit: "items", comp: ">=", target: 10 },
    { key: "open_incidents", label: "Zero open incidents", unit: "incidents", comp: "==", target: 0 },
    { key: "open_asks", label: "Zero open asks", unit: "asks", comp: "==", target: 0 },
    { key: "goal_completion_pm", label: "Goal completion", unit: "permille", comp: ">=", target: 1000 },
    { key: "__custom__", label: "Custom product metric…", unit: "", comp: ">=", target: 1 },
  ];

  function onSelectMetricPreset(key: string) {
    krMetricKey = key;
    const preset = BUILTIN_METRICS.find((m) => m.key === key);
    if (preset && key !== "__custom__") {
      krLabel = preset.label;
      krUnit = preset.unit;
      krComparator = preset.comp;
      krTarget = preset.target;
    }
  }

  async function submitNewKr() {
    if (!headerGoal) return;
    const key = krMetricKey === "__custom__" ? krCustomKey.trim() : krMetricKey;
    if (!key || !krLabel.trim()) return;
    krBusy = true;
    krError = null;
    try {
      await client.upsertKeyResult({
        goal_id: headerGoal.goal_id,
        metric_key: key,
        label: krLabel.trim(),
        comparator: krComparator,
        target: Number(krTarget) || 0,
        unit: krUnit.trim(),
      });
      addKrOpen = false;
      krCustomKey = "";
      await loadDetail(goalId);
      await onRefresh();
    } catch (err) {
      krError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      krBusy = false;
    }
  }

  async function removeKr(krId: string) {
    krBusy = true;
    krError = null;
    try {
      await client.deleteKeyResult(krId);
      await loadDetail(goalId);
      await onRefresh();
    } catch (err) {
      krError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      krBusy = false;
    }
  }

  let loadVersion = 0;
  let gapsOnly = $state(false);
  const stories = $derived(detail?.scorecard?.epics.flatMap(e => e.stories) ?? []);
  const satisfied = $derived(stories.filter(s => s.verdict === 'Satisfied').length);

  async function loadDetail(id: string) {
    const version = ++loadVersion;
    loading = true;
    loadError = null;
    try {
      const proj = summary?.project ?? undefined;
      const [res, blRes] = await Promise.all([
        client.goalDetail(id),
        client.backlog(proj ? { project: proj } : undefined).catch(() => null),
      ]);
      if (version !== loadVersion || goalId !== id) return;
      detail = res.data;
      backlogData = blRes?.data ?? null;
    } catch (err) {
      if (version !== loadVersion || goalId !== id) return;
      loadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      if (version === loadVersion) loading = false;
    }
  }

  $effect(() => {
    const id = goalId;
    gapsOnly = false;
    historyId = null;
    detail = null;
    backlogData = null;
    if (!id) return;
    void loadDetail(id);
  });

  function iniBadgeClass(status: string): string {
    if (status === "completed" || status === "landed" || status === "done") return "ready";
    if (status === "active" || status === "in_progress" || status === "claimed" || status === "running") return "running";
    if (status === "queued") return "queued";
    if (status === "blocked" || status === "parked" || status === "abandoned" || status === "held") return "blocked";
    return "warn";
  }

  function openInitiative(ini: GoalDetailInitiative) {
    historyId = null;
    selectedAskId = null;
    selectedItemId = null;
    const goalSlug = detail?.goal.slug ?? summary?.slug ?? null;
    selectedInitiative = {
      slug: ini.slug,
      goal_slug: goalSlug === "unassigned" ? null : goalSlug,
      title: ini.title,
      status: ini.status,
      next_step: ini.next_step,
      waits_on: ini.waiting_on_kind === "none" ? "" : ini.waiting_on_kind,
      priority: ini.priority,
    };
  }

  function openItem(itemId: string) {
    selectedInitiative = null;
    selectedAskId = null;
    selectedItemId = itemId;
  }

  const headerGoal = $derived(detail?.goal ?? summary);
  const headerAlloc = $derived(detail?.allocation ?? summary?.allocation ?? null);
  const headerKeyResults = $derived(detail?.key_results ?? summary?.key_results ?? []);
  const headerSplit = $derived(detail?.items_split ?? summary?.items_split ?? null);
  const activeWaitingItems = $derived((detail?.waiting_items ?? []).filter((item) => item.status !== "blocked"));
  const historicalBlockedItems = $derived.by(() => {
    if (!detail) return [];
    if (detail.blocked_items.length > 0) return detail.blocked_items;
    return detail.waiting_items.filter((item) => item.status === "blocked");
  });

  const backlogByKey = $derived.by(() => {
    const map = new Map<string, BacklogEntry>();
    for (const entry of backlogData?.items ?? []) {
      map.set(entry.item_id, entry);
      map.set(entry.slug, entry);
    }
    return map;
  });

  function dagForItem(item: { item_id: string; slug: string }): BacklogEntry | null {
    return backlogByKey.get(item.item_id) ?? backlogByKey.get(item.slug) ?? null;
  }

  const initiativeDagStats = $derived.by(() => {
    const stats = new Map<string, { ready: number; waitingDeps: number }>();
    for (const entry of backlogData?.items ?? []) {
      const key = entry.initiative_slug;
      if (!key) continue;
      const cur = stats.get(key) ?? { ready: 0, waitingDeps: 0 };
      if (entry.ready_to_dispatch) cur.ready++;
      if (entry.unmet_deps.length > 0 && entry.status !== "landed" && entry.status !== "cancelled") {
        cur.waitingDeps++;
      }
      stats.set(key, cur);
    }
    return stats;
  });

  const waitingDagSummary = $derived.by(() => {
    let readyCount = 0;
    let waitingDepsCount = 0;
    for (const item of activeWaitingItems) {
      const dag = dagForItem(item);
      if (!dag) continue;
      if (dag.ready_to_dispatch) readyCount++;
      if (dag.unmet_deps.length > 0 && dag.status !== "landed" && dag.status !== "cancelled") {
        waitingDepsCount++;
      }
    }
    return {
      readyCount,
      waitingDepsCount,
      projectCounts: backlogData?.counts ?? null,
    };
  });
</script>

<div class="detail-stack">
  <div class="breadcrumb-bar">
    <button type="button" class="btn-ghost btn-sm" onclick={onBack}>
      ← Goals &amp; Priorities
    </button>
    {#if headerGoal}
      <span class="muted mono">{headerGoal.slug}</span>
    {/if}
  </div>

  {#if loadError}
    <div class="banner-error" role="alert">{loadError}</div>
  {/if}

  {#if headerGoal}
    <section class="panel" aria-label="Goal header">
      <div class="panel-head">
        <div class="goal-head-main">
          <div class="badge-row">
            <span class="prio-badge">P{headerGoal.priority}</span>
            <span class="badge mono">{headerGoal.slug}</span>
            {#if headerGoal.horizon}
              <span class="badge">{headerGoal.horizon}</span>
            {/if}
          </div>
          <h2>{headerGoal.title}</h2>
          {#if headerGoal.metric}
            <p class="goal-metric"><span class="muted">{detail?.scorecard ? 'Result references' : 'Metric'}:</span> {headerGoal.metric}</p>
          {:else}
            <p class="goal-metric muted">No completion metric set.</p>
          {/if}
          <div class="kr-bar-row">
            {#if headerKeyResults.length > 0}
              <div class="kr-pills" aria-label="Key Results">
                {#each headerKeyResults as kr (kr.kr_id)}
                  <span
                    class="badge kr-pill {krStatusClass(kr.status)}"
                    title={`${kr.label} (${kr.metric_key}): ${formatKrValue(kr.current, kr.unit)} vs target ${formatKrTarget(kr)} (${kr.status})`}
                  >
                    <span class="kr-label">{kr.label}</span>
                    <strong class="mono">{formatKrValue(kr.current, kr.unit)}</strong>
                    <span class="kr-sep">/</span>
                    <span class="mono">{formatKrTarget(kr)}</span>
                    <button
                      type="button"
                      class="kr-del-btn"
                      title="Remove Key Result"
                      disabled={krBusy}
                      onclick={() => void removeKr(kr.kr_id)}
                    >×</button>
                  </span>
                {/each}
              </div>
            {/if}
            <button
              type="button"
              class="btn-ghost btn-sm"
              onclick={() => {
                krError = null;
                if (!addKrOpen) onSelectMetricPreset("block_rate_pm");
                addKrOpen = !addKrOpen;
              }}
            >+ Numeric measure</button>
          </div>
          {#if krError}
            <div class="banner-error" role="alert">{krError}</div>
          {/if}
          {#if addKrOpen}
            <form class="kr-form" onsubmit={(e) => { e.preventDefault(); void submitNewKr(); }}>
              <select value={krMetricKey} onchange={(e) => onSelectMetricPreset(e.currentTarget.value)} disabled={krBusy}>
                {#each BUILTIN_METRICS as m (m.key)}
                  <option value={m.key}>{m.label} ({m.key === "__custom__" ? "custom" : m.key})</option>
                {/each}
              </select>
              {#if krMetricKey === "__custom__"}
                <input type="text" placeholder="metric_key (e.g. g1_edge_passed)" bind:value={krCustomKey} required disabled={krBusy} />
              {/if}
              <input type="text" placeholder="Label" bind:value={krLabel} required disabled={krBusy} />
              <select bind:value={krComparator} disabled={krBusy}>
                <option value="<=">&lt;=</option>
                <option value=">=">&gt;=</option>
                <option value="==">==</option>
              </select>
              <input type="number" min="0" bind:value={krTarget} required disabled={krBusy} class="kr-num" />
              <input type="text" placeholder="Unit (s, permille, …)" bind:value={krUnit} disabled={krBusy} class="kr-unit" />
              <button type="submit" class="btn-sm" disabled={krBusy}>{krBusy ? "Saving…" : "Save KR"}</button>
              <button type="button" class="btn-ghost btn-sm" onclick={() => (addKrOpen = false)} disabled={krBusy}>Cancel</button>
            </form>
          {/if}
          {#if headerSplit}
            {@const goalDonePct = completionPct(headerSplit)}
            <div class="goal-completion">
              <div class="goal-completion-head">
                <span class="muted">Engineering items · not story acceptance</span>
                <span class="kpi-progress mono">{formatCompletionSummary(headerSplit)} ({goalDonePct}%)</span>
              </div>
              <div class="completion-bar" aria-label={`${formatCompletionSummary(headerSplit)} (${goalDonePct}%)`}>
                <div class="completion-bar-fill" style={`width: ${goalDonePct}%`}></div>
              </div>
            </div>
          {/if}
        </div>
        {#if headerAlloc}
          <div class="alloc-summary">
            <div class="alloc-stat">
              <span class="muted">Active workers</span>
              <strong>{headerAlloc.active_workers}</strong>
            </div>
            <div class="alloc-stat">
              <span class="muted">Queued</span>
              <strong>{headerAlloc.queued_items}</strong>
            </div>
            <div class="alloc-stat">
              <span class="muted">Spend (24h)</span>
              <strong class="mono">{formatPicoUsd(headerAlloc.spend_24h_pico)}</strong>
            </div>
            <div class="alloc-stat">
              <span class="muted">Spend (7d)</span>
              <strong class="mono">{formatPicoUsd(headerAlloc.spend_7d_pico)}</strong>
            </div>
          </div>
        {/if}
      </div>
    </section>
  {/if}

  {#if detail?.scorecard && (detail.goal.goal_id === goalId || detail.goal.slug === goalId)}
    {@const card = detail.scorecard}
    <section class="panel scorecard" aria-label="Mission and acceptance">
      <h2>Mission</h2>
      <p><strong>{satisfied} of {stories.length} stories satisfied</strong>
        {#each ['Partial','Missing','Unverified','Deferred'] as verdict}
          {@const count = stories.filter(s => s.verdict === verdict).length}
          {#if count}<span class="badge">{count} {verdict}</span>{/if}
        {/each}
      </p>
      <label><input type="checkbox" bind:checked={gapsOnly} /> Hide satisfied stories</label>
      <p>{card.mission}</p>
      <p><strong>Objective:</strong> {card.objective}</p>
      <p class="muted">MISSION.md and USER_STORIES.md at <code>{card.revision.slice(0, 12)}</code>. Acceptance evidence, not permission to start work.</p>
      <details>
        <summary>Key results and measures ({card.results.length})</summary>
        {#each card.results as result (result.id)}
          <h3>{result.id} · {result.label}</h3>
          <p><strong>Measure:</strong> {result.kpi}</p>
          <p><strong>Baseline:</strong> {result.baseline}</p>
          {#if result.target !== result.label}<p><strong>Proposed target:</strong> {result.target}</p>{/if}
        {/each}
      </details>
      {#if gapsOnly && satisfied === stories.length}<p>No remaining stories in this scorecard.</p>{/if}
      {#each card.epics.filter(e => !gapsOnly || e.stories.some(s => s.verdict !== 'Satisfied')) as epic (epic.id)}
        <details>
          <summary>{epic.id} · {epic.title} · {epic.stories.filter(s => s.verdict === 'Satisfied').length}/{epic.stories.length} satisfied</summary>
          {#if epic.results.length}<p>Key results: {epic.results.join(', ')}</p>{/if}
          {#if epic.scope}<p class="muted">{epic.scope}</p>{/if}
          {#each epic.stories.filter(s => !gapsOnly || s.verdict !== 'Satisfied') as story (story.id)}
            <details>
              <summary><strong>{story.verdict}</strong> · {story.id} · {story.story}</summary>
              <p><strong>Done when:</strong> {story.done}</p>
              <p><strong>Evidence:</strong> {story.evidence}</p>
              {#if story.qualification}<p>{story.qualification}</p>{/if}
              <p class="muted">USER_STORIES.md:{story.line}</p>
              {#if card.generation !== null}
                {#key JSON.stringify([detail.goal.project_id,detail.goal.goal_id,card.revision,card.generation,epic.id,story.id])}
                  <StoryEvidence {client} project={detail.goal.project_id} goal={detail.goal.goal_id} epic={epic.id}
                    story={story.id} revision={card.revision} generation={card.generation}
                    openInitiative={(id) => { selectedInitiative = null; selectedAskId = null; selectedItemId = null; historyId = id; }} />
                {/key}
              {/if}
            </details>
          {/each}
          {#if epic.history.length}
            <p>Related initiatives (not proof of acceptance)</p>
            {#each epic.history as prior (prior.id)}
              <button type="button" class="btn-ghost btn-sm" onclick={() => { selectedInitiative = null; selectedAskId = null; selectedItemId = null; historyId = prior.id; }}>{prior.slug}</button>
            {/each}
          {/if}
        </details>
      {/each}
    </section>
  {/if}

  <AnnotationsPanel {client} targetKind="goal" targetId={goalId} />

  {#if loading && !detail}
    <section class="panel"><p class="muted">Loading goal details…</p></section>
  {:else if detail}
    <section class="panel" aria-label="Initiatives under this priority">
      <div class="panel-head">
        <div>
          <h2>Initiatives</h2>
          <p class="muted">Active and planned initiatives advancing this priority. Click any row to inspect.</p>
        </div>
        <span class="muted">{detail.initiatives.length} total</span>
      </div>
      {#if detail.initiatives.length === 0}
        <p class="muted">No initiatives linked to this priority yet.</p>
      {:else}
        <ul class="detail-list">
          {#each detail.initiatives as ini (ini.initiative_id)}
            {@const iniDonePct = completionPct(ini.items_split)}
            {@const badge = initiativeBadge(ini.status, ini.next_step, ini.items_split)}
            {@const iniDag = initiativeDagStats.get(ini.slug)}
            <li>
              <button type="button" class="detail-row" onclick={() => openInitiative(ini)}>
                <div class="row-left">
                  <span class="badge {badge.tone}">{badge.label}</span>
                  <div class="row-text">
                    <div class="row-title">{ini.title}</div>
                    <div class="muted mono">{ini.slug} · p{ini.priority}</div>
                    <div class="ini-progress-wrap">
                      <span class="muted mono">{formatCompletionSummary(ini.items_split)}</span>
                      <span class="completion-bar ini-bar" aria-hidden="true">
                        <span class="completion-bar-fill" style={`width: ${iniDonePct}%`}></span>
                      </span>
                    </div>
                  </div>
                </div>
                <div class="row-right muted">
                  {#if iniDag && iniDag.ready > 0}
                    <span class="badge ready">{iniDag.ready} dispatchable</span>
                  {/if}
                  {#if iniDag && iniDag.waitingDeps > 0}
                    <span class="badge warn">{iniDag.waitingDeps} waiting deps</span>
                  {/if}
                  {#if ini.waiting_on_kind && ini.waiting_on_kind !== "none"}
                    <span class="badge warn">waiting: {ini.waiting_on_kind}</span>
                  {/if}
                </div>
              </button>
            </li>
          {/each}
        </ul>
      {/if}
    </section>

    <section class="panel" aria-label="In-flight work for this priority">
      <div class="panel-head">
        <div>
          <h2>In-Flight Work</h2>
          <p class="muted">Workers currently executing tasks under this priority.</p>
        </div>
        <span class="muted">{detail.in_flight.length} running</span>
      </div>
      {#if detail.in_flight.length === 0}
        <p class="muted">No workers currently running for this priority.</p>
      {:else}
        <ul class="detail-list">
          {#each detail.in_flight as item (item.item_id)}
            <li>
              <button type="button" class="detail-row" onclick={() => openItem(item.item_id)}>
                <div class="row-left">
                  <span class="badge running">{item.host || "worker"}</span>
                  <span class="one-line">{shortTaskTitle(item.title) || item.slug}</span>
                </div>
                <div class="row-right muted mono">
                  <span>{formatDuration(item.age_seconds)}</span>
                </div>
              </button>
            </li>
          {/each}
        </ul>
      {/if}
    </section>

    <section class="panel" aria-label="Waiting and ready work for this priority">
      <div class="panel-head">
        <div>
          <h2>Waiting &amp; Ready Work</h2>
          <p class="muted">Active pending, ready, and draft work with upstream and downstream causality.</p>
        </div>
        <div class="row-right">
          {#if waitingDagSummary.projectCounts}
            <span class="badge ready">{waitingDagSummary.readyCount} dispatchable</span>
            {#if waitingDagSummary.waitingDepsCount > 0}
              <span class="badge warn">{waitingDagSummary.waitingDepsCount} waiting deps</span>
            {/if}
          {/if}
          <span class="muted">{activeWaitingItems.length} items</span>
        </div>
      </div>
      {#if activeWaitingItems.length === 0}
        <p class="muted">No active waiting or ready items queued under this priority.</p>
      {:else}
        <ul class="detail-list">
          {#each (showAllWaiting ? activeWaitingItems : activeWaitingItems.slice(0, 5)) as item (item.item_id)}
            {@const dag = dagForItem(item)}
            {@const restsOn = item.rests_on.length > 0 ? item.rests_on : (dag?.rests_on ?? [])}
            {@const unlocks = item.unlocks.length > 0 ? item.unlocks : (dag?.unlocks ?? [])}
            <li class="waiting-card">
              <button type="button" class="waiting-head" onclick={() => openItem(item.item_id)}>
                <span class="row-left">
                  <span class="badge {iniBadgeClass(dag?.status ?? item.status)}">{dag?.status ?? item.status}</span>
                  {#if dag?.ready_to_dispatch}
                    <span class="badge ready">dispatchable</span>
                  {:else if dag && dag.unmet_deps.length > 0}
                    <span class="badge warn">{dag.unmet_deps.length} unmet dep{dag.unmet_deps.length === 1 ? "" : "s"}</span>
                  {/if}
                  <span class="one-line">{shortTaskTitle(item.title) || item.slug}</span>
                </span>
                <span class="muted mono">{item.slug} · p{item.priority}</span>
              </button>
              {#if restsOn.length > 0 || unlocks.length > 0}
                <div class="causality-rows">
                  {#if restsOn.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Rests on</span>
                      <div class="chip-wrap">
                        {#each restsOn as dep (dep.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(dep.item_id)}
                            title={shortTaskTitle(dep.title) || dep.slug}
                          >
                            <span class="badge {iniBadgeClass(dep.status)}">{dep.status}</span>
                            <span class="chip-title">{shortTaskTitle(dep.title) || dep.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                  {#if unlocks.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Unlocks</span>
                      <div class="chip-wrap">
                        {#each unlocks as ds (ds.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(ds.item_id)}
                            title={shortTaskTitle(ds.title) || ds.slug}
                          >
                            <span class="badge {iniBadgeClass(ds.status)}">{ds.status}</span>
                            <span class="chip-title">{shortTaskTitle(ds.title) || ds.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                </div>
              {/if}
            </li>
          {/each}
        </ul>
        {#if activeWaitingItems.length > 5}
          <div class="pager">
            <span class="muted">Showing {showAllWaiting ? activeWaitingItems.length : 5} of {activeWaitingItems.length} next items</span>
            <button type="button" class="btn-ghost btn-sm" onclick={() => (showAllWaiting = !showAllWaiting)}>
              {showAllWaiting ? "Show top 5" : `Show all ${activeWaitingItems.length}`}
            </button>
          </div>
        {/if}
      {/if}
    </section>

    {#if historicalBlockedItems.length > 0}
      <details class="blocked-disclosure">
        <summary class="blocked-disclosure-summary">
          <span><strong>Historical Blocked Items</strong> · {historicalBlockedItems.length} older blocked items (not active work)</span>
          <span class="muted">Click to inspect</span>
        </summary>
      <section class="panel" aria-label="Historical blocked items for this priority">
        <div class="panel-head">
          <div>
            <h2>Historical Blocked Items</h2>
            <p class="muted">Previously blocked work items separated from active waiting &amp; ready queues.</p>
          </div>
          <span class="badge failure">{historicalBlockedItems.length} blocked</span>
        </div>
        <ul class="detail-list">
          {#each historicalBlockedItems as item (item.item_id)}
            <li class="waiting-card">
              <button type="button" class="waiting-head" onclick={() => openItem(item.item_id)}>
                <span class="row-left">
                  <span class="badge {iniBadgeClass(item.status)}">{item.status}</span>
                  <span class="one-line">{shortTaskTitle(item.title) || item.slug}</span>
                </span>
                <span class="muted mono">{item.slug} · p{item.priority}</span>
              </button>
              {#if item.rests_on.length > 0 || item.unlocks.length > 0}
                <div class="causality-rows">
                  {#if item.rests_on.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Rests on</span>
                      <div class="chip-wrap">
                        {#each item.rests_on as dep (dep.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(dep.item_id)}
                            title={shortTaskTitle(dep.title) || dep.slug}
                          >
                            <span class="badge {iniBadgeClass(dep.status)}">{dep.status}</span>
                            <span class="chip-title">{shortTaskTitle(dep.title) || dep.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                  {#if item.unlocks.length > 0}
                    <div class="causality-group">
                      <span class="causality-label">Unlocks</span>
                      <div class="chip-wrap">
                        {#each item.unlocks as ds (ds.item_id)}
                          <button
                            type="button"
                            class="dep-chip"
                            onclick={() => openItem(ds.item_id)}
                            title={shortTaskTitle(ds.title) || ds.slug}
                          >
                            <span class="badge {iniBadgeClass(ds.status)}">{ds.status}</span>
                            <span class="chip-title">{shortTaskTitle(ds.title) || ds.slug}</span>
                          </button>
                        {/each}
                      </div>
                    </div>
                  {/if}
                </div>
              {/if}
            </li>
          {/each}
        </ul>
      </section>
      </details>
    {/if}
  {/if}
</div>

<InitiativeDrawer
    onMutated={onRefresh}
  {client}
  slug={historyId ?? selectedInitiative?.slug ?? null}
  summary={selectedInitiative}
  onClose={() => { historyId = null; selectedInitiative = null; }}
  onSelectAsk={(askId) => {
    historyId = null;
    selectedInitiative = null;
    selectedAskId = askId;
  }}
  onSelectItem={(itemId) => {
    historyId = null;
    selectedInitiative = null;
    selectedItemId = itemId;
  }}
  onAskSteward={(ctx) => {
    historyId = null;
    selectedInitiative = null;
    onAskSteward(ctx);
  }}
/>

<DecisionDrawer
  {client}
  askId={selectedAskId}
  onClose={() => (selectedAskId = null)}
  onAnswered={async () => {
    await onRefresh();
    if (goalId) await loadDetail(goalId);
  }}
  onAskSteward={(ctx) => {
    selectedAskId = null;
    onAskSteward(ctx);
  }}
/>

<WorkUnitDrawer
  {client}
  itemId={selectedItemId}
  onClose={() => (selectedItemId = null)}
  onAskSteward={(ctx) => {
    selectedItemId = null;
    onAskSteward(ctx);
  }}
/>

<style>
  .detail-stack {
    display: grid;
    gap: 18px;
    min-width: 0;
  }
  .breadcrumb-bar {
    display: flex;
    align-items: center;
    gap: 12px;
    flex-wrap: wrap;
  }
  .goal-head-main {
    display: grid;
    gap: 6px;
    min-width: 0;
    flex: 1 1 340px;
  }
  .badge-row {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }
  .prio-badge {
    display: inline-block;
    padding: 2px 8px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 700;
    background: var(--lung-surface-muted);
    color: var(--lung-accent);
    border: 1px solid var(--lung-accent);
  }
  .scorecard { overflow-wrap: anywhere; }
  .scorecard details { border-top: 1px solid var(--lung-border); padding: 0.65rem 0; }
  .scorecard details details { margin-left: 1rem; }
  .scorecard summary { cursor: pointer; line-height: 1.5; }
  .scorecard p { white-space: pre-line; line-height: 1.5; }
  .goal-metric {
    margin: 0;
    font-size: 13px;
    line-height: 1.45;
  }
  .alloc-summary {
    display: flex;
    gap: 16px;
    flex-wrap: wrap;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 14px;
  }
  .alloc-stat {
    display: grid;
    gap: 2px;
    font-size: 12px;
  }
  .alloc-stat strong {
    font-size: 15px;
    color: var(--lung-text);
  }
  .detail-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .detail-row {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 12px;
    flex-wrap: wrap;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    cursor: pointer;
    font-weight: 500;
    min-width: 0;
  }
  .detail-row:hover {
    border-color: var(--lung-accent);
  }
  .row-left {
    display: flex;
    align-items: center;
    gap: 10px;
    min-width: 0;
    flex: 1 1 240px;
  }
  .row-text {
    display: grid;
    gap: 2px;
    min-width: 0;
  }
  .row-title {
    font-weight: 600;
    font-size: 13px;
  }
  .one-line {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    min-width: 0;
  }
  .row-right {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
    font-size: 12px;
  }
  .next-val {
    color: var(--lung-text);
  }
  .waiting-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .waiting-head {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
    background: transparent;
    border: 0;
    padding: 0;
    color: var(--lung-text);
    font: inherit;
    font-weight: 500;
    text-align: left;
    cursor: pointer;
    min-width: 0;
  }
  .waiting-head:hover .one-line {
    color: var(--lung-accent);
  }
  .causality-rows {
    display: grid;
    gap: 6px;
    padding-top: 6px;
    border-top: 1px solid var(--lung-border);
  }
  .causality-group {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }
  .causality-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--lung-text-muted);
    min-width: 64px;
  }
  .chip-wrap {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
    min-width: 0;
  }
  .dep-chip {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 3px 8px;
    font-size: 12px;
    font-weight: 500;
    cursor: pointer;
    max-width: 100%;
  }
  .dep-chip:hover {
    border-color: var(--lung-accent);
  }
  .chip-title {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    max-width: 220px;
  }
  .kr-pills {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    margin-top: 2px;
  }
  .kr-pill {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    font-size: 11px;
    padding: 3px 9px;
  }
  .kr-label {
    font-weight: 500;
  }
  .kr-sep {
    opacity: 0.65;
  }
  .goal-completion {
    display: grid;
    gap: 4px;
    margin-top: 4px;
    max-width: 380px;
  }
  .goal-completion-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
    font-size: 12px;
  }
  .completion-bar {
    width: 100%;
    height: 4px;
    border-radius: 999px;
    background: var(--lung-bg);
    overflow: hidden;
  }
  .completion-bar-fill {
    display: block;
    height: 100%;
    background: var(--lung-semantic-progress);
  }
  .ini-progress-wrap {
    display: flex;
    align-items: center;
    gap: 8px;
    margin-top: 2px;
    font-size: 11px;
  }
  .ini-bar {
    width: 84px;
    height: 3px;
  }
  .blocked-disclosure {
    display: grid;
    gap: 10px;
  }
  .blocked-disclosure-summary {
    cursor: pointer;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 12px;
    padding: 12px 16px;
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    font-size: 13px;
    color: var(--lung-text);
    list-style: none;
  }
  .kr-bar-row {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 8px;
    margin-top: 4px;
  }
  .kr-del-btn {
    border: 0;
    background: transparent;
    color: inherit;
    opacity: 0.65;
    cursor: pointer;
    padding: 0 2px;
    font-size: 13px;
    line-height: 1;
  }
  .kr-del-btn:hover {
    opacity: 1;
  }
  .kr-form {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
    margin-top: 8px;
    padding: 8px 10px;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
  }
  .kr-num {
    width: 78px;
  }
  .kr-unit {
    width: 110px;
  }
</style>
