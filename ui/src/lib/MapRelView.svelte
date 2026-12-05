<script lang="ts">
  import {
    formatDuration,
    GatewayClient,
    type CausalityData,
    type CausalityInitiative,
    type CausalityItem,
    type CausalityNodeRef,
    type InitiativeRow,
  } from "./gateway";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import WorkUnitDrawer from "./WorkUnitDrawer.svelte";
  import { shortTaskTitle } from "./taskTitle";

  let {
    client,
    data,
    projectFilter,
    goalFilter,
    onFilterChange,
    onRefresh,
    onAskSteward,
  }: {
    client: GatewayClient;
    data: CausalityData | null;
    projectFilter: string;
    goalFilter: string;
    onFilterChange: (project: string, goal: string) => void;
    onRefresh: () => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  type HonestyState = "checked" | "in_flight" | "planned";
  type ScopeMode = "items" | "initiatives";

  interface PositionedNode {
    id: string;
    kind: "item" | "initiative";
    slug: string;
    title: string;
    status: string;
    honesty: HonestyState;
    goalSlug: string;
    initiativeSlug: string;
    holder: string | null;
    leaseAgeSeconds: number | null;
    restsOn: CausalityNodeRef[];
    unlocks: CausalityNodeRef[];
    layer: number;
    x: number;
    y: number;
    w: number;
    h: number;
    isBottleneck: boolean;
  }

  interface PositionedEdge {
    fromId: string;
    toId: string;
    path: string;
    highlighted: boolean;
    blocking: boolean;
  }

  let scopeMode = $state<ScopeMode>("items");
  let selectedId = $state<string | null>(null);
  let hoveredId = $state<string | null>(null);

  let drawerInitiative = $state<InitiativeRow | null>(null);
  let drawerItemId = $state<string | null>(null);
  let drawerAskId = $state<string | null>(null);

  const goals = $derived(data?.goals ?? []);
  const initiatives = $derived(data?.initiatives ?? []);
  const items = $derived(data?.items ?? []);

  const projects = $derived.by(() => {
    const set = new Set<string>();
    for (const g of goals) if (g.project) set.add(g.project);
    for (const i of initiatives) if (i.project) set.add(i.project);
    for (const it of items) if (it.project) set.add(it.project);
    return [...set].sort();
  });

  function honestyOfStatus(status: string, holder: string | null = null): HonestyState {
    if (status === "landed" || status === "completed" || status === "done") return "checked";
    if (status === "claimed" || status === "active" || status === "in_progress" || Boolean(holder)) {
      return "in_flight";
    }
    return "planned";
  }

  function honestyLabel(h: HonestyState): string {
    if (h === "checked") return "Checked / Landed";
    if (h === "in_flight") return "In Flight";
    return "On-Paper / Planned";
  }

  function statusBadgeClass(status: string): string {
    if (status === "landed" || status === "completed" || status === "done") return "ready";
    if (status === "claimed" || status === "active" || status === "in_progress") return "running";
    if (status === "blocked" || status === "cancelled" || status === "abandoned") return "blocked";
    return "warn";
  }

  function truncate(text: string, max = 32): string {
    return text.length > max ? `${text.slice(0, max - 1)}…` : text;
  }

  const graphLayout = $derived.by(() => {
    const NODE_W = 228;
    const NODE_H = 84;
    const COL_GAP = 72;
    const ROW_GAP = 22;
    const PAD_X = 24;
    const PAD_Y = 24;

    const rawNodes: Array<{
      id: string;
      kind: "item" | "initiative";
      slug: string;
      title: string;
      status: string;
      honesty: HonestyState;
      goalSlug: string;
      initiativeSlug: string;
      holder: string | null;
      leaseAgeSeconds: number | null;
      restsOn: CausalityNodeRef[];
      unlocks: CausalityNodeRef[];
      priority: number;
    }> = [];

    const rawEdges: Array<{ fromId: string; toId: string }> = [];

    if (scopeMode === "items") {
      const idSet = new Set(items.map((it) => it.item_id));
      for (const it of items) {
        rawNodes.push({
          id: it.item_id,
          kind: "item",
          slug: it.slug,
          title: shortTaskTitle(it.title) || it.slug,
          status: it.status,
          honesty: honestyOfStatus(it.status, it.holder),
          goalSlug: it.goal_slug,
          initiativeSlug: it.initiative_slug,
          holder: it.holder,
          leaseAgeSeconds: it.lease_age_seconds,
          restsOn: it.rests_on,
          unlocks: it.unlocks,
          priority: it.priority,
        });
      }
      for (const e of data?.edges ?? []) {
        if (idSet.has(e.from_id) && idSet.has(e.to_id)) {
          rawEdges.push({ fromId: e.from_id, toId: e.to_id });
        }
      }
    } else {
      const idSet = new Set(initiatives.map((ini) => ini.initiative_id));
      const edgeSeen = new Set<string>();
      for (const ini of initiatives) {
        rawNodes.push({
          id: ini.initiative_id,
          kind: "initiative",
          slug: ini.slug,
          title: ini.title,
          status: ini.status,
          honesty: honestyOfStatus(ini.status),
          goalSlug: ini.goal_slug,
          initiativeSlug: ini.slug,
          holder: null,
          leaseAgeSeconds: null,
          restsOn: ini.rests_on,
          unlocks: ini.unlocks,
          priority: ini.priority,
        });
        for (const ds of ini.unlocks) {
          if (idSet.has(ds.id)) {
            const key = `${ini.initiative_id}->${ds.id}`;
            if (!edgeSeen.has(key)) {
              edgeSeen.add(key);
              rawEdges.push({ fromId: ini.initiative_id, toId: ds.id });
            }
          }
        }
      }
    }

    // Topological layering (Kahn + longest path depth)
    const inDeg = new Map<string, number>();
    const outgoing = new Map<string, string[]>();
    const layerOf = new Map<string, number>();

    for (const n of rawNodes) {
      inDeg.set(n.id, 0);
      outgoing.set(n.id, []);
      layerOf.set(n.id, 0);
    }
    for (const e of rawEdges) {
      outgoing.get(e.fromId)?.push(e.toId);
      inDeg.set(e.toId, (inDeg.get(e.toId) ?? 0) + 1);
    }

    const queue: string[] = [];
    for (const n of rawNodes) {
      if ((inDeg.get(n.id) ?? 0) === 0) queue.push(n.id);
    }

    const visited = new Set<string>();
    while (queue.length > 0) {
      const cur = queue.shift()!;
      visited.add(cur);
      const curLayer = layerOf.get(cur) ?? 0;
      for (const nxt of outgoing.get(cur) ?? []) {
        if ((layerOf.get(nxt) ?? 0) < curLayer + 1) {
          layerOf.set(nxt, curLayer + 1);
        }
        const rem = (inDeg.get(nxt) ?? 0) - 1;
        inDeg.set(nxt, rem);
        if (rem === 0) queue.push(nxt);
      }
    }

    // Group by layer, sorted by priority then slug
    const byLayer = new Map<number, typeof rawNodes>();
    let maxLayer = 0;
    for (const n of rawNodes) {
      const l = layerOf.get(n.id) ?? 0;
      if (l > maxLayer) maxLayer = l;
      const bucket = byLayer.get(l) ?? [];
      bucket.push(n);
      byLayer.set(l, bucket);
    }

    const positioned = new Map<string, PositionedNode>();
    let maxRows = 1;
    for (const [layer, bucket] of byLayer.entries()) {
      bucket.sort((a, b) => a.priority - b.priority || a.slug.localeCompare(b.slug));
      if (bucket.length > maxRows) maxRows = bucket.length;
      bucket.forEach((n, rowIdx) => {
        const x = PAD_X + layer * (NODE_W + COL_GAP);
        const y = PAD_Y + rowIdx * (NODE_H + ROW_GAP);
        const isBottleneck = n.honesty !== "checked" && n.unlocks.length > 0;
        positioned.set(n.id, {
          ...n,
          layer,
          x,
          y,
          w: NODE_W,
          h: NODE_H,
          isBottleneck,
        });
      });
    }

    const focusId = hoveredId ?? selectedId;
    const connectedIds = new Set<string>();
    if (focusId) {
      connectedIds.add(focusId);
      const focusNode = positioned.get(focusId);
      if (focusNode) {
        for (const r of focusNode.restsOn) connectedIds.add(r.id);
        for (const u of focusNode.unlocks) connectedIds.add(u.id);
      }
    }

    const edges: PositionedEdge[] = [];
    for (const e of rawEdges) {
      const from = positioned.get(e.fromId);
      const to = positioned.get(e.toId);
      if (!from || !to) continue;
      const x1 = from.x + from.w;
      const y1 = from.y + from.h / 2;
      const x2 = to.x;
      const y2 = to.y + to.h / 2;
      const dx = Math.max(36, Math.abs(x2 - x1) * 0.45);
      const path = `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;
      const highlighted = Boolean(focusId && (e.fromId === focusId || e.toId === focusId));
      const blocking = from.honesty !== "checked";
      edges.push({ fromId: e.fromId, toId: e.toId, path, highlighted, blocking });
    }

    const width = Math.max(640, PAD_X * 2 + (maxLayer + 1) * NODE_W + maxLayer * COL_GAP);
    const height = Math.max(260, PAD_Y * 2 + maxRows * NODE_H + Math.max(0, maxRows - 1) * ROW_GAP);

    return {
      nodes: [...positioned.values()],
      edges,
      width,
      height,
      focusId,
      connectedIds,
      byId: positioned,
    };
  });

  const activeNode = $derived(selectedId ? graphLayout.byId.get(selectedId) ?? null : null);
  const bottleneckCount = $derived(graphLayout.nodes.filter((n) => n.isBottleneck).length);

  function openInspector(node: PositionedNode) {
    if (node.kind === "item") {
      drawerInitiative = null;
      drawerAskId = null;
      drawerItemId = node.id;
    } else {
      const ini = initiatives.find((i) => i.initiative_id === node.id || i.slug === node.slug);
      if (!ini) return;
      drawerItemId = null;
      drawerAskId = null;
      drawerInitiative = {
        slug: ini.slug,
        goal_slug: ini.goal_slug || null,
        title: ini.title,
        status: ini.status,
        next_step: ini.next_step,
        waits_on: ini.waiting_on_kind === "none" ? "" : ini.waiting_on_kind,
        priority: ini.priority,
      };
    }
  }

  function jumpToRef(ref: CausalityNodeRef) {
    selectedId = ref.id;
  }
</script>

<div class="map-stack">
  <section class="panel" aria-label="Causality graph controls">
    <div class="panel-head">
      <div>
        <h2>Map / Rel — Causality Graph</h2>
        <p class="muted">
          Left-to-right <strong>Rests on → Unlocks</strong> dependency flow across goals, initiatives, and work items.
        </p>
      </div>
      <div class="controls-row">
        <div class="segmented" role="group" aria-label="Graph granularity">
          <button
            type="button"
            class="seg-btn"
            class:active={scopeMode === "items"}
            onclick={() => {
              scopeMode = "items";
              selectedId = null;
            }}
          >
            Items ({items.length})
          </button>
          <button
            type="button"
            class="seg-btn"
            class:active={scopeMode === "initiatives"}
            onclick={() => {
              scopeMode = "initiatives";
              selectedId = null;
            }}
          >
            Initiatives ({initiatives.length})
          </button>
        </div>

        {#if projects.length > 0}
          <label class="filter-field">
            <span class="muted">Project</span>
            <select
              value={projectFilter}
              onchange={(e) => onFilterChange((e.currentTarget as HTMLSelectElement).value, goalFilter)}
            >
              <option value="">All projects</option>
              {#each projects as p (p)}
                <option value={p}>{p}</option>
              {/each}
            </select>
          </label>
        {/if}

        <label class="filter-field">
          <span class="muted">Goal</span>
          <select
            value={goalFilter}
            onchange={(e) => onFilterChange(projectFilter, (e.currentTarget as HTMLSelectElement).value)}
          >
            <option value="">All goals</option>
            {#each goals as g (g.goal_id)}
              <option value={g.slug}>{g.slug} — {truncate(g.title, 36)}</option>
            {/each}
          </select>
        </label>
      </div>
    </div>

    <div class="legend-bar">
      <span class="legend-item"><span class="dot checked"></span> Checked / Landed</span>
      <span class="legend-item"><span class="dot in-flight"></span> In Flight / Leased</span>
      <span class="legend-item"><span class="dot planned"></span> On-Paper / Planned</span>
      <span class="legend-item"><span class="dot bottleneck"></span> Holding downstream ({bottleneckCount})</span>
    </div>
  </section>

  {#if !data}
    <section class="panel"><p class="muted">Loading causality graph…</p></section>
  {:else if graphLayout.nodes.length === 0}
    <section class="panel">
      <p class="muted">No {scopeMode === "items" ? "work items" : "initiatives"} found for the selected filter.</p>
    </section>
  {:else}
    <div class="graph-workspace">
      <section class="panel canvas-panel" aria-label="Causality DAG canvas">
        <div class="canvas-scroll">
          <div class="dag-stage" style={`width:${graphLayout.width}px;height:${graphLayout.height}px;`}>
            <svg
              class="dag-edges"
              width={graphLayout.width}
              height={graphLayout.height}
              viewBox={`0 0 ${graphLayout.width} ${graphLayout.height}`}
              aria-hidden="true"
            >
              <defs>
                <marker id="arrow-muted" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
                  <polygon points="0 0, 8 3, 0 6" class="marker-muted" />
                </marker>
                <marker id="arrow-active" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
                  <polygon points="0 0, 8 3, 0 6" class="marker-active" />
                </marker>
                <marker id="arrow-block" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
                  <polygon points="0 0, 8 3, 0 6" class="marker-block" />
                </marker>
              </defs>
              {#each graphLayout.edges as edge (`${edge.fromId}->${edge.toId}`)}
                <path
                  d={edge.path}
                  fill="none"
                  class="edge-path"
                  class:highlighted={edge.highlighted}
                  class:blocking={edge.blocking && !edge.highlighted}
                  class:dimmed={Boolean(graphLayout.focusId) && !edge.highlighted}
                  marker-end={edge.highlighted ? "url(#arrow-active)" : edge.blocking ? "url(#arrow-block)" : "url(#arrow-muted)"}
                />
              {/each}
            </svg>

            {#each graphLayout.nodes as node (node.id)}
              <button
                type="button"
                class="dag-node honesty-{node.honesty}"
                class:selected={selectedId === node.id}
                class:bottleneck={node.isBottleneck}
                class:dimmed={Boolean(graphLayout.focusId) && !graphLayout.connectedIds.has(node.id)}
                style={`left:${node.x}px;top:${node.y}px;width:${node.w}px;height:${node.h}px;`}
                onclick={() => (selectedId = node.id)}
                onmouseenter={() => (hoveredId = node.id)}
                onmouseleave={() => (hoveredId = null)}
              >
                <div class="node-top">
                  <span class="badge {statusBadgeClass(node.status)}">{node.status}</span>
                  <span class="muted mono">{truncate(node.slug, 14)}</span>
                </div>
                <div class="node-title" title={node.title}>{node.title}</div>
                <div class="node-meta muted">
                  {#if node.holder}
                    <span class="mono">{node.holder}</span>
                  {:else if node.goalSlug}
                    <span class="mono">{node.goalSlug}</span>
                  {/if}
                  <span>{node.restsOn.length}↑ · {node.unlocks.length}↓</span>
                </div>
              </button>
            {/each}
          </div>
        </div>
      </section>

      {#if activeNode}
        <aside class="panel inspector-panel" aria-label="Selected node causality">
          <div class="panel-head">
            <div>
              <div class="badge-row">
                <span class="badge {statusBadgeClass(activeNode.status)}">{activeNode.status}</span>
                <span class="badge honesty-pill-{activeNode.honesty}">{honestyLabel(activeNode.honesty)}</span>
              </div>
              <h3>{activeNode.title}</h3>
              <div class="muted mono">{activeNode.slug} · {activeNode.goalSlug}</div>
            </div>
            <button type="button" class="btn-ghost btn-sm" onclick={() => (selectedId = null)}>Clear</button>
          </div>

          {#if activeNode.holder}
            <div class="lease-strip">
              <span class="muted">Active lease:</span>
              <strong class="mono">{activeNode.holder}</strong>
              {#if activeNode.leaseAgeSeconds !== null}
                <span class="muted">({formatDuration(activeNode.leaseAgeSeconds)})</span>
              {/if}
            </div>
          {/if}

          <div class="causality-block">
            <div class="section-label">Rests on ({activeNode.restsOn.length})</div>
            {#if activeNode.restsOn.length === 0}
              <p class="muted">No upstream prerequisites.</p>
            {:else}
              <div class="ref-list">
                {#each activeNode.restsOn as ref (ref.id)}
                  <button type="button" class="ref-chip" onclick={() => jumpToRef(ref)}>
                    <span class="badge {statusBadgeClass(ref.status)}">{ref.status}</span>
                    <span>{shortTaskTitle(ref.title) || ref.slug}</span>
                  </button>
                {/each}
              </div>
            {/if}
          </div>

          <div class="causality-block">
            <div class="section-label">Unlocks ({activeNode.unlocks.length})</div>
            {#if activeNode.unlocks.length === 0}
              <p class="muted">No downstream dependents.</p>
            {:else}
              <div class="ref-list">
                {#each activeNode.unlocks as ref (ref.id)}
                  <button type="button" class="ref-chip" onclick={() => jumpToRef(ref)}>
                    <span class="badge {statusBadgeClass(ref.status)}">{ref.status}</span>
                    <span>{shortTaskTitle(ref.title) || ref.slug}</span>
                  </button>
                {/each}
              </div>
            {/if}
          </div>

          <div class="inspector-actions">
            <button type="button" class="btn-sm" onclick={() => openInspector(activeNode)}>
              Open {activeNode.kind === "item" ? "item" : "initiative"} drawer
            </button>
          </div>
        </aside>
      {/if}
    </div>
  {/if}
</div>

<InitiativeDrawer
  {client}
  slug={drawerInitiative?.slug ?? null}
  summary={drawerInitiative}
  onClose={() => (drawerInitiative = null)}
  onSelectAsk={(askId) => {
    drawerInitiative = null;
    drawerAskId = askId;
  }}
  onSelectItem={(itemId) => {
    drawerInitiative = null;
    drawerItemId = itemId;
  }}
  onAskSteward={(ctx) => {
    drawerInitiative = null;
    onAskSteward(ctx);
  }}
/>

<DecisionDrawer
  {client}
  askId={drawerAskId}
  onClose={() => (drawerAskId = null)}
  onAnswered={async () => {
    await onRefresh();
  }}
  onAskSteward={(ctx) => {
    drawerAskId = null;
    onAskSteward(ctx);
  }}
/>

<WorkUnitDrawer
  {client}
  itemId={drawerItemId}
  onClose={() => (drawerItemId = null)}
  onAskSteward={(ctx) => {
    drawerItemId = null;
    onAskSteward(ctx);
  }}
/>

<style>
  .map-stack {
    display: grid;
    gap: 16px;
    min-width: 0;
  }
  .controls-row {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 12px;
  }
  .segmented {
    display: inline-flex;
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    overflow: hidden;
    background: var(--lung-bg);
  }
  .seg-btn {
    background: transparent;
    color: var(--lung-text-muted);
    border: 0;
    border-radius: 0;
    padding: 6px 12px;
    font-size: 12px;
  }
  .seg-btn.active {
    background: var(--lung-surface-muted);
    color: var(--lung-text);
  }
  .filter-field {
    display: flex;
    align-items: center;
    gap: 6px;
    font-size: 12px;
  }
  .legend-bar {
    display: flex;
    flex-wrap: wrap;
    gap: 16px;
    padding-top: 10px;
    border-top: 1px solid var(--lung-border);
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .legend-item {
    display: inline-flex;
    align-items: center;
    gap: 6px;
  }
  .dot {
    width: 9px;
    height: 9px;
    border-radius: 999px;
    display: inline-block;
  }
  .dot.checked { background: var(--lung-status-ok); }
  .dot.in-flight { background: var(--lung-status-running); }
  .dot.planned { background: var(--lung-text-muted); }
  .dot.bottleneck { background: var(--lung-status-warn); }

  .graph-workspace {
    display: grid;
    grid-template-columns: 1fr;
    gap: 16px;
    min-width: 0;
  }
  @media (min-width: 1080px) {
    .graph-workspace:has(.inspector-panel) {
      grid-template-columns: minmax(0, 1fr) 320px;
      align-items: start;
    }
  }
  .canvas-panel {
    padding: 12px;
    min-width: 0;
  }
  .canvas-scroll {
    overflow: auto;
    border-radius: 6px;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
  }
  .dag-stage {
    position: relative;
  }
  .dag-edges {
    position: absolute;
    inset: 0;
    pointer-events: none;
  }
  .marker-muted {
    fill: var(--lung-text-subtle);
  }
  .marker-active {
    fill: var(--lung-accent);
  }
  .marker-block {
    fill: var(--lung-status-warn);
  }
  .edge-path {
    stroke: var(--lung-border-strong);
    stroke-width: 1.75;
    transition: opacity 0.15s ease, stroke 0.15s ease;
  }
  .edge-path.blocking {
    stroke: color-mix(in srgb, var(--lung-status-warn) 55%, transparent);
    stroke-dasharray: 5 3;
  }
  .edge-path.highlighted {
    stroke: var(--lung-accent);
    stroke-width: 2.5;
    stroke-dasharray: none;
  }
  .edge-path.dimmed {
    opacity: 0.22;
  }
  .dag-node {
    position: absolute;
    background: var(--lung-surface);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 8px;
    padding: 8px 10px;
    display: grid;
    align-content: space-between;
    text-align: left;
    gap: 4px;
    cursor: pointer;
    transition: border-color 0.15s ease, opacity 0.15s ease;
  }
  .dag-node:hover {
    border-color: var(--lung-accent);
  }
  .dag-node.selected {
    border-color: var(--lung-accent);
    box-shadow: 0 0 0 1px var(--lung-accent);
  }
  .dag-node.bottleneck {
    border-left: 3px solid var(--lung-status-warn);
  }
  .dag-node.honesty-checked {
    border-left: 3px solid var(--lung-status-ok);
  }
  .dag-node.honesty-in_flight {
    border-left: 3px solid var(--lung-status-running);
  }
  .dag-node.dimmed {
    opacity: 0.35;
  }
  .node-top {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 6px;
  }
  .node-title {
    font-size: 12.5px;
    font-weight: 600;
    line-height: 1.25;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .node-meta {
    display: flex;
    justify-content: space-between;
    align-items: center;
    font-size: 11px;
  }
  .inspector-panel {
    display: grid;
    gap: 14px;
  }
  .inspector-panel h3 {
    margin: 6px 0 2px;
    font-size: 15px;
  }
  .badge-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }
  .lease-strip {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    font-size: 12.5px;
    padding: 8px 10px;
    border-radius: 6px;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
  }
  .causality-block {
    display: grid;
    gap: 8px;
    padding-top: 10px;
    border-top: 1px solid var(--lung-border);
  }
  .section-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--lung-text-muted);
  }
  .ref-list {
    display: grid;
    gap: 6px;
  }
  .ref-chip {
    display: flex;
    align-items: center;
    gap: 8px;
    width: 100%;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    padding: 6px 8px;
    font-size: 12px;
    font-weight: 500;
  }
  .ref-chip:hover {
    border-color: var(--lung-accent);
  }
  .inspector-actions {
    padding-top: 10px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    gap: 8px;
  }
</style>
