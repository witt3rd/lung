<script lang="ts">
  import {
    formatDuration,
    GatewayClient,
    type CausalityData,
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
  type ScopeMode = "items" | "initiatives" | "goals";
  type LayoutMode = "layered" | "swimlane" | "force";

  interface RawNode {
    id: string;
    kind: "item" | "initiative" | "goal";
    slug: string;
    title: string;
    status: string;
    honesty: HonestyState;
    goalSlug: string;
    goalTitle: string;
    initiativeSlug: string;
    holder: string | null;
    leaseAgeSeconds: number | null;
    restsOn: CausalityNodeRef[];
    unlocks: CausalityNodeRef[];
    priority: number;
  }

  interface RawEdge {
    fromId: string;
    toId: string;
    kind: string;
    blocking: boolean;
    crossInitiative: boolean;
    standalone: boolean;
    weight: number;
  }

  interface PositionedNode extends RawNode {
    layer: number;
    x: number;
    y: number;
    w: number;
    h: number;
    isBottleneck: boolean;
    onCriticalPath: boolean;
  }

  interface PositionedEdge extends RawEdge {
    key: string;
    path: string;
    highlighted: boolean;
    onCriticalPath: boolean;
  }

  interface SwimlaneBand {
    key: string;
    label: string;
    y: number;
    h: number;
    nodeCount: number;
    blockingCount: number;
  }

  let scopeMode = $state<ScopeMode>("items");
  let layoutMode = $state<LayoutMode>("layered");
  let highlightCriticalPath = $state(true);
  let zoom = $state(1);
  let canvasWidth = $state(960);

  let selectedId = $state<string | null>(null);
  let selectedEdgeKey = $state<string | null>(null);
  let hoveredId = $state<string | null>(null);

  let drawerInitiative = $state<InitiativeRow | null>(null);
  let drawerItemId = $state<string | null>(null);
  let drawerAskId = $state<string | null>(null);

  const goals = $derived(data?.goals ?? []);
  const initiatives = $derived(data?.initiatives ?? []);
  const items = $derived(data?.items ?? []);
  const edgeSupply = $derived(data?.edge_supply);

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

  function buildRawGraph(): { rawNodes: RawNode[]; rawEdges: RawEdge[] } {
    const rawNodes: RawNode[] = [];
    const rawEdges: RawEdge[] = [];
    const goalTitleBySlug = new Map<string, string>();
    for (const g of goals) goalTitleBySlug.set(g.slug, g.title);

    if (scopeMode === "items") {
      const idSet = new Set(items.map((it) => it.item_id));
      const nodeHonesty = new Map<string, HonestyState>();
      for (const it of items) {
        const honesty = honestyOfStatus(it.status, it.holder);
        nodeHonesty.set(it.item_id, honesty);
        rawNodes.push({
          id: it.item_id,
          kind: "item",
          slug: it.slug,
          title: shortTaskTitle(it.title) || it.slug,
          status: it.status,
          honesty,
          goalSlug: it.goal_slug,
          goalTitle: goalTitleBySlug.get(it.goal_slug) ?? it.goal_slug,
          initiativeSlug: it.initiative_slug,
          holder: it.holder,
          leaseAgeSeconds: it.lease_age_seconds,
          restsOn: it.rests_on,
          unlocks: it.unlocks,
          priority: it.priority,
        });
      }
      const seen = new Set<string>();
      for (const e of data?.edges ?? []) {
        if (!idSet.has(e.from_id) || !idSet.has(e.to_id) || e.from_id === e.to_id) continue;
        const key = `${e.from_id}->${e.to_id}`;
        if (seen.has(key)) continue;
        seen.add(key);
        const fromHonesty = nodeHonesty.get(e.from_id) ?? "planned";
        rawEdges.push({
          fromId: e.from_id,
          toId: e.to_id,
          kind: e.kind || "depends_on",
          blocking: e.blocking ?? fromHonesty !== "checked",
          crossInitiative: Boolean(e.cross_initiative),
          standalone: Boolean(e.standalone),
          weight: 1,
        });
      }
    } else if (scopeMode === "initiatives") {
      const idSet = new Set(initiatives.map((ini) => ini.initiative_id));
      const nodeHonesty = new Map<string, HonestyState>();
      for (const ini of initiatives) {
        const honesty = honestyOfStatus(ini.status);
        nodeHonesty.set(ini.initiative_id, honesty);
        rawNodes.push({
          id: ini.initiative_id,
          kind: "initiative",
          slug: ini.slug,
          title: ini.title,
          status: ini.status,
          honesty,
          goalSlug: ini.goal_slug,
          goalTitle: ini.goal_title || goalTitleBySlug.get(ini.goal_slug) || ini.goal_slug,
          initiativeSlug: ini.slug,
          holder: null,
          leaseAgeSeconds: null,
          restsOn: ini.rests_on,
          unlocks: ini.unlocks,
          priority: ini.priority,
        });
      }
      const seen = new Set<string>();
      for (const e of data?.initiative_edges ?? []) {
        if (!idSet.has(e.from_id) || !idSet.has(e.to_id) || e.from_id === e.to_id) continue;
        const key = `${e.from_id}->${e.to_id}`;
        if (seen.has(key)) continue;
        seen.add(key);
        rawEdges.push({
          fromId: e.from_id,
          toId: e.to_id,
          kind: e.kind || "depends_on",
          blocking: e.blocking,
          crossInitiative: true,
          standalone: false,
          weight: e.edge_count || 1,
        });
      }
      for (const ini of initiatives) {
        for (const ds of ini.unlocks) {
          if (!idSet.has(ds.id) || ini.initiative_id === ds.id) continue;
          const key = `${ini.initiative_id}->${ds.id}`;
          if (seen.has(key)) continue;
          seen.add(key);
          rawEdges.push({
            fromId: ini.initiative_id,
            toId: ds.id,
            kind: "unlocks",
            blocking: (nodeHonesty.get(ini.initiative_id) ?? "planned") !== "checked",
            crossInitiative: true,
            standalone: false,
            weight: 1,
          });
        }
      }
    } else {
      const idSet = new Set(goals.map((g) => g.goal_id));
      for (const g of goals) {
        rawNodes.push({
          id: g.goal_id,
          kind: "goal",
          slug: g.slug,
          title: g.title,
          status: "active",
          honesty: "in_flight",
          goalSlug: g.slug,
          goalTitle: g.title,
          initiativeSlug: "",
          holder: null,
          leaseAgeSeconds: null,
          restsOn: [],
          unlocks: [],
          priority: g.priority,
        });
      }
      const seen = new Set<string>();
      for (const e of data?.goal_edges ?? []) {
        if (!idSet.has(e.from_id) || !idSet.has(e.to_id) || e.from_id === e.to_id) continue;
        const key = `${e.from_id}->${e.to_id}`;
        if (seen.has(key)) continue;
        seen.add(key);
        rawEdges.push({
          fromId: e.from_id,
          toId: e.to_id,
          kind: e.kind || "objective_link",
          blocking: e.blocking,
          crossInitiative: true,
          standalone: false,
          weight: e.weight || 1,
        });
      }
    }

    return { rawNodes, rawEdges };
  }

  function orderLayersBarycenter(
    byLayer: Map<number, RawNode[]>,
    maxLayer: number,
    outgoing: Map<string, string[]>,
    incoming: Map<string, string[]>,
  ): Map<number, RawNode[]> {
    const layers = new Map<number, RawNode[]>();
    for (let l = 0; l <= maxLayer; l++) {
      const list = [...(byLayer.get(l) ?? [])];
      list.sort((a, b) => a.priority - b.priority || a.slug.localeCompare(b.slug));
      layers.set(l, list);
    }

    const posOf = (): Map<string, number> => {
      const pos = new Map<string, number>();
      for (let l = 0; l <= maxLayer; l++) {
        const list = layers.get(l) ?? [];
        list.forEach((n, idx) => pos.set(n.id, idx));
      }
      return pos;
    };

    for (let iter = 0; iter < 4; iter++) {
      // Forward sweep
      for (let l = 1; l <= maxLayer; l++) {
        const pos = posOf();
        const cur = layers.get(l) ?? [];
        const scored = cur.map((n, idx) => {
          const preds = (incoming.get(n.id) ?? []).filter((pid) => pos.has(pid));
          const bary =
            preds.length > 0
              ? preds.reduce((acc, pid) => acc + (pos.get(pid) ?? 0), 0) / preds.length
              : idx;
          return { n, bary, idx };
        });
        scored.sort((a, b) => a.bary - b.bary || a.n.priority - b.n.priority || a.n.slug.localeCompare(b.n.slug));
        layers.set(l, scored.map((s) => s.n));
      }

      // Backward sweep
      for (let l = maxLayer - 1; l >= 0; l--) {
        const pos = posOf();
        const cur = layers.get(l) ?? [];
        const scored = cur.map((n, idx) => {
          const succs = (outgoing.get(n.id) ?? []).filter((sid) => pos.has(sid));
          const bary =
            succs.length > 0
              ? succs.reduce((acc, sid) => acc + (pos.get(sid) ?? 0), 0) / succs.length
              : idx;
          return { n, bary, idx };
        });
        scored.sort((a, b) => a.bary - b.bary || a.n.priority - b.n.priority || a.n.slug.localeCompare(b.n.slug));
        layers.set(l, scored.map((s) => s.n));
      }
    }

    return layers;
  }

  const graphLayout = $derived.by(() => {
    const NODE_W = 232;
    const NODE_H = 86;
    const COL_GAP = 76;
    const ROW_GAP = 20;
    const PAD_X = 24;
    const PAD_Y = 24;
    const LANE_HEADER_H = 30;
    const LANE_PAD_BOTTOM = 16;
    const LANE_GAP = 16;

    const { rawNodes, rawEdges } = buildRawGraph();

    const byRawId = new Map<string, RawNode>();
    const inDeg = new Map<string, number>();
    const outgoing = new Map<string, string[]>();
    const incoming = new Map<string, string[]>();
    const layerOf = new Map<string, number>();

    for (const n of rawNodes) {
      byRawId.set(n.id, n);
      inDeg.set(n.id, 0);
      outgoing.set(n.id, []);
      incoming.set(n.id, []);
      layerOf.set(n.id, 0);
    }
    for (const e of rawEdges) {
      outgoing.get(e.fromId)?.push(e.toId);
      incoming.get(e.toId)?.push(e.fromId);
      inDeg.set(e.toId, (inDeg.get(e.toId) ?? 0) + 1);
    }

    // Cycle-safe topological sort + longest-path layering
    const topoOrder: string[] = [];
    const remaining = new Set<string>(rawNodes.map((n) => n.id));
    const ready: string[] = [];
    for (const n of rawNodes) {
      if ((inDeg.get(n.id) ?? 0) === 0) ready.push(n.id);
    }
    ready.sort((a, b) => {
      const na = byRawId.get(a)!;
      const nb = byRawId.get(b)!;
      return na.priority - nb.priority || na.slug.localeCompare(nb.slug);
    });

    while (remaining.size > 0) {
      let cur = ready.shift();
      if (!cur) {
        // Break cycle deterministically
        let bestId = "";
        let bestDeg = Infinity;
        for (const id of remaining) {
          const d = inDeg.get(id) ?? 0;
          if (d < bestDeg) {
            bestDeg = d;
            bestId = id;
          }
        }
        cur = bestId;
      }
      remaining.delete(cur);
      topoOrder.push(cur);
      const curLayer = layerOf.get(cur) ?? 0;
      for (const nxt of outgoing.get(cur) ?? []) {
        if (!remaining.has(nxt)) continue;
        if ((layerOf.get(nxt) ?? 0) < curLayer + 1) {
          layerOf.set(nxt, curLayer + 1);
        }
        const rem = (inDeg.get(nxt) ?? 0) - 1;
        inDeg.set(nxt, rem);
        if (rem <= 0 && !ready.includes(nxt)) ready.push(nxt);
      }
    }

    const byLayer = new Map<number, RawNode[]>();
    let maxLayer = 0;
    for (const n of rawNodes) {
      const l = layerOf.get(n.id) ?? 0;
      if (l > maxLayer) maxLayer = l;
      const bucket = byLayer.get(l) ?? [];
      bucket.push(n);
      byLayer.set(l, bucket);
    }

    // Critical path: longest chain favoring unlanded / blocking nodes
    const critScore = new Map<string, number>();
    const critPred = new Map<string, string | null>();
    for (const id of topoOrder) {
      const node = byRawId.get(id)!;
      const selfWeight = node.honesty === "checked" ? 0.05 : 1;
      critScore.set(id, selfWeight);
      critPred.set(id, null);
    }
    for (const u of topoOrder) {
      const uScore = critScore.get(u) ?? 0;
      for (const v of outgoing.get(u) ?? []) {
        const vNode = byRawId.get(v)!;
        const vSelf = vNode.honesty === "checked" ? 0.05 : 1;
        const candidate = uScore + vSelf;
        if (candidate > (critScore.get(v) ?? 0)) {
          critScore.set(v, candidate);
          critPred.set(v, u);
        }
      }
    }

    const criticalNodeIds = new Set<string>();
    const criticalEdgeKeys = new Set<string>();
    if (rawEdges.length > 0 && topoOrder.length > 0) {
      let bestEnd: string | null = null;
      let bestScore = -1;
      for (const id of topoOrder) {
        const s = critScore.get(id) ?? 0;
        if (s > bestScore && ((incoming.get(id)?.length ?? 0) > 0 || (outgoing.get(id)?.length ?? 0) > 0)) {
          bestScore = s;
          bestEnd = id;
        }
      }
      let cur = bestEnd;
      while (cur) {
        criticalNodeIds.add(cur);
        const p = critPred.get(cur) ?? null;
        if (p) criticalEdgeKeys.add(`${p}->${cur}`);
        cur = p;
      }
    }

    // Crossing-minimized layer ordering
    const orderedLayers = orderLayersBarycenter(byLayer, maxLayer, outgoing, incoming);

    const positioned = new Map<string, PositionedNode>();
    const swimlanes: SwimlaneBand[] = [];
    let totalHeight = 260;

    if (layoutMode === "layered") {
      let maxRows = 1;
      for (let l = 0; l <= maxLayer; l++) {
        const bucket = orderedLayers.get(l) ?? [];
        if (bucket.length > maxRows) maxRows = bucket.length;
        bucket.forEach((n, rowIdx) => {
          const x = PAD_X + l * (NODE_W + COL_GAP);
          const y = PAD_Y + rowIdx * (NODE_H + ROW_GAP);
          const isBottleneck = n.honesty !== "checked" && n.unlocks.length > 0;
          positioned.set(n.id, {
            ...n,
            layer: l,
            x,
            y,
            w: NODE_W,
            h: NODE_H,
            isBottleneck,
            onCriticalPath: criticalNodeIds.has(n.id),
          });
        });
      }
      totalHeight = Math.max(260, PAD_Y * 2 + maxRows * NODE_H + Math.max(0, maxRows - 1) * ROW_GAP);
    } else if (layoutMode === "force") {
      // Deterministic force-directed cluster lens:
      // - Goal clusters sit on a clean ring of cluster centroids so related nodes naturally group
      // - Edges pull connected nodes together (Hooke spring); all pairs repel (Coulomb); slight gravity keeps orphans compact
      // - Pure deterministic initialization (no Math.random) so refreshes never jitter
      const W = Math.max(960, canvasWidth || 960);
      const H = Math.max(640, Math.min(1200, 440 + rawNodes.length * 14));
      const cx = W / 2;
      const cy = H / 2;
      const clusterKeys = [...new Set(rawNodes.map((n) => n.goalSlug || "(standalone)"))].sort();
      const clusterCenter = new Map<string, { x: number; y: number }>();
      const ringR = Math.min(W, H) * 0.30;
      clusterKeys.forEach((k, idx) => {
        const angle = (idx / Math.max(1, clusterKeys.length)) * Math.PI * 2 - Math.PI / 2;
        clusterCenter.set(k, {
          x: cx + (clusterKeys.length === 1 ? 0 : Math.cos(angle) * ringR),
          y: cy + (clusterKeys.length === 1 ? 0 : Math.sin(angle) * ringR),
        });
      });

      const pos = new Map<string, { x: number; y: number; vx: number; vy: number }>();
      const perClusterCount = new Map<string, number>();
      for (const n of rawNodes) {
        const ck = n.goalSlug || "(standalone)";
        const c = clusterCenter.get(ck) ?? { x: cx, y: cy };
        const idx = perClusterCount.get(ck) ?? 0;
        perClusterCount.set(ck, idx + 1);
        const a = idx * 2.399963229728653; // golden angle
        const r = 28 + Math.sqrt(idx) * 34;
        pos.set(n.id, { x: c.x + Math.cos(a) * r, y: c.y + Math.sin(a) * r, vx: 0, vy: 0 });
      }

      const nodesArr = rawNodes;
      const iters = nodesArr.length > 160 ? 55 : 95;
      const repulseK = 3800;
      const springLen = 76;
      const springK = 0.045;
      const clusterK = 0.032;
      const damping = 0.78;

      for (let it = 0; it < iters; it++) {
        // Pairwise repulsion (capped window for very large graphs)
        for (let i = 0; i < nodesArr.length; i++) {
          const pi = pos.get(nodesArr[i].id)!;
          for (let j = i + 1; j < nodesArr.length; j++) {
            const pj = pos.get(nodesArr[j].id)!;
            let dx = pi.x - pj.x;
            let dy = pi.y - pj.y;
            const d2 = dx * dx + dy * dy + 64;
            if (d2 > 360000) continue;
            const d = Math.sqrt(d2);
            const f = repulseK / d2;
            const fx = (dx / d) * f;
            const fy = (dy / d) * f;
            pi.vx += fx;
            pi.vy += fy;
            pj.vx -= fx;
            pj.vy -= fy;
          }
        }
        // Edge springs
        for (const e of rawEdges) {
          const p1 = pos.get(e.fromId);
          const p2 = pos.get(e.toId);
          if (!p1 || !p2) continue;
          const dx = p2.x - p1.x;
          const dy = p2.y - p1.y;
          const d = Math.max(1, Math.sqrt(dx * dx + dy * dy));
          const f = (d - springLen) * springK;
          const fx = (dx / d) * f;
          const fy = (dy / d) * f;
          p1.vx += fx;
          p1.vy += fy;
          p2.vx -= fx;
          p2.vy -= fy;
        }
        // Cluster gravity + velocity integration
        for (const n of nodesArr) {
          const p = pos.get(n.id)!;
          const c = clusterCenter.get(n.goalSlug || "(standalone)") ?? { x: cx, y: cy };
          p.vx = (p.vx + (c.x - p.x) * clusterK) * damping;
          p.vy = (p.vy + (c.y - p.y) * clusterK) * damping;
          p.x += Math.max(-40, Math.min(40, p.vx));
          p.y += Math.max(-40, Math.min(40, p.vy));
        }
      }

      // Normalize into positive padded viewport
      let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
      for (const p of pos.values()) {
        if (p.x < minX) minX = p.x;
        if (p.y < minY) minY = p.y;
        if (p.x > maxX) maxX = p.x;
        if (p.y > maxY) maxY = p.y;
      }
      if (!Number.isFinite(minX)) { minX = 0; minY = 0; maxX = W; maxY = H; }
      const shiftX = PAD_X - minX;
      const shiftY = PAD_Y - minY;
      const DOT_SIZE = 18;
      for (const n of rawNodes) {
        const p = pos.get(n.id)!;
        const deg = n.restsOn.length + n.unlocks.length;
        const sz = Math.min(28, DOT_SIZE + Math.min(10, deg * 2));
        positioned.set(n.id, {
          ...n,
          layer: 0,
          x: Math.round(p.x + shiftX),
          y: Math.round(p.y + shiftY),
          w: sz,
          h: sz,
          isBottleneck: n.honesty !== "checked" && n.unlocks.length > 0,
          onCriticalPath: criticalNodeIds.has(n.id),
        });
      }
      totalHeight = Math.max(480, Math.round(maxY - minY + 48 + PAD_Y * 2));
    } else {
      // Swimlane grouping by goalSlug while preserving crossing-minimized layer order
      const goalOrder = new Map<string, number>();
      goals.forEach((g, idx) => goalOrder.set(g.slug, idx));

      const laneKeysSet = new Set<string>();
      for (const n of rawNodes) laneKeysSet.add(n.goalSlug || "(standalone)");
      const laneKeys = [...laneKeysSet].sort((a, b) => {
        const oa = goalOrder.get(a) ?? Number.MAX_SAFE_INTEGER;
        const ob = goalOrder.get(b) ?? Number.MAX_SAFE_INTEGER;
        return oa - ob || a.localeCompare(b);
      });

      let cursorY = PAD_Y;
      for (const laneKey of laneKeys) {
        let maxLaneRows = 1;
        let laneNodesCount = 0;
        let laneBlockingCount = 0;
        let laneLabel = laneKey;

        for (let l = 0; l <= maxLayer; l++) {
          const bucket = (orderedLayers.get(l) ?? []).filter(
            (n) => (n.goalSlug || "(standalone)") === laneKey,
          );
          if (bucket.length > maxLaneRows) maxLaneRows = bucket.length;
          bucket.forEach((n, rowIdx) => {
            laneNodesCount++;
            if (n.honesty !== "checked" && n.unlocks.length > 0) laneBlockingCount++;
            if (n.goalTitle && laneLabel === laneKey) {
              laneLabel = `${laneKey} — ${truncate(n.goalTitle, 44)}`;
            }
            const x = PAD_X + l * (NODE_W + COL_GAP);
            const y = cursorY + LANE_HEADER_H + rowIdx * (NODE_H + ROW_GAP);
            positioned.set(n.id, {
              ...n,
              layer: l,
              x,
              y,
              w: NODE_W,
              h: NODE_H,
              isBottleneck: n.honesty !== "checked" && n.unlocks.length > 0,
              onCriticalPath: criticalNodeIds.has(n.id),
            });
          });
        }

        const laneH = LANE_HEADER_H + maxLaneRows * NODE_H + Math.max(0, maxLaneRows - 1) * ROW_GAP + LANE_PAD_BOTTOM;
        swimlanes.push({
          key: laneKey,
          label: laneLabel,
          y: cursorY,
          h: laneH,
          nodeCount: laneNodesCount,
          blockingCount: laneBlockingCount,
        });
        cursorY += laneH + LANE_GAP;
      }

      totalHeight = Math.max(260, cursorY - LANE_GAP + PAD_Y);
    }

    const focusId = hoveredId ?? selectedId;
    const connectedIds = new Set<string>();
    if (focusId) {
      connectedIds.add(focusId);
      for (const e of rawEdges) {
        if (e.fromId === focusId) connectedIds.add(e.toId);
        if (e.toId === focusId) connectedIds.add(e.fromId);
      }
    }

    const edges: PositionedEdge[] = [];
    for (const e of rawEdges) {
      const from = positioned.get(e.fromId);
      const to = positioned.get(e.toId);
      if (!from || !to) continue;
      let path: string;
      if (layoutMode === "force") {
        const cx1 = from.x + from.w / 2;
        const cy1 = from.y + from.h / 2;
        const cx2 = to.x + to.w / 2;
        const cy2 = to.y + to.h / 2;
        const mx = (cx1 + cx2) / 2;
        const my = (cy1 + cy2) / 2;
        const nx = -(cy2 - cy1) * 0.12;
        const ny = (cx2 - cx1) * 0.12;
        path = `M ${cx1} ${cy1} Q ${Math.round(mx + nx)} ${Math.round(my + ny)}, ${cx2} ${cy2}`;
      } else {
        const x1 = from.x + from.w;
        const y1 = from.y + from.h / 2;
        const x2 = to.x;
        const y2 = to.y + to.h / 2;
        const dx = Math.max(36, Math.abs(x2 - x1) * 0.45);
        path =
          x2 >= x1
            ? `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`
            : `M ${x1} ${y1} C ${x1 + 48} ${y1 - 40}, ${x2 - 48} ${y2 - 40}, ${x2} ${y2}`;
      }
      const key = `${e.fromId}->${e.toId}`;
      const highlighted = Boolean(
        (focusId && (e.fromId === focusId || e.toId === focusId)) || selectedEdgeKey === key,
      );
      edges.push({
        ...e,
        key,
        path,
        highlighted,
        onCriticalPath: criticalEdgeKeys.has(key),
      });
    }

    const forceMaxX = layoutMode === "force"
      ? [...positioned.values()].reduce((m, n) => Math.max(m, n.x + n.w + PAD_X), 680)
      : 0;
    const width = layoutMode === "force"
      ? Math.max(680, forceMaxX)
      : Math.max(680, PAD_X * 2 + (maxLayer + 1) * NODE_W + maxLayer * COL_GAP);

    return {
      nodes: [...positioned.values()],
      edges,
      swimlanes,
      width,
      height: totalHeight,
      focusId,
      connectedIds,
      byId: positioned,
      criticalLength: criticalNodeIds.size,
    };
  });

  const activeNode = $derived(selectedId ? graphLayout.byId.get(selectedId) ?? null : null);
  const activeEdge = $derived(
    selectedEdgeKey ? graphLayout.edges.find((e) => e.key === selectedEdgeKey) ?? null : null,
  );
  const bottleneckCount = $derived(graphLayout.nodes.filter((n) => n.isBottleneck).length);

  function fitToWidth() {
    if (graphLayout.width <= 0) return;
    const ratio = (canvasWidth - 16) / graphLayout.width;
    zoom = Math.max(0.45, Math.min(1, Math.round(ratio * 100) / 100));
  }

  function openInspector(node: PositionedNode) {
    if (node.kind === "item") {
      drawerInitiative = null;
      drawerAskId = null;
      drawerItemId = node.id;
    } else if (node.kind === "initiative") {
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
    selectedEdgeKey = null;
    selectedId = ref.id;
  }
</script>

<div class="causality-stack">
  <section class="panel" aria-label="Causality graph controls">
    <div class="panel-head">
      <div>
        <h2>Causality Graph</h2>
        <p class="muted">
          Crossing-minimized <strong>Rests on → Unlocks</strong> dependency flow with swimlane grouping and critical-path analysis.
        </p>
      </div>
      <div class="controls-row">
        <div class="segmented" role="group" aria-label="Graph scope">
          <button
            type="button"
            class="seg-btn"
            class:active={scopeMode === "items"}
            onclick={() => {
              scopeMode = "items";
              selectedId = null;
              selectedEdgeKey = null;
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
              selectedEdgeKey = null;
            }}
          >
            Initiatives ({initiatives.length})
          </button>
          <button
            type="button"
            class="seg-btn"
            class:active={scopeMode === "goals"}
            onclick={() => {
              scopeMode = "goals";
              selectedId = null;
              selectedEdgeKey = null;
            }}
          >
            Goals ({goals.length})
          </button>
        </div>

        <div class="segmented" role="group" aria-label="Layout mode">
          <button
            type="button"
            class="seg-btn"
            class:active={layoutMode === "layered"}
            onclick={() => (layoutMode = "layered")}
          >
            Layered
          </button>
          <button
            type="button"
            class="seg-btn"
            class:active={layoutMode === "swimlane"}
            onclick={() => (layoutMode = "swimlane")}
          >
            Swimlanes
          </button>
          <button
            type="button"
            class="seg-btn"
            class:active={layoutMode === "force"}
            onclick={() => (layoutMode = "force")}
          >
            Force
          </button>
        </div>

        <button
          type="button"
          class="btn-sm"
          class:btn-active={highlightCriticalPath}
          aria-pressed={highlightCriticalPath}
          onclick={() => (highlightCriticalPath = !highlightCriticalPath)}
        >
          Critical path ({graphLayout.criticalLength})
        </button>

        <div class="segmented zoom-controls" role="group" aria-label="Zoom controls">
          <button
            type="button"
            class="seg-btn"
            aria-label="Zoom out"
            onclick={() => (zoom = Math.max(0.45, Math.round((zoom - 0.15) * 100) / 100))}
          >
            −
          </button>
          <button type="button" class="seg-btn mono" onclick={fitToWidth}>
            {Math.round(zoom * 100)}% · Fit
          </button>
          <button
            type="button"
            class="seg-btn"
            aria-label="Zoom in"
            onclick={() => (zoom = Math.min(1.5, Math.round((zoom + 0.15) * 100) / 100))}
          >
            +
          </button>
        </div>
      </div>
    </div>

    <div class="filter-strip">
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

      {#if edgeSupply}
        <div class="supply-summary muted mono">
          <span>Edges: {edgeSupply.item_edges} item · {edgeSupply.initiative_edges} init · {edgeSupply.goal_edges} goal</span>
          <span>Blocking: {edgeSupply.blocking_item_edges}</span>
          {#if edgeSupply.cross_initiative_edges > 0}
            <span>Cross-init: {edgeSupply.cross_initiative_edges}</span>
          {/if}
        </div>
      {/if}
    </div>

    <div class="legend-bar">
      <span class="legend-item"><span class="dot checked"></span> Checked / Landed</span>
      <span class="legend-item"><span class="dot in-flight"></span> In Flight / Leased</span>
      <span class="legend-item"><span class="dot planned"></span> On-Paper / Planned</span>
      <span class="legend-item"><span class="dot bottleneck"></span> Holding downstream ({bottleneckCount})</span>
      <span class="legend-item"><span class="swatch critical"></span> Critical path</span>
    </div>
  </section>

  {#if !data}
    <section class="panel"><p class="muted">Loading causality graph…</p></section>
  {:else if graphLayout.nodes.length === 0}
    <section class="panel">
      <p class="muted">No {scopeMode} found for the selected filter.</p>
    </section>
  {:else}
    <div class="graph-workspace">
      <section class="panel canvas-panel" aria-label="Causality DAG canvas">
        <div class="canvas-scroll" bind:clientWidth={canvasWidth}>
          <div
            class="dag-zoom-wrap"
            style={`width:${Math.round(graphLayout.width * zoom)}px;height:${Math.round(graphLayout.height * zoom)}px;`}
          >
            <div
              class="dag-stage"
              style={`width:${graphLayout.width}px;height:${graphLayout.height}px;transform:scale(${zoom});`}
            >
              {#if layoutMode === "swimlane"}
                {#each graphLayout.swimlanes as lane (lane.key)}
                  <div
                    class="swimlane-band"
                    style={`top:${lane.y}px;height:${lane.h}px;width:${graphLayout.width - 24}px;`}
                  >
                    <div class="swimlane-head">
                      <span class="swimlane-title">{lane.label}</span>
                      <span class="muted mono">
                        {lane.nodeCount} nodes{#if lane.blockingCount > 0} · {lane.blockingCount} holding{/if}
                      </span>
                    </div>
                  </div>
                {/each}
              {/if}

              <svg
                class="dag-edges"
                width={graphLayout.width}
                height={graphLayout.height}
                viewBox={`0 0 ${graphLayout.width} ${graphLayout.height}`}
              >
                <defs>
                  <marker id="cg-arrow-muted" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
                    <polygon points="0 0, 8 3, 0 6" class="marker-muted" />
                  </marker>
                  <marker id="cg-arrow-active" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
                    <polygon points="0 0, 8 3, 0 6" class="marker-active" />
                  </marker>
                  <marker id="cg-arrow-critical" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
                    <polygon points="0 0, 8 3, 0 6" class="marker-critical" />
                  </marker>
                </defs>
                {#each graphLayout.edges as edge (edge.key)}
                  <!-- svelte-ignore a11y_click_events_have_key_events -->
                  <path
                    d={edge.path}
                    fill="none"
                    class="edge-path"
                    class:highlighted={edge.highlighted}
                    class:critical={highlightCriticalPath && edge.onCriticalPath && !edge.highlighted}
                    class:blocking={edge.blocking && !edge.highlighted && !(highlightCriticalPath && edge.onCriticalPath)}
                    class:dimmed={Boolean(graphLayout.focusId) && !edge.highlighted}
                    marker-end={edge.highlighted
                      ? "url(#cg-arrow-active)"
                      : highlightCriticalPath && edge.onCriticalPath
                        ? "url(#cg-arrow-critical)"
                        : "url(#cg-arrow-muted)"}
                    role="button"
                    tabindex="-1"
                    aria-label={`Edge ${edge.fromId} to ${edge.toId}`}
                    onclick={() => {
                      selectedId = null;
                      selectedEdgeKey = edge.key;
                    }}
                  />
                {/each}
              </svg>

              {#each graphLayout.nodes as node (node.id)}
                {#if layoutMode === "force"}
                  <button
                    type="button"
                    class="force-dot status-{statusBadgeClass(node.status)} honesty-{node.honesty}"
                    class:selected={selectedId === node.id}
                    class:bottleneck={node.isBottleneck}
                    class:critical={highlightCriticalPath && node.onCriticalPath}
                    class:dimmed={Boolean(graphLayout.focusId) && !graphLayout.connectedIds.has(node.id)}
                    style={`left:${node.x}px;top:${node.y}px;width:${node.w}px;height:${node.h}px;`}
                    aria-label={`${node.slug}: ${node.title} (${node.status})`}
                    title={`${node.slug} (${node.status}) — ${node.title}`}
                    onclick={() => {
                      selectedEdgeKey = null;
                      selectedId = node.id;
                    }}
                    onmouseenter={() => (hoveredId = node.id)}
                    onmouseleave={() => (hoveredId = null)}
                  ></button>
                {:else}
                  <button
                    type="button"
                    class="dag-node honesty-{node.honesty}"
                    class:selected={selectedId === node.id}
                    class:bottleneck={node.isBottleneck}
                    class:critical={highlightCriticalPath && node.onCriticalPath}
                    class:dimmed={Boolean(graphLayout.focusId) && !graphLayout.connectedIds.has(node.id)}
                    style={`left:${node.x}px;top:${node.y}px;width:${node.w}px;height:${node.h}px;`}
                    onclick={() => {
                      selectedEdgeKey = null;
                      selectedId = node.id;
                    }}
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
                      {:else if node.initiativeSlug}
                        <span class="mono">{truncate(node.initiativeSlug, 16)}</span>
                      {:else if node.goalSlug}
                        <span class="mono">{node.goalSlug}</span>
                      {/if}
                      <span>{node.restsOn.length}↑ · {node.unlocks.length}↓</span>
                    </div>
                  </button>
                {/if}
              {/each}

              {#if layoutMode === "force" && hoveredId}
                {@const hNode = graphLayout.byId.get(hoveredId)}
                {#if hNode}
                  <div
                    class="force-tooltip"
                    style={`left:${Math.min(graphLayout.width - 280, hNode.x + hNode.w + 10)}px;top:${Math.max(8, hNode.y - 8)}px;`}
                    role="tooltip"
                  >
                    <div class="node-top">
                      <span class="badge {statusBadgeClass(hNode.status)}">{hNode.status}</span>
                      <span class="mono">{hNode.slug}</span>
                    </div>
                    <div class="node-title">{hNode.title}</div>
                    <div class="node-meta muted">
                      <span class="mono">{hNode.goalSlug || hNode.initiativeSlug || "standalone"}</span>
                      <span>{hNode.restsOn.length}↑ · {hNode.unlocks.length}↓</span>
                    </div>
                  </div>
                {/if}
              {/if}
            </div>
          </div>
        </div>
      </section>

      {#if activeNode}
        <aside class="panel inspector-panel" aria-label="Selected node causality">
          <div class="panel-head">
            <div>
              <div class="badge-row">
                <span class="badge {statusBadgeClass(activeNode.status)}">{activeNode.status}</span>
                <span class="badge">{honestyLabel(activeNode.honesty)}</span>
                {#if activeNode.onCriticalPath}
                  <span class="badge warn">Critical path</span>
                {/if}
              </div>
              <h3>{activeNode.title}</h3>
              <div class="muted mono">
                {activeNode.slug}{#if activeNode.goalSlug} · {activeNode.goalSlug}{/if}
              </div>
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

          {#if activeNode.kind !== "goal"}
            <div class="inspector-actions">
              <button type="button" class="btn-sm" onclick={() => openInspector(activeNode)}>
                Open {activeNode.kind === "item" ? "item" : "initiative"} drawer
              </button>
            </div>
          {/if}
        </aside>
      {:else if activeEdge}
        {@const fromNode = graphLayout.byId.get(activeEdge.fromId)}
        {@const toNode = graphLayout.byId.get(activeEdge.toId)}
        <aside class="panel inspector-panel" aria-label="Selected edge causality">
          <div class="panel-head">
            <div>
              <div class="badge-row">
                <span class="badge">{activeEdge.kind}</span>
                {#if activeEdge.blocking}
                  <span class="badge warn">Blocking</span>
                {/if}
                {#if activeEdge.onCriticalPath}
                  <span class="badge running">Critical path</span>
                {/if}
                {#if activeEdge.crossInitiative}
                  <span class="badge">Cross-initiative</span>
                {/if}
              </div>
              <h3>Dependency Edge</h3>
            </div>
            <button type="button" class="btn-ghost btn-sm" onclick={() => (selectedEdgeKey = null)}>Clear</button>
          </div>

          {#if fromNode}
            <div class="causality-block">
              <div class="section-label">Upstream (Rests on)</div>
              <button type="button" class="ref-chip" onclick={() => { selectedEdgeKey = null; selectedId = fromNode.id; }}>
                <span class="badge {statusBadgeClass(fromNode.status)}">{fromNode.status}</span>
                <span>{fromNode.title}</span>
              </button>
            </div>
          {/if}

          {#if toNode}
            <div class="causality-block">
              <div class="section-label">Downstream (Unlocks)</div>
              <button type="button" class="ref-chip" onclick={() => { selectedEdgeKey = null; selectedId = toNode.id; }}>
                <span class="badge {statusBadgeClass(toNode.status)}">{toNode.status}</span>
                <span>{toNode.title}</span>
              </button>
            </div>
          {/if}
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
  .causality-stack {
    display: grid;
    gap: 16px;
    min-width: 0;
  }
  .controls-row {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 8px;
  }
  .segmented {
    display: inline-flex;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    overflow: hidden;
    background: var(--lung-bg);
  }
  .seg-btn {
    background: transparent;
    color: var(--lung-text-muted);
    border: 0;
    border-radius: 0;
    padding: 6px 10px;
    font-size: 12px;
    white-space: nowrap;
  }
  .seg-btn:hover {
    background: var(--lung-hover-tint);
    color: var(--lung-text);
  }
  .seg-btn.active {
    background: var(--lung-surface-muted);
    color: var(--lung-text);
  }
  .btn-active {
    border-color: var(--lung-border-strong);
    background: var(--lung-surface-muted);
    color: var(--lung-text);
  }
  .filter-strip {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 12px;
    padding-top: 10px;
    border-top: 1px solid var(--lung-border);
  }
  .filter-field {
    display: flex;
    align-items: center;
    gap: 6px;
    font-size: 12px;
  }
  .supply-summary {
    display: flex;
    flex-wrap: wrap;
    gap: 12px;
    font-size: 11px;
    margin-left: auto;
  }
  .legend-bar {
    display: flex;
    flex-wrap: wrap;
    gap: 14px;
    padding-top: 10px;
    margin-top: 10px;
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
  .swatch.critical {
    width: 14px;
    height: 2px;
    display: inline-block;
    background: var(--lung-accent);
  }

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
    border-radius: var(--lung-radius-sm);
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    min-width: 0;
  }
  .dag-zoom-wrap {
    position: relative;
  }
  .dag-stage {
    position: relative;
    transform-origin: top left;
  }
  .swimlane-band {
    position: absolute;
    left: 12px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    background: var(--lung-surface);
    pointer-events: none;
  }
  .swimlane-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 12px;
    padding: 6px 12px;
    border-bottom: 1px solid var(--lung-border);
    font-size: 11.5px;
  }
  .swimlane-title {
    font-weight: 600;
    color: var(--lung-text-muted);
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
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
  .marker-critical {
    fill: var(--lung-status-warn);
  }
  .edge-path {
    stroke: var(--lung-border-strong);
    stroke-width: 1.5;
    pointer-events: stroke;
    cursor: pointer;
    transition: opacity 0.15s ease, stroke 0.15s ease;
  }
  .edge-path.blocking {
    stroke: var(--lung-text-subtle);
    stroke-dasharray: 5 3;
  }
  .edge-path.critical {
    stroke: var(--lung-status-warn);
    stroke-width: 2.25;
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
    border-radius: var(--lung-radius);
    padding: 8px 10px;
    display: grid;
    align-content: space-between;
    text-align: left;
    gap: 4px;
    cursor: pointer;
    transition: border-color 0.15s ease, background 0.15s ease, opacity 0.15s ease;
  }
  .dag-node:hover {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
  }
  .dag-node.critical {
    border-color: var(--lung-border-strong);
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
    gap: 6px;
  }
  .inspector-panel {
    display: grid;
    gap: 14px;
    min-width: 0;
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
    border-radius: var(--lung-radius-sm);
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
    border-radius: var(--lung-radius-sm);
    padding: 6px 8px;
    font-size: 12px;
    font-weight: 500;
  }
  .ref-chip:hover {
    border-color: var(--lung-border-strong);
    background: var(--lung-hover-tint);
  }
  .inspector-actions {
    padding-top: 10px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    gap: 8px;
  }
  .force-dot {
    position: absolute;
    border-radius: 999px;
    padding: 0;
    border: 2px solid var(--lung-surface);
    background: var(--lung-text-muted);
    cursor: pointer;
    transition: transform 120ms ease, opacity 120ms ease, box-shadow 120ms ease;
    box-shadow: 0 0 0 1px var(--lung-border-strong);
  }
  .force-dot:hover,
  .force-dot.selected {
    transform: scale(1.45);
    z-index: 8;
    box-shadow: 0 0 0 2px var(--lung-text);
  }
  .force-dot.status-progress,
  .force-dot.status-ready {
    background: var(--lung-semantic-progress);
  }
  .force-dot.status-running {
    background: var(--lung-semantic-running);
  }
  .force-dot.status-cost,
  .force-dot.status-warn {
    background: var(--lung-semantic-cost);
  }
  .force-dot.status-failure,
  .force-dot.status-blocked {
    background: var(--lung-semantic-failure);
  }
  .force-dot.critical {
    box-shadow: 0 0 0 2px var(--lung-semantic-cost);
  }
  .force-dot.dimmed {
    opacity: 0.16;
  }
  .force-tooltip {
    position: absolute;
    z-index: 20;
    width: 268px;
    pointer-events: none;
    background: var(--lung-surface);
    border: 1px solid var(--lung-border-strong);
    border-radius: var(--lung-radius-sm);
    padding: 10px 12px;
    display: grid;
    gap: 6px;
    box-shadow: 0 8px 24px color-mix(in srgb, var(--lung-text) 22%, transparent);
  }
</style>
