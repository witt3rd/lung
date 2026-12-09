#!/usr/bin/env node
// Headless Chromium component fixture screenshot & layout verification harness.
// Zero npm dependencies: uses Node built-ins + Chromium DevTools Protocol over WebSocket.
//
// Usage:
//   node ui/scripts/fixture-shots.mjs --out /tmp/shots [--strict-colors]
//
// When ui/dist/index.html exists, serves the built Svelte app backed by a deterministic
// mock gateway. Otherwise, serves an offline fixture harness using ui/src/app.css and
// the <style> blocks from ui/src/App.svelte and ui/src/lib/*.svelte so layout, wrapping,
// overflow, control clipping, and monochrome token rendering are always verified.

import { spawn } from "node:child_process";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const uiDir = path.resolve(__dirname, "..");

function parseArgs(argv) {
  let outDir = "";
  let checkColors = true;
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--out" && argv[i + 1]) {
      outDir = argv[++i];
    } else if (argv[i] === "--no-color-check") {
      checkColors = false;
    }
  }
  return { outDir, checkColors };
}

function findFiles(dir, ext) {
  const out = [];
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) out.push(...findFiles(full, ext));
    else if (entry.name.endsWith(ext)) out.push(full);
  }
  return out.sort();
}

function checkMonochromeTokens() {
  const violations = [];
  const svelteFiles = findFiles(path.join(uiDir, "src"), ".svelte");
  for (const file of svelteFiles) {
    const rel = path.relative(uiDir, file);
    if (rel === "src/lib/MapRelView.svelte") continue;
    const content = fs.readFileSync(file, "utf8");
    const styleMatch = content.match(/<style[^>]*>([\s\S]*?)<\/style>/);
    if (!styleMatch) continue;
    const styleText = styleMatch[1];
    const lines = styleText.split("\n");
    for (let i = 0; i < lines.length; i++) {
      const line = lines[i];
      if (/#[0-9a-fA-F]{3,8}\b/.test(line) || /rgba?\s*\(/.test(line)) {
        violations.push(`${rel}:style:${i + 1}: ${line.trim()}`);
      }
    }
  }
  return violations;
}

function extractScopedStyle(relPath) {
  const full = path.join(uiDir, relPath);
  if (!fs.existsSync(full)) return "";
  const txt = fs.readFileSync(full, "utf8");
  const m = txt.match(/<style[^>]*>([\s\S]*?)<\/style>/);
  return m ? m[1] : "";
}

const FIXTURES = {
  today: {
    view: "today.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      kpis: {
        fleet: { active: 2, idle_paused: 1, total_slots: 8, status: "2 workers active" },
        finished_24h: { landed: 14, blocked: 1 },
        needs_you: 1,
        spend_24h_pico: "12340000000000",
        spend_24h_usd: "$12.34",
      },
      needs_attention: [
        {
          kind: "ask",
          id: "ask-cap-001",
          title: "Approve $25.00 tranche for long-running verification initiative",
          reason_code: "floor-cap",
          priority_rank: 1,
        },
      ],
      self_healing: [
        {
          kind: "incident",
          incident_id: "inc-lease-42",
          pattern_key: "runFailed:leaseLapsed",
          title: "Worker lease lapsed during Lean build",
          status: "resolved",
          occurrence_count: 3,
          fix_item_id: "fix-lease-43",
          resolved_by_commit: "9a8b7c6d",
          at: 1732751000,
        },
      ],
      in_flight: [
        {
          host: "worker-alpha",
          item: "agent-ui-styleguide-and-fixture-shots-001",
          age_seconds: 185,
        },
        {
          host: "worker-beta",
          item: "gateway-read-projection-refactor-002",
          age_seconds: 412,
        },
      ],
      portfolio: [],
    },
  },
  goals: {
    view: "goals.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      goals: [
        {
          goal_id: "g-1",
          project_id: "proj-1",
          slug: "P0",
          title: "Verified bare-metal harness reliability",
          metric: "100% RC green",
          horizon: "Q4",
          priority: 0,
          key_results: [
            {
              kr_id: "kr-1",
              metric_key: "block_rate_pm",
              label: "Block rate",
              comparator: "<=",
              target: 50,
              current: 370,
              unit: "permille",
              status: "red",
              priority: 0,
            },
            {
              kr_id: "kr-2",
              metric_key: "p50_tier1_seconds",
              label: "Tier 1 p50",
              comparator: "<=",
              target: 60,
              current: 18,
              unit: "s",
              status: "met",
              priority: 1,
            },
          ],
          items_split: { landed: 14, remaining: 3, blocked: 1 },
          initiatives: {
            total: 2,
            by_status: { active: 1, waiting_decision: 1 },
            items: [
              {
                initiative_id: "ini-1",
                slug: "I-01",
                title: "Monochrome quiet UI & fixture shots",
                status: "active",
                next_step: "dispatch_ready",
                items_split: { landed: 8, remaining: 2, blocked: 0 },
                priority: 0,
              },
            ],
          },
          allocation: {
            active_workers: 2,
            queued_items: 3,
            spend_24h_pico: "12340000000000",
            spend_7d_pico: "45000000000000",
          },
        },
      ],
    },
  },
  stewardUpdate: {
    view: "steward-update.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      report: {
        report_id: "rep-1",
        project_id: "proj-1",
        project: "lung",
        steward: "steward:lung",
        steward_identity_id: "st-1",
        recipient: "owner",
        summary_text: "14 landed, 1 open ask, 1 self-healed incident",
        narrative: "### Morning summary\n- Landed `9a8b7c6d` fixing lease renewal\n- Waiting on **ask-cap-001**",
        reported_at: 1732751800,
        mentioned_refs: [
          { kind: "initiative", id: "I-01", label: "I-01" },
          { kind: "incident", id: "inc-lease-42", label: "inc-lease-42" },
        ],
      },
    },
  },
  register: {
    view: "register.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      goals: [{ slug: "P0", title: "Verified bare-metal harness reliability", priority: 0 }],
      initiatives: [
        {
          slug: "I-01",
          goal_slug: "P0",
          title: "Monochrome quiet UI & fixture shots",
          status: "active",
          next_step: "Run headless Chromium fixture verification",
          waits_on: "—",
          priority: 0,
        },
      ],
      open_asks: [
        {
          ask_id: "ask-cap-001",
          question: "Approve $25.00 tranche for long-running verification initiative?",
          reason_code: "floor-cap",
          status: "open",
          priority_rank: 1,
        },
      ],
    },
  },
  decisions: {
    view: "decisions.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      open_asks: [
        {
          ask_id: "ask-cap-001",
          question: "Approve $25.00 tranche for long-running verification initiative?",
          reason_code: "floor-cap",
          status: "open",
          priority_rank: 1,
        },
      ],
    },
  },
  queue: {
    view: "queue.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      items: [
        {
          key: "item-1",
          row: {
            id: "agent-ui-styleguide-and-fixture-shots-001",
            project: "lung",
            title: "UI Design System & Verification (Orca-inspired)",
            prompt: "UI Design System & Verification (Orca-inspired)\nVerify monochrome tokens, layout, and queue confirmation.",
            state: "claimed",
            priority: 1,
            class: "impl",
            holder: "worker-alpha",
            deps: ["dep-core-001"],
            block_kind: null,
            at: 1732751500,
            spent_pico: null,
            wall_seconds: 185,
            landed_sha: null,
          },
        },
        {
          key: "item-2",
          row: {
            id: "fix-lease-43",
            project: "lung",
            title: "Harden lease renewal heartbeat under load",
            state: "landed",
            priority: 0,
            class: "impl",
            holder: null,
            deps: [],
            block_kind: null,
            at: 1732751000,
            spent_pico: "4200000000000",
            wall_seconds: 94,
            landed_sha: "9a8b7c6d",
          },
        },
        {
          key: "item-3",
          row: {
            id: "agent-lease-lapsed-44",
            project: "lung",
            title: "Investigate lease lapse on worker-beta",
            state: "blocked",
            priority: 2,
            class: "impl",
            holder: null,
            deps: [],
            block_kind: "leaseLapsed",
            at: 1732750800,
            spent_pico: "1100000000000",
            wall_seconds: 210,
            landed_sha: null,
          },
        },
      ],
      total: 3,
      limit: 20,
      offset: 0,
      cursor: null,
      next_cursor: null,
      block_digest: {
        blocked: 1,
        landed: 1,
        other: 1,
        skipped: 0,
        by_kind: [
          { block_kind: "leaseLapsed", count: 1 },
        ],
      },
      counts: {
        total: 3,
        ready: 0,
        held: 0,
        claimed: 1,
        blocked: 1,
        landed: 1,
        cancelled: 0,
      },
    },
  },
  fleet: {
    view: "fleet.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      tenant: "fixture",
      sections: { portfolio: [], workers: [], alerts: [], queue: [] },
      items: [
        {
          key: "item-1",
          row: {
            id: "agent-ui-styleguide-and-fixture-shots-001",
            project: "lung",
            title: "UI Design System & Verification (Orca-inspired)",
            state: "claimed",
            priority: 1,
            class: "impl",
            holder: "worker-alpha",
            deps: ["dep-core-001"],
            block_kind: null,
            at: 1732751500,
            spent_pico: null,
            wall_seconds: 185,
            landed_sha: null,
          },
        },
        {
          key: "item-2",
          row: {
            id: "fix-lease-43",
            project: "lung",
            title: "Harden lease renewal heartbeat under load",
            state: "landed",
            priority: 0,
            class: "impl",
            holder: null,
            deps: [],
            block_kind: null,
            at: 1732751000,
            spent_pico: "4200000000000",
            wall_seconds: 94,
            landed_sha: "9a8b7c6d",
          },
        },
      ],
      total: 2,
      limit: 20,
      offset: 0,
    },
  },
  decisionsLog: {
    view: "decisions-log.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      decisions: [],
      items: [
        {
          decision_id: "dec-65",
          decision_number: 65,
          scope_type: "project",
          scope_id: "lung",
          areas: ["ui", "console"],
          title: "The console: Svelte on Cloudflare Workers, ui-sdk, and custom agent elements",
          status: "accepted",
          decided_at: "2026-11-19T00:00:00Z",
          decided_by: "owner",
          sections: {
            context: "Console is a read-only client of typed views.",
            decision: "Svelte 5 + ui-sdk + monochrome tokens.",
            consequences: "No direct DB access from browser.",
            open_questions: "",
            alternatives_considered: "",
          },
          design_doc_refs: ["docs/decisions/0065-the-console-svelte-on-cloudflare-ui-sdk.md"],
        },
      ],
      total: 1,
      limit: 20,
      offset: 0,
    },
  },
  graveyard: {
    view: "graveyard.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      entries: [
        {
          kind: "initiative",
          id: "ini-00",
          ref: "I-00",
          title: "Legacy polling loop",
          status: "abandoned",
          why: "Replaced by event-driven pgmq wakes and causal lineage.",
          superseded_by: "I-01",
          project: "lung",
          died_at: 1732665600,
        },
      ],
      total: 1,
      limit: 20,
      offset: 0,
    },
  },
  providers: {
    view: "providers.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      projects: [
        {
          project_id: "proj-1",
          project: "lung",
          providers: [
            {
              ref: "openrouter-main",
              kind: "api-adapter",
              priority: 0,
              credential: { source: "doppler", ref: "OPENROUTER_API_KEY" },
              allowance_id: "lung-usd",
            },
          ],
          models: {
            routeDefault: "everyday",
            everyday: [{ providerRef: "openrouter-main", model: "deepseek/deepseek-v4-flash-latest" }],
          },
          limits: { fusePico: "25000000000000", wallSeconds: 3600 },
        },
      ],
    },
  },
  askDetail: {
    view: "ask.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      ask_id: "ask-cap-001",
      question: "Approve $25.00 tranche for long-running verification initiative?",
      reason_code: "floor-cap",
      why_yours: "This is past the hard money cap, which is always yours.",
      worst_consequence: { cost: "$25.00", reversibility: "recoverable" },
      options: [
        { id: "approve", label: "Approve tranche", recommended: true },
        { id: "decline", label: "Decline & park" },
      ],
      silence_default: "Nothing happens. The work waits.",
      evidence_refs: { project: "lung", initiative: "I-01" },
      status: "open",
      stage: "proposed",
      floored: true,
      priority_rank: 1,
      version: 1,
      created_at: 1732751000,
      updated_at: 1732751000,
    },
  },
  incidentDetail: {
    view: "incident.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      incident: {
        incident_id: "inc-lease-42",
        pattern_key: "runFailed:leaseLapsed",
        title: "Worker lease lapsed during Lean build",
        status: "resolved",
        fix_item_id: "fix-lease-43",
        resolved_by_commit: "9a8b7c6d",
        created_at: 1732749000,
        resolved_at: 1732751000,
      },
      occurrences: [
        { occurrence_id: "occ-1", q: "pool", msg_id: 101, item_id: "agent-ui-000", created_at: 1732749500 },
      ],
      fix_item: { item_id: "fix-lease-43", slug: "fix-lease-43", title: "Harden lease renewal", status: "landed" },
    },
  },
  kpiDetailCost: {
    view: "kpi-detail.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      kind: "cost",
      items: [],
      failure_kinds: [],
      total_spend_pico: "12340000000000",
      total_spend_usd: "$12.34",
      spend_by_project: [
        { key: "lung", count: 12, spent_pico: "9840000000000", spent_usd: "$9.84" },
        { key: "vbm-work", count: 3, spent_pico: "2500000000000", spent_usd: "$2.50" },
      ],
      spend_by_goal: [
        { key: "P0", count: 14, spent_pico: "11000000000000", spent_usd: "$11.00" },
        { key: "unassigned", count: 1, spent_pico: "1340000000000", spent_usd: "$1.34" },
      ],
      spend_by_outcome: [
        { key: "landed", outcome: "landed", count: 14, spent_pico: "11500000000000", spent_usd: "$11.50" },
        { key: "blocked", outcome: "blocked", count: 1, spent_pico: "840000000000", spent_usd: "$0.84" },
      ],
    },
  },
  costs: {
    view: "costs.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      window_start_s: 1732665600,
      window_len_s: 86400,
      total_spend_pico: "12340000000000",
      total_spend_usd: "$12.34",
      by_project: [
        { project: "lung", count: 12, spent_pico: "9840000000000", spent_usd: "$9.84", budget_pico: "25000000000000" },
        { project: "vbm-work", count: 3, spent_pico: "2500000000000", spent_usd: "$2.50", budget_pico: null },
      ],
      by_route_class: [
        { route_class: "everyday", count: 10, spent_pico: "7200000000000", spent_usd: "$7.20" },
        { route_class: "reasoning", count: 4, spent_pico: "4500000000000", spent_usd: "$4.50" },
        { route_class: "unrouted", count: 1, spent_pico: "640000000000", spent_usd: "$0.64" },
      ],
    },
  },
  scope: {
    view: "scope.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      root_scope_id: "scope-root",
      selected_scope_id: "scope-root",
      selected_scope: {
        scope_id: "scope-root",
        kind: "portfolio",
        slug: "root",
        title: "Root Portfolio",
        project_id: null,
        budget_pico: null,
        slot_cap: 8,
        status: "active",
      },
      nodes: [
        {
          scope_id: "scope-root",
          kind: "portfolio",
          slug: "root",
          title: "Root Portfolio",
          project_id: null,
          budget_pico: null,
          slot_cap: 8,
          status: "active",
        },
        {
          scope_id: "scope-lung",
          kind: "project",
          slug: "lung",
          title: "lung",
          project_id: "proj-1",
          budget_pico: "25000000000000",
          slot_cap: 4,
          status: "active",
        },
      ],
      edges: [
        { parent_scope_id: "scope-root", child_scope_id: "scope-lung", edge_kind: "contains" },
      ],
      objective_links: [
        {
          child_goal_id: "g-1",
          parent_goal_id: "g-0",
          child_scope_id: "scope-lung",
          parent_scope_id: "scope-root",
          link_kind: "contributes_to",
          weight: 1,
        },
      ],
      rollups: [
        { scope_id: "scope-root", reachable_count: 2, queued_items: 3, active_slots: 2, deliverables_count: 1 },
        { scope_id: "scope-lung", reachable_count: 1, queued_items: 3, active_slots: 2, deliverables_count: 1 },
      ],
      deliverables: [
        {
          deliverable_id: "del-1",
          item_id: "fix-lease-43",
          scope_id: "scope-lung",
          project_id: "proj-1",
          commit_sha: "9a8b7c6d5e4f",
          commit_summary: "Harden lease renewal heartbeat under load",
          files_changed: ["impl/Lung/Queue.lean", "spec/LungSpec/Lease.lean"],
          docs_updated: ["docs/decisions/0048-lease.md"],
          unlocked_items: ["agent-ui-styleguide-and-fixture-shots-001"],
          recorded_at: "2026-11-28T12:00:00Z",
        },
      ],
      smells: [
        { kind: "unlinked_scope", scope_id: "scope-orphan", reason: "No incoming edge from root" },
      ],
      pgmq_attached: true,
    },
  },
  itemDetail: {
    view: "item.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      item: {
        id: "agent-ui-styleguide-and-fixture-shots-001",
        slug: "agent-ui-styleguide-and-fixture-shots-001",
        title: "UI Design System & Verification (Orca-inspired)",
        prompt: "Verify monochrome tokens, layout, and flight timeline rendering.",
        intent: "Verify monochrome tokens, layout, and flight timeline rendering.",
        status: "running",
        priority: 1,
        files: ["ui/scripts/fixture-shots.mjs", "scripts/test_ui_fixtures.sh"],
        project: "lung",
        initiative_slug: "I-14",
        initiative_title: "Shared UI",
        created_at: 1732751500,
        updated_at: 1732751940,
        host: "worker-alpha",
        holder: "worker-alpha",
        lease_age_seconds: 185,
      },
      outcome: null,
      lineage: [],
      incident: null,
    },
  },
  flight: {
    view: "flight.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      run_id: "run-ui-001",
      item_id: "agent-ui-styleguide-and-fixture-shots-001",
      slug: "agent-ui-styleguide-and-fixture-shots-001",
      project: "lung",
      status: "running",
      host: "worker-alpha",
      complete: false,
      dead: false,
      event_count: 3,
      spent_pico: "1850000000000",
      wall_seconds: 185,
      landed_sha: null,
      phases: [
        { phase: "claimed", start: 1732751815, finish: 1732751817, event_count: 1 },
        { phase: "build", start: 1732751817, finish: 1732751900, event_count: 1 },
        { phase: "verify", start: 1732751900, finish: null, event_count: 1 },
      ],
      events: [
        {
          seq: 1,
          at: 1732751815,
          phase: "claimed",
          kind: "lease.acquired",
          title: "Claimed on worker-alpha",
          detail: "Slot 2 leased for impl work",
          host: "worker-alpha",
          tone: "ready",
          spent_pico: null,
          wall_seconds: 2,
          pointer: null,
        },
        {
          seq: 2,
          at: 1732751860,
          phase: "build",
          kind: "lake.build",
          title: "Built LungSpec & Lung",
          detail: "Zero warnings in 43s",
          host: "worker-alpha",
          tone: "ready",
          spent_pico: "920000000000",
          wall_seconds: 43,
          pointer: "ptr://build/101",
        },
        {
          seq: 3,
          at: 1732751940,
          phase: "verify",
          kind: "tier1.running",
          title: "Running headless Chromium fixture checks",
          detail: "Checking desktop (1280x800) and mobile (390x844) viewports",
          host: "worker-alpha",
          tone: "running",
          spent_pico: "930000000000",
          wall_seconds: 140,
          pointer: "ptr://log/102",
        },
      ],
      gaps: [
        { kind: "heartbeat_gap", seq: 2, phase: "build", label: "Delayed heartbeat (12s)" },
      ],
      log_pointers: [
        { kind: "worker_log", label: "Worker stdout", url: null, pointer: "ptr://worker-alpha/run-ui-001.log", size_bytes: 24576 },
      ],
    },
  },
  health: {
    view: "health.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      window: {
        start: 1732665600,
        length_seconds: 86400,
      },
      unreadable: 1,
      rows: 18,
      landed: 14,
      blocked: 3,
      cancelled: 1,
      landed_per_day: [14],
      wall_p50_s: 94,
      wall_p90_s: 280,
      first_try_micro: 778000,
      calls: 42,
      spent_pico: "12340000000000",
      spent_usd: "$12.34",
      cache_micro: 642000,
      busy_workers_micro: 250000,
      failure_micro: 167000,
      hosts: [
        {
          key: "worker-alpha",
          rows: 12,
          landed: 10,
          blocked: 2,
          cancelled: 0,
          spent_pico: "8200000000000",
          spent_usd: "$8.20",
          calls: 28,
        },
        {
          key: "worker-beta",
          rows: 6,
          landed: 4,
          blocked: 1,
          cancelled: 1,
          spent_pico: "4140000000000",
          spent_usd: "$4.14",
          calls: 14,
        },
      ],
      projects: [
        {
          key: "lung",
          rows: 14,
          landed: 11,
          blocked: 2,
          cancelled: 1,
          spent_pico: "9840000000000",
          spent_usd: "$9.84",
          calls: 33,
        },
        {
          key: "vbm-work",
          rows: 4,
          landed: 3,
          blocked: 1,
          cancelled: 0,
          spent_pico: "2500000000000",
          spent_usd: "$2.50",
          calls: 9,
        },
      ],
      not_landed: [
        {
          key: "leaseLapsed",
          rows: 2,
          landed: 0,
          blocked: 2,
          cancelled: 0,
          spent_pico: "1420000000000",
          spent_usd: "$1.42",
          calls: 5,
        },
        {
          key: "tier1Failed",
          rows: 2,
          landed: 0,
          blocked: 1,
          cancelled: 1,
          spent_pico: "980000000000",
          spent_usd: "$0.98",
          calls: 4,
        },
      ],
    },
  },
  reports: {
    view: "reports.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      reports: [
        {
          report_id: "rep-1",
          project_id: "proj-1",
          project: "lung",
          steward: "steward:lung",
          steward_identity_id: "st-1",
          recipient: "owner",
          summary_text: "14 landed, 1 open ask, 1 self-healed incident",
          narrative: "### Morning summary\n- Landed `9a8b7c6d` fixing lease renewal\n- Waiting on owner floor-cap approval",
          report_body: {
            status: "healthy",
            landed_24h: 14,
            open_asks: 1,
          },
          cursor_outcome_at_us: 1732751800000000,
          cursor_outcome_msg_id: 412,
          reported_at: 1732751800,
          mentioned_refs: [
            { kind: "initiative", id: "I-01", label: "I-01" },
            { kind: "incident", id: "inc-lease-42", label: "inc-lease-42" },
          ],
        },
        {
          report_id: "rep-2",
          project_id: "proj-2",
          project: "vbm-work",
          steward: "steward:vbm-work",
          steward_identity_id: "st-2",
          recipient: "owner",
          summary_text: "3 landed, 1 blocked item awaiting triage",
          narrative: "3 landed, 1 blocked item awaiting triage",
          report_body: {
            status: "attention",
            landed_24h: 3,
            blocked_24h: 1,
          },
          cursor_outcome_at_us: 1732751200000000,
          cursor_outcome_msg_id: 188,
          reported_at: 1732751200,
          mentioned_refs: [
            { kind: "item", id: "fix-lease-43", label: "fix-lease-43" },
          ],
        },
      ],
      cursors: [
        {
          project_id: "proj-1",
          project: "lung",
          steward_identity_id: "st-1",
          steward: "steward:lung",
          last_seen_outcome_at: "2026-11-28T11:56:40Z",
          last_seen_outcome_msg_id: 412,
          last_seen_ask_at: "2026-11-28T11:50:00Z",
          last_reported_at: "2026-11-28T11:56:40Z",
          last_reported_status: "healthy",
          updated_at: "2026-11-28T11:56:40Z",
        },
        {
          project_id: "proj-2",
          project: "vbm-work",
          steward_identity_id: "st-2",
          steward: "steward:vbm-work",
          last_seen_outcome_at: "2026-11-28T11:46:40Z",
          last_seen_outcome_msg_id: 188,
          last_seen_ask_at: null,
          last_reported_at: "2026-11-28T11:46:40Z",
          last_reported_status: "attention",
          updated_at: "2026-11-28T11:46:40Z",
        },
      ],
      total: 2,
      limit: 10,
      offset: 0,
    },
  },
  holds: {
    view: "holds.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      away: true,
      fleet_held: true,
      holds: [
        {
          hold_id: "hold-away-001",
          tenant_id: "fixture",
          scope_type: "away",
          target_id: "fixture",
          active: true,
          reason: "Away mode enabled from Oversight UI",
          expires_at_epoch_s: null,
          created_by: "owner",
          created_at: "2026-11-28T11:55:00Z",
          updated_at: "2026-11-28T11:55:00Z",
        },
        {
          hold_id: "hold-fleet-001",
          tenant_id: "fixture",
          scope_type: "fleet",
          target_id: "fixture",
          active: true,
          reason: "Fleet hold placed from Oversight UI",
          expires_at_epoch_s: null,
          created_by: "owner",
          created_at: "2026-11-28T11:56:00Z",
          updated_at: "2026-11-28T11:56:00Z",
        },
        {
          hold_id: "hold-project-lung",
          tenant_id: "fixture",
          scope_type: "project",
          target_id: "lung",
          active: false,
          reason: "Released after verification",
          expires_at_epoch_s: null,
          created_by: "owner",
          created_at: "2026-11-28T11:30:00Z",
          updated_at: "2026-11-28T11:45:00Z",
        },
      ],
    },
  },
  backlog: {
    view: "backlog.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      project: "lung",
      items: [
        {
          item_id: "item-dag-root",
          slug: "dag-root-001",
          title: "Define typed backlog.v1 schema & decoder",
          status: "landed",
          priority: 0,
          files: ["ui/src/lib/gateway.ts"],
          deps: [],
          unmet_deps: [],
          dependents: ["dag-mid-002", "dag-leaf-003"],
          ready_to_dispatch: false,
          initiative_id: "ini-14",
          initiative_slug: "I-14",
          initiative_title: "Shared UI",
          holder: null,
          queue_state: "landed",
          rests_on: [],
          unlocks: [
            { item_id: "item-dag-mid", slug: "dag-mid-002", title: "Wire InitiativeDrawer DAG view", status: "ready" },
            { item_id: "item-dag-leaf", slug: "dag-leaf-003", title: "Add backlog-dag fixture coverage", status: "draft" },
          ],
        },
        {
          item_id: "item-dag-mid",
          slug: "dag-mid-002",
          title: "Wire InitiativeDrawer DAG view",
          status: "ready",
          priority: 1,
          files: ["ui/src/lib/InitiativeDrawer.svelte"],
          deps: ["dag-root-001"],
          unmet_deps: [],
          dependents: ["dag-leaf-003"],
          ready_to_dispatch: true,
          initiative_id: "ini-14",
          initiative_slug: "I-14",
          initiative_title: "Shared UI",
          holder: null,
          queue_state: "ready",
          rests_on: [
            { item_id: "item-dag-root", slug: "dag-root-001", title: "Define typed backlog.v1 schema & decoder", status: "landed" },
          ],
          unlocks: [
            { item_id: "item-dag-leaf", slug: "dag-leaf-003", title: "Add backlog-dag fixture coverage", status: "draft" },
          ],
        },
        {
          item_id: "item-dag-leaf",
          slug: "dag-leaf-003",
          title: "Add backlog-dag fixture coverage",
          status: "draft",
          priority: 2,
          files: ["ui/scripts/fixture-shots.mjs", "scripts/test_ui_fixtures.sh"],
          deps: ["dag-root-001", "dag-mid-002"],
          unmet_deps: ["dag-mid-002"],
          dependents: [],
          ready_to_dispatch: false,
          initiative_id: "ini-14",
          initiative_slug: "I-14",
          initiative_title: "Shared UI",
          holder: null,
          queue_state: null,
          rests_on: [
            { item_id: "item-dag-root", slug: "dag-root-001", title: "Define typed backlog.v1 schema & decoder", status: "landed" },
            { item_id: "item-dag-mid", slug: "dag-mid-002", title: "Wire InitiativeDrawer DAG view", status: "ready" },
          ],
          unlocks: [],
        },
      ],
      edges: [
        { item_id: "item-dag-mid", depends_on_item_id: "item-dag-root" },
        { item_id: "item-dag-leaf", depends_on_item_id: "item-dag-root" },
        { item_id: "item-dag-leaf", depends_on_item_id: "item-dag-mid" },
      ],
      counts: {
        total: 3,
        ready: 1,
        queued: 0,
        claimed: 0,
        landed: 1,
        blocked: 0,
        waiting_deps: 1,
      },
    },
  },
  causality: {
    view: "causality.v1",
    tenant: "fixture",
    project: null,
    as_of_ms: 1732752000000,
    freshness: "live",
    data: {
      goals: [
        {
          goal_id: "g-1",
          slug: "P0",
          title: "Verified bare-metal harness reliability",
          priority: 0,
          project: "lung",
        },
        {
          goal_id: "g-2",
          slug: "P1",
          title: "Causality graph & Map/Rel UI coverage",
          priority: 1,
          project: "lung",
        },
      ],
      initiatives: [
        {
          initiative_id: "ini-1",
          slug: "I-01",
          title: "Monochrome quiet UI & fixture shots",
          status: "completed",
          next_step: "done",
          waiting_on_kind: "none",
          waiting_on_ref: "",
          waiting_ask_id: null,
          priority: 0,
          goal_slug: "P0",
          goal_title: "Verified bare-metal harness reliability",
          project: "lung",
          rests_on: [],
          unlocks: [
            { kind: "initiative", id: "ini-14", slug: "I-14", title: "Shared UI", status: "active" },
          ],
        },
        {
          initiative_id: "ini-14",
          slug: "I-14",
          title: "Shared UI",
          status: "active",
          next_step: "dispatch_ready",
          waiting_on_kind: "none",
          waiting_on_ref: "",
          waiting_ask_id: null,
          priority: 1,
          goal_slug: "P1",
          goal_title: "Causality graph & Map/Rel UI coverage",
          project: "lung",
          rests_on: [
            { kind: "initiative", id: "ini-1", slug: "I-01", title: "Monochrome quiet UI & fixture shots", status: "completed" },
          ],
          unlocks: [],
        },
      ],
      items: [
        {
          item_id: "item-dag-root",
          slug: "dag-root-001",
          title: "Define typed causality.v1 schema & decoder",
          status: "landed",
          priority: 0,
          initiative_id: "ini-14",
          initiative_slug: "I-14",
          goal_slug: "P1",
          project: "lung",
          holder: null,
          lease_age_seconds: null,
          rests_on: [],
          unlocks: [
            { kind: "item", id: "item-dag-mid", slug: "dag-mid-002", title: "Render CausalityGraphView & MapRelView", status: "claimed" },
            { kind: "item", id: "item-dag-leaf", slug: "dag-leaf-003", title: "Add causality & Map/Rel fixture coverage", status: "ready" },
          ],
        },
        {
          item_id: "item-dag-mid",
          slug: "dag-mid-002",
          title: "Render CausalityGraphView & MapRelView",
          status: "claimed",
          priority: 1,
          initiative_id: "ini-14",
          initiative_slug: "I-14",
          goal_slug: "P1",
          project: "lung",
          holder: "worker-alpha",
          lease_age_seconds: 185,
          rests_on: [
            { kind: "item", id: "item-dag-root", slug: "dag-root-001", title: "Define typed causality.v1 schema & decoder", status: "landed" },
          ],
          unlocks: [
            { kind: "item", id: "item-dag-leaf", slug: "dag-leaf-003", title: "Add causality & Map/Rel fixture coverage", status: "ready" },
          ],
        },
        {
          item_id: "item-dag-leaf",
          slug: "dag-leaf-003",
          title: "Add causality & Map/Rel fixture coverage",
          status: "ready",
          priority: 2,
          initiative_id: "ini-14",
          initiative_slug: "I-14",
          goal_slug: "P1",
          project: "lung",
          holder: null,
          lease_age_seconds: null,
          rests_on: [
            { kind: "item", id: "item-dag-root", slug: "dag-root-001", title: "Define typed causality.v1 schema & decoder", status: "landed" },
            { kind: "item", id: "item-dag-mid", slug: "dag-mid-002", title: "Render CausalityGraphView & MapRelView", status: "claimed" },
          ],
          unlocks: [],
        },
      ],
      edges: [
        {
          from_id: "item-dag-root",
          to_id: "item-dag-mid",
          kind: "rests_on",
          blocking: false,
          from_status: "landed",
          to_status: "claimed",
          cross_initiative: false,
          standalone: false,
        },
        {
          from_id: "item-dag-mid",
          to_id: "item-dag-leaf",
          kind: "rests_on",
          blocking: true,
          from_status: "claimed",
          to_status: "ready",
          cross_initiative: false,
          standalone: false,
        },
        {
          from_id: "item-dag-root",
          to_id: "item-dag-leaf",
          kind: "rests_on",
          blocking: false,
          from_status: "landed",
          to_status: "ready",
          cross_initiative: false,
          standalone: false,
        },
      ],
      initiative_edges: [
        {
          from_id: "ini-1",
          to_id: "ini-14",
          kind: "rests_on",
          blocking: false,
          from_status: "completed",
          to_status: "active",
          edge_count: 1,
        },
      ],
      goal_edges: [
        {
          from_id: "g-1",
          to_id: "g-2",
          kind: "contributes_to",
          weight: 1,
          blocking: false,
          child_scope_id: "scope-lung",
          parent_scope_id: "scope-root",
        },
      ],
      edge_supply: {
        item_edges: 3,
        initiative_edges: 1,
        goal_edges: 1,
        blocking_item_edges: 1,
        blocking_initiative_edges: 0,
        blocking_goal_edges: 0,
        cross_initiative_edges: 0,
        standalone_items: 0,
        standalone_edges: 0,
      },
    },
  },
};

function buildOfflineHarnessHtml() {
  const appCss = fs.readFileSync(path.join(uiDir, "src/app.css"), "utf8");
  const appShellCss = extractScopedStyle("src/App.svelte");
  const canvasCss = extractScopedStyle("src/lib/UnfoldingCanvas.svelte");
  const deliverableCss = extractScopedStyle("src/lib/DeliverableViewer.svelte");
  const caseCss = extractScopedStyle("src/lib/CaseNarrativeCard.svelte");
  const tailCss = extractScopedStyle("src/lib/WorkerTailViewer.svelte");
  const stewardDrawerCss = extractScopedStyle("src/lib/StewardDrawer.svelte");
  const breadcrumbsCss = extractScopedStyle("src/lib/OversightBreadcrumbs.svelte");
  const kpiStripCss = extractScopedStyle("src/lib/OversightKpiStrip.svelte");
  const workUnitDrawerCss = extractScopedStyle("src/lib/WorkUnitDrawer.svelte");
  const incidentCaseDrawerCss = extractScopedStyle("src/lib/IncidentCaseDrawer.svelte");
  const queueCss = extractScopedStyle("src/lib/QueueView.svelte");
  const graveyardCss = extractScopedStyle("src/lib/GraveyardView.svelte");
  const decisionDrawerCss = extractScopedStyle("src/lib/DecisionDrawer.svelte");
  const kpiDrawerCss = extractScopedStyle("src/lib/KpiDetailDrawer.svelte");
  const decisionsCss = extractScopedStyle("src/lib/DecisionsView.svelte");
  const submitWorkModalCss = extractScopedStyle("src/lib/SubmitWorkModal.svelte");
  const underHoodCss = extractScopedStyle("src/lib/UnderHoodView.svelte");
  const confirmationCss = extractScopedStyle("src/lib/agent-elements/Confirmation.svelte");
  const initiativeDrawerCss = extractScopedStyle("src/lib/InitiativeDrawer.svelte");
  const causalityGraphCss = extractScopedStyle("src/lib/CausalityGraphView.svelte");
  const mapRelCss = extractScopedStyle("src/lib/MapRelView.svelte");

  return `<!doctype html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Fleet Oversight — Fixture Harness</title>
  <style>${appCss}
${appShellCss}
${canvasCss}
${deliverableCss}
${caseCss}
${tailCss}
${stewardDrawerCss}
${breadcrumbsCss}
${kpiStripCss}
${workUnitDrawerCss}
${incidentCaseDrawerCss}
${queueCss}
${graveyardCss}
${decisionDrawerCss}
${kpiDrawerCss}
${decisionsCss}
${submitWorkModalCss}
${underHoodCss}
${confirmationCss}
${initiativeDrawerCss}
${causalityGraphCss}
${mapRelCss}
  </style>
</head>
<body class="lung-ui-host">
  <div class="workspace" id="root"></div>
  <script>
    const FIXTURES = ${JSON.stringify(FIXTURES)};
    const TABS = [
      { id: "today", label: "Today", badge: "2", cls: "running" },
      { id: "goals", label: "Goals & Priorities", badge: "1", cls: "" },
      { id: "needs-you", label: "Needs you", badge: "1", cls: "warn" },
      { id: "initiatives", label: "Initiatives", badge: "1", cls: "" },
      { id: "queue", label: "Queue & Outcomes", badge: "2", cls: "" },
      { id: "decisions", label: "Decisions", badge: "1", cls: "" },
      { id: "graveyard", label: "Graveyard", badge: "1", cls: "" },
      { id: "providers", label: "Providers & Models", badge: "1", cls: "" },
      { id: "under-hood", label: "Under the hood", badge: "", cls: "" }
    ];

    let currentView = "today";
    let drawerMode = null;
    let holdsState = {
      away: Boolean(FIXTURES.holds.data.away),
      fleet_held: Boolean(FIXTURES.holds.data.fleet_held),
    };

    function esc(s) {
      return String(s ?? "").replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
    }

    function renderMain(view) {
      if (view === "today") {
        const d = FIXTURES.today.data;
        const sc = FIXTURES.scope.data;
        const g = FIXTURES.goals.data.goals[0];
        const deliv = sc.deliverables[0];
        const rep = FIXTURES.stewardUpdate.data.report;
        return \`
          <nav class="scope-breadcrumbs" aria-label="Scope zoom breadcrumbs">
            <button type="button" class="crumb-btn active">Root Portfolio</button>
            <span class="crumb-sep">→</span>
            <button type="button" class="crumb-btn">lung</button>
            <div class="utility-pills">
              <button type="button" class="btn-ghost btn-sm \${holdsState.away ? 'away-active' : ''}" aria-pressed="\${holdsState.away}" onclick="window.__toggleAway()">\${holdsState.away ? 'Away: On' : 'Away'}</button>
              <button type="button" class="btn-ghost btn-sm \${holdsState.fleet_held ? 'hold-active' : ''}" aria-pressed="\${holdsState.fleet_held}" onclick="window.__toggleHold()">\${holdsState.fleet_held ? 'Fleet Held' : 'Hold Fleet'}</button>
              <button type="button" class="btn-ghost btn-sm" onclick="window.__setView('causality-graph')">Causality</button>
              <button type="button" class="btn-ghost btn-sm" onclick="window.__setView('queue')">Queue (2)</button>
              <button type="button" class="btn-ghost btn-sm" onclick="window.__setView('decisions')">Decisions</button>
              <button type="button" class="btn-ghost btn-sm" onclick="window.__setView('graveyard')">Graveyard</button>
              <button type="button" class="btn-ghost btn-sm" onclick="window.__setView('providers')">Providers</button>
              <button type="button" class="btn-ghost btn-sm" onclick="window.__setView('under-hood')">Hood</button>
            </div>
          </nav>
          <section class="kpi-grid" aria-label="Fleet status summary">
            <button type="button" class="kpi-card kpi-interactive">
              <div class="kpi-head-row"><span class="kpi-label">Fleet</span><span class="kpi-drill-hint">In-Flight →</span></div>
              <div class="kpi-value">\${d.kpis.fleet.active} / \${d.kpis.fleet.total_slots} slots</div>
              <div class="kpi-context">\${esc(d.kpis.fleet.status)}</div>
            </button>
            <div class="kpi-card kpi-progress-card">
              <div class="kpi-head-row"><span class="kpi-label">Progress (24h)</span><span class="kpi-drill-hint">24h Breakdown</span></div>
              <div class="kpi-split-actions">
                <button type="button" class="kpi-split-btn kpi-value kpi-progress" onclick="window.__openDrawer('kpi-landed')">\${d.kpis.finished_24h.landed} landed</button>
                <button type="button" class="kpi-split-btn kpi-context" onclick="window.__openDrawer('kpi-blocked')"><span class="kpi-failure">\${d.kpis.finished_24h.blocked} blocked</span><span class="kpi-inline-arrow">→</span></button>
              </div>
            </div>
            <button type="button" class="kpi-card kpi-interactive kpi-warn-card" onclick="window.__setView('needs-you')">
              <div class="kpi-head-row"><span class="kpi-label">Needs You</span><span class="kpi-drill-hint">Decisions →</span></div>
              <div class="kpi-value">\${d.kpis.needs_you}</div>
              <div class="kpi-context">1 open decision</div>
            </button>
            <button type="button" class="kpi-card kpi-interactive" onclick="window.__openDrawer('kpi-cost')">
              <div class="kpi-head-row"><span class="kpi-label">Cost (24h)</span><span class="kpi-drill-hint">Breakdown →</span></div>
              <div class="kpi-value kpi-cost">\${esc(d.kpis.spend_24h_usd)}</div>
              <div class="kpi-context">exact pico-USD spend</div>
            </button>
          </section>
          <section class="panel">
            <div class="panel-head">
              <div><h2>Needs You</h2><p class="muted">Open operator decisions.</p></div>
              <span class="badge cost">\${d.needs_attention.length} open</span>
            </div>
            <ul class="attention-list">
              \${d.needs_attention.map(it => \`<li><button type="button" class="attention-row" onclick="window.__openDrawer('decision')"><span class="row-main"><span class="badge cost">\${esc(it.reason_code)}</span><span class="attention-title">\${esc(it.title)}</span></span><span class="muted mono">\${esc(it.id)}</span></button></li>\`).join("")}
            </ul>
          </section>
          <section class="panel">
            <div class="panel-head">
              <div>
                <h2>Steward Briefs</h2>
                <p class="muted">Verbal assessment, rationale, and priorities from descendant stewards.</p>
              </div>
              <span class="badge insight">1 steward</span>
            </div>
            <div class="briefs-grid">
              <article class="brief-card">
                <div class="panel-head">
                  <div class="brief-meta">
                    <span class="badge insight mono">\${esc(rep.steward)}</span>
                    <span class="badge mono">\${esc(rep.project)}</span>
                  </div>
                  <button type="button" class="btn-ghost btn-sm">Ask Steward</button>
                </div>
                <div class="insight-box"><div class="markdown"><p>\${esc(rep.summary_text)}</p></div></div>
              </article>
            </div>
          </section>
          <section class="panel">
            <div class="panel-head">
              <h2>OKR Ladder &amp; Smells</h2>
              <div class="badge-row">
                <button type="button" class="btn-sm" onclick="window.__openDrawer('submit-work')">+ Submit Work</button>
                <span class="badge failure">\${sc.smells.length} structural smells</span>
              </div>
            </div>
            <div class="smells-strip"><button type="button" class="smell-chip"><span class="badge failure">unlinked_scope</span><span>Unlinked scope: scope-orphan</span></button></div>
            <div class="okr-node">
              <div class="okr-goal-head"><span class="okr-goal-title">\${esc(g.title)}</span><span class="kpi-progress mono">\${g.items_split.landed} landed / \${g.items_split.remaining} remaining</span><span class="badge cost">$12.34 (24h)</span></div>
              <div class="kr-pills">
                \${(g.key_results || []).map(kr => \`<span class="badge \${kr.status === 'met' ? 'progress' : kr.status === 'on_track' ? 'running' : kr.status === 'at_risk' ? 'cost' : 'failure'}">\${esc(kr.label)} \${kr.unit === 'permille' ? Math.round(kr.current / 10) + '%' : kr.current + kr.unit} / &lt;\${kr.unit === 'permille' ? Math.round(kr.target / 10) + '%' : kr.target + kr.unit}</span>\`).join("")}
              </div>
            </div>
          </section>
          <section class="panel">
            <div class="panel-head"><h2>In Flight &amp; Live Worker Tail</h2><span class="badge running">\${d.in_flight.length} running</span></div>
            <div class="table-wrap"><table><thead><tr><th>Host</th><th>Work Unit</th><th>Age</th><th>Action</th></tr></thead><tbody>
              \${d.in_flight.map(w => \`<tr><td class="mono">\${esc(w.host)}</td><td class="mono">\${esc(w.item)}</td><td>3m 5s</td><td><button type="button" class="btn-ghost btn-sm">Live Tail</button></td></tr>\`).join("")}
            </tbody></table></div>
          </section>
          <section class="panel">
            <div class="panel-head"><h2>Deliverables</h2><span class="badge progress">1 recorded</span></div>
            <div class="deliverable-card"><div class="deliverable-head"><span class="badge progress mono">\${esc(deliv.commit_sha.slice(0,8))}</span><span class="deliverable-title">\${esc(deliv.commit_summary)}</span></div></div>
          </section>\`;
      }
      if (view === "needs-you") {
        const asks = FIXTURES.decisions.data.open_asks;
        return \`<section class="panel">
          <div class="panel-head"><div><h2>Needs you</h2><p class="muted">Open asks waiting on an operator decision.</p></div><span class="muted">\${asks.length} open</span></div>
          <ul class="attention-list">\${asks.map(a => \`<li><button type="button" class="attention-row" onclick="window.__openDrawer('decision')"><span class="row-main"><span class="badge warn">\${esc(a.reason_code)}</span><span>\${esc(a.question)}</span></span><span class="mono muted">\${esc(a.ask_id)}</span></button></li>\`).join("")}</ul>
        </section>\`;
      }
      if (view === "goals") {
        const g = FIXTURES.goals.data.goals[0];
        return \`<section class="panel"><div class="panel-head"><div><h2>Goals &amp; Priorities</h2><p class="muted">Priority order and allocation across active work.</p></div><button type="button">New Goal</button></div>
          <div class="priorities-grid"><div class="priority-pill"><div class="row-between"><span class="badge">P\${g.priority}</span><span class="muted">\${esc(g.horizon)}</span></div><div class="priority-title">\${esc(g.title)}</div><div class="priority-meta muted"><span>\${g.allocation.active_workers} workers</span><span>· $12.34 (24h)</span></div></div></div>
        </section>\`;
      }
      if (view === "initiatives") {
        const ini = FIXTURES.register.data.initiatives[0];
        return \`<section class="panel"><div class="panel-head"><div><h2>Initiatives</h2><p class="muted">Register grouped by goal.</p></div><div class="filters"><label class="filter-field"><span class="muted">Goal</span><select><option>All goals</option></select></label></div></div>
          <div class="table-wrap"><table><thead><tr><th>Initiative</th><th>Status</th><th>Next step</th><th>Waiting on</th></tr></thead><tbody>
            <tr><td><div>\${esc(ini.title)}</div><div class="muted mono">\${esc(ini.slug)}</div></td><td><span class="badge running">\${esc(ini.status)}</span></td><td>\${esc(ini.next_step)}</td><td class="muted">\${esc(ini.waits_on)}</td></tr>
          </tbody></table></div></section>\`;
      }
      if (view === "queue") {
        const qd = FIXTURES.queue.data;
        const rows = qd.items.map(e => e.row);
        const blockKinds = qd.block_digest.by_kind.map(k => k.block_kind);
        return \`<section class="panel"><div class="panel-head"><div><h2>Queue &amp; Outcomes</h2><p class="muted">Click any task row to inspect details or cancel active work.</p></div>
          <div class="filters">
            <label class="filter-field"><span class="muted">Status</span><select><option>All statuses</option><option>Claimed</option><option>Stuck (blocked)</option><option>Finished (landed)</option></select></label>
            <label class="filter-field"><span class="muted">Block kind</span><select><option>All block kinds</option>\${blockKinds.map(k => \`<option value="\${esc(k)}">\${esc(k)}</option>\`).join("")}</select></label>
            <form class="search-form" onsubmit="event.preventDefault()"><input type="search" placeholder="Search id, title, project…" aria-label="Search queue tasks" /><button type="submit" class="btn-ghost btn-sm">Search</button></form>
          </div></div>
          <div class="table-wrap"><table><thead><tr><th>Task</th><th>Project</th><th>Status</th><th>Class</th><th>Duration</th><th>Spend</th></tr></thead><tbody>
            \${rows.map(r => \`<tr class="clickable-row" onclick="window.__openDrawer('queue-confirm')"><td><div class="row-title">\${esc(r.title)}</div><div class="muted mono">\${esc(r.id)}</div></td><td class="mono">\${esc(r.project)}</td><td><span class="badge \${r.state === 'landed' ? 'ready' : r.state === 'blocked' ? 'blocked' : 'running'}">\${esc(r.state === 'landed' ? 'finished' : r.state === 'blocked' ? 'stuck' : r.state)}</span></td><td class="mono">\${esc(r.class)}</td><td>\${r.wall_seconds}s</td><td class="mono">\${r.spent_pico ? (r.id === 'fix-lease-43' ? '$4.20' : '$1.10') : '—'}</td></tr>\`).join("")}
          </tbody></table></div>
          <div class="pager"><span class="muted">Showing 1–\${rows.length} of \${qd.total}</span><div class="pager-actions"><button type="button" class="btn-ghost btn-sm" disabled>Previous</button><button type="button" class="btn-ghost btn-sm" disabled>Next</button></div></div>
        </section>\`;
      }
      if (view === "decisions") {
        const d = FIXTURES.decisionsLog.data.items[0];
        return \`<section class="panel"><div class="panel-head"><div><h2>Decisions</h2><p class="muted">Architecture and operational decisions.</p></div></div>
          <ul class="decision-list"><li class="decision-item"><button type="button" class="decision-summary"><span class="decision-main"><span class="badge ready">#0065</span><span class="decision-title">\${esc(d.title)}</span></span><span class="badge">\${esc(d.status)}</span></button></li></ul>
        </section>\`;
      }
      if (view === "graveyard") {
        const e = FIXTURES.graveyard.data.entries[0];
        return \`<section class="panel"><div class="panel-head"><div><h2>Graveyard</h2><p class="muted">Every approach that died, was superseded, or resolved — and why.</p></div></div>
          <ul class="graveyard-list"><li class="graveyard-card"><button type="button" class="graveyard-row"><div class="graveyard-head"><div class="graveyard-title-row"><span class="badge">\${esc(e.kind)}</span><span class="badge">\${esc(e.status)}</span><span class="mono muted">\${esc(e.ref)}</span><span class="graveyard-title">\${esc(e.title)}</span></div><span>2026-11-27</span></div><p class="graveyard-why">\${esc(e.why)}</p></button></li></ul>
        </section>\`;
      }
      if (view === "causality-graph" || view === "causality-force" || view === "causality-map-rel") {
        const isMapRel = view === "causality-map-rel";
        const isForce = view === "causality-force";
        const cd = FIXTURES.causality.data;
        const statusCls = (s) => (s === "ready" || s === "landed" || s === "completed" ? "ready" : s === "claimed" || s === "active" ? "running" : s === "blocked" ? "blocked" : "");
        const honestyCls = (s) => (s === "landed" || s === "completed" ? "checked" : s === "claimed" || s === "active" ? "in_flight" : "planned");
        const nodes = isForce
          ? [
              { ...cd.items[0], x: 48, y: 56, w: 220, h: 86, onCritical: true, bottleneck: false },
              { ...cd.items[1], x: 312, y: 184, w: 220, h: 86, onCritical: true, bottleneck: true },
              { ...cd.items[2], x: 576, y: 72, w: 220, h: 86, onCritical: true, bottleneck: false },
            ]
          : [
              { ...cd.items[0], x: 24, y: 56, w: 220, h: 86, onCritical: true, bottleneck: false },
              { ...cd.items[1], x: 292, y: 56, w: 220, h: 86, onCritical: true, bottleneck: true },
              { ...cd.items[2], x: 560, y: 56, w: 220, h: 86, onCritical: true, bottleneck: false },
            ];
        const byId = new Map(nodes.map(n => [n.item_id, n]));
        const edgePaths = cd.edges.map(e => {
          const a = byId.get(e.from_id);
          const b = byId.get(e.to_id);
          let path;
          if (isForce) {
            const cx1 = a.x + a.w / 2;
            const cy1 = a.y + a.h / 2;
            const cx2 = b.x + b.w / 2;
            const cy2 = b.y + b.h / 2;
            const mx = (cx1 + cx2) / 2;
            const my = (cy1 + cy2) / 2;
            const nx = -(cy2 - cy1) * 0.12;
            const ny = (cx2 - cx1) * 0.12;
            path = \`M \${cx1} \${cy1} Q \${Math.round(mx + nx)} \${Math.round(my + ny)}, \${cx2} \${cy2}\`;
          } else {
            const x1 = a.x + a.w;
            const y1 = a.y + a.h / 2;
            const x2 = b.x;
            const y2 = b.y + b.h / 2;
            const dx = Math.max(36, Math.round((x2 - x1) * 0.45));
            path = \`M \${x1} \${y1} C \${x1 + dx} \${y1}, \${x2 - dx} \${y2}, \${x2} \${y2}\`;
          }
          return {
            key: \`\${e.from_id}->\${e.to_id}\`,
            path,
            blocking: e.blocking,
            onCritical: e.from_id !== "item-dag-root" || e.to_id !== "item-dag-leaf",
          };
        });
        const stageW = isForce ? 844 : 804;
        const stageH = isForce ? 360 : 180;
        const sel = nodes[1];
        const toggleBar = \`
          <div class="causality-view-bar">
            <div class="causality-mode-toggle" role="group" aria-label="Causality view mode">
              <button type="button" class="causality-mode-btn \${!isMapRel ? "active" : ""}" aria-pressed="\${!isMapRel}" onclick="window.__setView('causality-graph')">Causality Graph</button>
              <button type="button" class="causality-mode-btn \${isMapRel ? "active" : ""}" aria-pressed="\${isMapRel}" onclick="window.__setView('causality-map-rel')">Map / Rel</button>
            </div>
          </div>\`;
        if (!isMapRel) {
          return toggleBar + \`<div class="causality-stack">
            <section class="panel" aria-label="Causality graph controls">
              <div class="panel-head">
                <div>
                  <h2>Causality Graph</h2>
                  <p class="muted">Crossing-minimized <strong>Rests on → Unlocks</strong> dependency flow with swimlane grouping and critical-path analysis.</p>
                </div>
                <div class="controls-row">
                  <div class="segmented" role="group" aria-label="Graph scope">
                    <button type="button" class="seg-btn active">Items (\${cd.items.length})</button>
                    <button type="button" class="seg-btn">Initiatives (\${cd.initiatives.length})</button>
                    <button type="button" class="seg-btn">Goals (\${cd.goals.length})</button>
                  </div>
                  <div class="segmented" role="group" aria-label="Layout mode">
                    <button type="button" class="seg-btn \${!isForce ? "active" : ""}" onclick="window.__setView('causality-graph')">Layered</button>
                    <button type="button" class="seg-btn">Swimlanes</button>
                    <button type="button" class="seg-btn \${isForce ? "active" : ""}" onclick="window.__setView('causality-force')">Force</button>
                  </div>
                  <button type="button" class="btn-sm btn-active" aria-pressed="true">Critical path (3)</button>
                  <div class="segmented zoom-controls" role="group" aria-label="Zoom controls">
                    <button type="button" class="seg-btn" aria-label="Zoom out">−</button>
                    <button type="button" class="seg-btn mono">100% · Fit</button>
                    <button type="button" class="seg-btn" aria-label="Zoom in">+</button>
                  </div>
                </div>
              </div>
              <div class="filter-strip">
                <label class="filter-field"><span class="muted">Project</span><select><option value="">All projects</option><option value="lung">lung</option></select></label>
                <label class="filter-field"><span class="muted">Goal</span><select><option value="">All goals</option><option value="P1">P1 — Causality graph &amp; Map/Rel</option></select></label>
                <div class="supply-summary muted mono">
                  <span>Edges: \${cd.edge_supply.item_edges} item · \${cd.edge_supply.initiative_edges} init · \${cd.edge_supply.goal_edges} goal</span>
                  <span>Blocking: \${cd.edge_supply.blocking_item_edges}</span>
                </div>
              </div>
              <div class="legend-bar">
                <span class="legend-item"><span class="dot checked"></span> Checked / Landed</span>
                <span class="legend-item"><span class="dot in-flight"></span> In Flight / Leased</span>
                <span class="legend-item"><span class="dot planned"></span> On-Paper / Planned</span>
                <span class="legend-item"><span class="dot bottleneck"></span> Holding downstream (1)</span>
                <span class="legend-item"><span class="swatch critical"></span> Critical path</span>
              </div>
            </section>
            <div class="graph-workspace">
              <section class="panel canvas-panel" aria-label="Causality DAG canvas">
                <div class="canvas-scroll">
                  <div class="dag-zoom-wrap" style="width:\${stageW}px;height:\${stageH}px;">
                    <div class="dag-stage" style="width:\${stageW}px;height:\${stageH}px;">
                      <svg class="dag-edges" width="\${stageW}" height="\${stageH}" viewBox="0 0 \${stageW} \${stageH}">
                        \${edgePaths.map(ep => \`<path d="\${ep.path}" fill="none" class="edge-path \${ep.onCritical ? "critical" : ""} \${ep.blocking ? "blocking" : ""}" />\`).join("")}
                      </svg>
                      \${nodes.map((n, idx) => \`<button type="button" class="dag-node honesty-\${honestyCls(n.status)} \${idx === 1 ? "selected" : ""} \${n.bottleneck ? "bottleneck" : ""} \${n.onCritical ? "critical" : ""}" style="left:\${n.x}px;top:\${n.y}px;width:\${n.w}px;height:\${n.h}px;">
                        <div class="node-top"><span class="badge \${statusCls(n.status)}">\${esc(n.status)}</span><span class="muted mono">\${esc(n.slug)}</span></div>
                        <div class="node-title">\${esc(n.title)}</div>
                        <div class="node-meta muted"><span class="mono">\${esc(n.holder || n.initiative_slug)}</span><span>\${n.rests_on.length}↑ · \${n.unlocks.length}↓</span></div>
                      </button>\`).join("")}
                    </div>
                  </div>
                </div>
              </section>
              <aside class="panel inspector-panel" aria-label="Selected node causality">
                <div class="panel-head">
                  <div>
                    <div class="badge-row"><span class="badge \${statusCls(sel.status)}">\${esc(sel.status)}</span><span class="badge warn">holding downstream</span></div>
                    <h3>\${esc(sel.title)}</h3>
                    <div class="muted mono">\${esc(sel.slug)}</div>
                  </div>
                </div>
                <div class="lease-strip"><span class="muted">Active lease:</span><span class="mono">\${esc(sel.holder)}</span><span class="muted mono">3m 5s</span></div>
                <div class="causality-block">
                  <div class="section-label">Rests on (1)</div>
                  <div class="ref-list"><button type="button" class="ref-chip"><span class="badge ready">landed</span><span class="mono">dag-root-001</span></button></div>
                </div>
                <div class="causality-block">
                  <div class="section-label">Unlocks (1)</div>
                  <div class="ref-list"><button type="button" class="ref-chip"><span class="badge ready">ready</span><span class="mono">dag-leaf-003</span></button></div>
                </div>
              </aside>
            </div>
          </div>\`;
        }
        return toggleBar + \`<div class="map-stack">
          <section class="panel" aria-label="Causality graph controls">
            <div class="panel-head">
              <div>
                <h2>Map / Rel — Causality Graph</h2>
                <p class="muted">Left-to-right <strong>Rests on → Unlocks</strong> dependency flow across goals, initiatives, and work items.</p>
              </div>
              <div class="controls-row">
                <div class="segmented" role="group" aria-label="Graph granularity">
                  <button type="button" class="seg-btn active">Items (\${cd.items.length})</button>
                  <button type="button" class="seg-btn">Initiatives (\${cd.initiatives.length})</button>
                </div>
                <label class="filter-field"><span class="muted">Project</span><select><option value="">All projects</option><option value="lung">lung</option></select></label>
                <label class="filter-field"><span class="muted">Goal</span><select><option value="">All goals</option><option value="P1">P1 — Causality graph &amp; Map/Rel</option></select></label>
              </div>
            </div>
            <div class="legend-bar">
              <span class="legend-item"><span class="dot checked"></span> Checked / Landed</span>
              <span class="legend-item"><span class="dot in-flight"></span> In Flight / Leased</span>
              <span class="legend-item"><span class="dot planned"></span> On-Paper / Planned</span>
              <span class="legend-item"><span class="dot bottleneck"></span> Holding downstream (1)</span>
            </div>
          </section>
          <div class="graph-workspace">
            <section class="panel canvas-panel" aria-label="Causality DAG canvas">
              <div class="canvas-scroll">
                <div class="dag-stage" style="width:\${stageW}px;height:\${stageH}px;">
                  <svg class="dag-edges" width="\${stageW}" height="\${stageH}" viewBox="0 0 \${stageW} \${stageH}" aria-hidden="true">
                    \${edgePaths.map(ep => \`<path d="\${ep.path}" fill="none" class="edge-path \${ep.blocking ? "blocking" : ""}" />\`).join("")}
                  </svg>
                  \${nodes.map((n, idx) => \`<button type="button" class="dag-node honesty-\${honestyCls(n.status)} \${idx === 1 ? "selected" : ""} \${n.bottleneck ? "bottleneck" : ""}" style="left:\${n.x}px;top:\${n.y}px;width:\${n.w}px;height:\${n.h}px;">
                    <div class="node-top"><span class="badge \${statusCls(n.status)}">\${esc(n.status)}</span><span class="muted mono">\${esc(n.slug)}</span></div>
                    <div class="node-title">\${esc(n.title)}</div>
                    <div class="node-meta muted"><span class="mono">\${esc(n.holder || n.initiative_slug)}</span><span>\${n.rests_on.length}↑ · \${n.unlocks.length}↓</span></div>
                  </button>\`).join("")}
                </div>
              </div>
            </section>
            <aside class="panel inspector-panel" aria-label="Selected node causality">
              <div class="panel-head">
                <div>
                  <div class="badge-row"><span class="badge \${statusCls(sel.status)}">\${esc(sel.status)}</span><span class="badge warn">holding downstream</span></div>
                  <h3>\${esc(sel.title)}</h3>
                  <div class="muted mono">\${esc(sel.slug)}</div>
                </div>
              </div>
              <div class="lease-strip"><span class="muted">Active lease:</span><span class="mono">\${esc(sel.holder)}</span><span class="muted mono">3m 5s</span></div>
              <div class="causality-block">
                <div class="section-label">Rests on (1)</div>
                <div class="ref-list"><button type="button" class="ref-chip"><span class="badge ready">landed</span><span class="mono">dag-root-001</span></button></div>
              </div>
              <div class="causality-block">
                <div class="section-label">Unlocks (1)</div>
                <div class="ref-list"><button type="button" class="ref-chip"><span class="badge ready">ready</span><span class="mono">dag-leaf-003</span></button></div>
              </div>
            </aside>
          </div>
        </div>\`;
      }
      if (view === "providers") {
        const p = FIXTURES.providers.data.projects[0];
        return \`<section class="panel"><div class="panel-head"><div><h2>Providers &amp; Models</h2><p class="muted">Configured providers, fallback chains, and spend limits.</p></div><button type="button" class="btn-ghost btn-sm">Edit</button></div>
          <div class="table-wrap"><table><thead><tr><th>Project</th><th>Provider</th><th>Default Route</th><th>Wall Limit</th></tr></thead><tbody>
            <tr><td class="mono">\${esc(p.project)}</td><td class="mono">\${esc(p.providers[0].ref)}</td><td class="mono">\${esc(p.models.everyday[0].model)}</td><td>1h</td></tr>
          </tbody></table></div></section>\`;
      }
      const h = FIXTURES.health.data;
      const pct = (micro) => {
        if (micro === null || micro === undefined) return "—";
        const tenths = Math.round(micro / 1000);
        return \`\${Math.floor(tenths / 10)}.\${Math.abs(tenths % 10)}%\`;
      };
      const renderHealthRows = (rows, showLanded) => rows.map(r => \`<tr>
        <td class="mono">\${esc(r.key)}</td>
        <td class="mono">\${r.rows}</td>
        \${showLanded ? \`<td class="mono">\${r.landed}</td>\` : ""}
        <td class="mono">\${r.blocked}</td>
        <td class="mono">\${r.cancelled}</td>
        <td class="mono">\${r.calls}</td>
        <td class="mono">\${esc(r.spent_usd)}</td>
      </tr>\`).join("");
      return \`<section class="panel">
        <div class="panel-head">
          <div><h2>Under the hood</h2><p class="muted">Fleet health metrics, gateway status, data freshness, and raw payload inspection.</p></div>
          <div class="head-actions">
            <button type="button" class="btn-ghost btn-sm">Refresh health</button>
            <button type="button" class="btn-ghost btn-sm">Show diagnostics</button>
          </div>
        </div>
        <div class="hood-card">
          <div class="panel-head">
            <h3>Fleet health (24h window)</h3>
            <span class="muted mono">\${h.rows} outcomes · \${h.calls} calls · \${esc(h.spent_usd)}</span>
          </div>
          <div class="health-kpis">
            <div class="health-kpi"><span class="kpi-label">Landed / Blocked / Cancelled</span><span class="kpi-val mono">\${h.landed} / \${h.blocked} / \${h.cancelled}</span><span class="kpi-sub muted mono">\${h.unreadable} unreadable</span></div>
            <div class="health-kpi"><span class="kpi-label">Wall time (p50 / p90)</span><span class="kpi-val mono">1m 34s / 4m 40s</span></div>
            <div class="health-kpi"><span class="kpi-label">First-try share</span><span class="kpi-val mono">\${pct(h.first_try_micro)}</span></div>
            <div class="health-kpi"><span class="kpi-label">Cache share</span><span class="kpi-val mono">\${pct(h.cache_micro)}</span></div>
            <div class="health-kpi"><span class="kpi-label">Failure share</span><span class="kpi-val mono">\${pct(h.failure_micro)}</span></div>
            <div class="health-kpi"><span class="kpi-label">Busy workers</span><span class="kpi-val mono">\${pct(h.busy_workers_micro)}</span></div>
          </div>
          <div class="group-block">
            <h4>By host</h4>
            <div class="table-wrap"><table><thead><tr><th>Host</th><th>Rows</th><th>Landed</th><th>Blocked</th><th>Cancelled</th><th>Calls</th><th>Spend</th></tr></thead><tbody>\${renderHealthRows(h.hosts, true)}</tbody></table></div>
          </div>
          <div class="group-block">
            <h4>By project</h4>
            <div class="table-wrap"><table><thead><tr><th>Project</th><th>Rows</th><th>Landed</th><th>Blocked</th><th>Cancelled</th><th>Calls</th><th>Spend</th></tr></thead><tbody>\${renderHealthRows(h.projects, true)}</tbody></table></div>
          </div>
          <div class="group-block">
            <h4>Not-landed causes</h4>
            <div class="table-wrap"><table><thead><tr><th>Cause</th><th>Rows</th><th>Blocked</th><th>Cancelled</th><th>Calls</th><th>Spend</th></tr></thead><tbody>\${renderHealthRows(h.not_landed, false)}</tbody></table></div>
          </div>
        </div>
        <p class="muted">Diagnostics are collapsed by default. Expand to inspect gateway status and raw JSON.</p>
      </section>\`;
    }

    function renderDrawer() {
      if (drawerMode === "decision") {
        const a = FIXTURES.askDetail.data;
        return \`<div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Decision details">
          <div class="drawer">
            <div class="panel-head"><div><h3>\${esc(a.question)}</h3><div class="muted mono">\${esc(a.ask_id)}</div></div><button type="button" class="btn-ghost btn-sm" onclick="window.__openDrawer(null)">Close</button></div>
            <p class="muted">\${esc(a.why_yours)}</p>
            <div class="confirm-row"><button type="button">\${esc(a.options[0].label)}</button><button type="button" class="btn-ghost">\${esc(a.options[1].label)}</button></div>
          </div>
        </div>\`;
      }
      if (drawerMode === "incident") {
        const inc = FIXTURES.incidentDetail.data.incident;
        return \`<div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Incident details">
          <div class="drawer">
            <div class="panel-head"><div><h3>\${esc(inc.title)}</h3><div class="muted mono">\${esc(inc.incident_id)}</div></div><button type="button" class="btn-ghost btn-sm" onclick="window.__openDrawer(null)">Close</button></div>
            <div class="case-card"><div class="case-head"><span class="badge insight">Self-Healing Case</span><span>Symptom → Root Cause → Action → Prevention</span></div></div>
            <p class="muted">Pattern: <code class="mono">\${esc(inc.pattern_key)}</code> · Fixed in <code class="mono">\${esc(inc.resolved_by_commit)}</code></p>
          </div>
        </div>\`;
      }
      if (drawerMode === "kpi-cost") {
        const kd = FIXTURES.kpiDetailCost.data;
        const c = FIXTURES.costs.data;
        const pct = (p, tot) => Number((BigInt(p) * 100n) / BigInt(tot));
        const renderBucket = (label, p, tot, usd, meta) => {
          const share = pct(p, tot);
          return \`<div class="breakdown-row"><div class="row-between"><span class="mono">\${esc(label)}</span><span class="mono kpi-cost">\${esc(usd)} (\${share}% · \${meta})</span></div><div class="share-bar"><div class="share-fill" style="width:\${share}%"></div></div></div>\`;
        };
        return \`<div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Cost Breakdown (24h)">
          <div class="drawer">
            <div class="panel-head"><div><div class="badge-row"><span class="badge cost">cost</span><span class="badge cost mono">\${esc(kd.total_spend_usd)}</span></div><h3>Cost Breakdown (24h)</h3><p class="muted">Exact pico-USD spend in the last 24h by project, goal, route class, and outcome kind.</p></div><button type="button" class="btn-ghost btn-sm close-btn" onclick="window.__openDrawer(null)">Close</button></div>
            <section class="drawer-section"><div class="section-label">Total 24h Spend</div><div class="cost-hero"><span class="kpi-cost mono cost-total">\${esc(kd.total_spend_usd)}</span><span class="muted mono">\${esc(kd.total_spend_pico)} pico-USD</span></div></section>
            <section class="drawer-section"><div class="section-label">By Project</div><div class="breakdown-list">\${kd.spend_by_project.map(r => renderBucket(r.key, r.spent_pico, kd.total_spend_pico, r.spent_usd, \`\${r.count} runs\`)).join("")}</div></section>
            <section class="drawer-section"><div class="section-label">By Goal</div><div class="breakdown-list">\${kd.spend_by_goal.map(r => renderBucket(r.key, r.spent_pico, kd.total_spend_pico, r.spent_usd, \`\${r.count} runs\`)).join("")}</div></section>
            <section class="drawer-section"><div class="section-label">By Route Class</div><div class="breakdown-list">\${c.by_route_class.map(r => renderBucket(r.route_class, r.spent_pico, c.total_spend_pico, r.spent_usd, \`\${r.count} runs\`)).join("")}</div></section>
            <section class="drawer-section"><div class="section-label">By Outcome Kind</div><div class="breakdown-list">\${kd.spend_by_outcome.map(r => renderBucket(r.key, r.spent_pico, kd.total_spend_pico, r.spent_usd, \`\${r.count}\`)).join("")}</div></section>
          </div>
        </div>\`;
      }
      if (drawerMode === "work-unit") {
        const it = FIXTURES.itemDetail.data.item;
        const fl = FIXTURES.flight.data;
        const toneCls = (t) => (t === "neutral" ? "" : t);
        return \`<div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Work unit details">
          <div class="drawer">
            <div class="panel-head">
              <div>
                <div class="badge-row">
                  <span class="badge running">\${esc(it.status)}</span>
                  <span class="badge">p\${it.priority}</span>
                  <span class="badge mono">\${esc(it.initiative_slug)}</span>
                </div>
                <h3>\${esc(it.title)}</h3>
                <div class="muted mono">\${esc(it.id)}</div>
              </div>
              <button type="button" class="btn-ghost btn-sm close-btn" onclick="window.__openDrawer(null)" aria-label="Close">Close</button>
            </div>
            <section class="drawer-section">
              <div class="section-label">Work Unit</div>
              <dl class="detail-kv">
                <dt>Project</dt><dd class="mono">\${esc(it.project)}</dd>
                <dt>Initiative</dt><dd>\${esc(it.initiative_title)}</dd>
                <dt>Running on</dt><dd class="mono">\${esc(it.host)} <span class="muted">(3m 5s elapsed)</span></dd>
                <dt>Files</dt><dd class="mono">\${esc(it.files.join(", "))}</dd>
              </dl>
            </section>
            <section class="drawer-section" aria-label="Run flight timeline">
              <div class="row-between">
                <div class="section-label">Flight Timeline</div>
                <div class="badge-row">
                  <span class="badge mono">\${fl.events.length} events</span>
                  <span class="badge mono">3m 5s</span>
                  <span class="badge cost mono">$1.85</span>
                </div>
              </div>
              <div class="badge-row">
                \${fl.phases.map(ph => \`<span class="badge mono">\${esc(ph.phase)} · \${ph.event_count}</span>\`).join("")}
              </div>
              <div class="flight-gaps" role="status">
                \${fl.gaps.map(g => \`<span class="badge warn mono">Gap: \${esc(g.label)} (#\${g.seq})</span>\`).join("")}
              </div>
              <ol class="flight-timeline">
                \${fl.events.map(ev => \`<li class="flight-event">
                  <div class="row-between">
                    <div class="badge-row">
                      <span class="badge \${toneCls(ev.tone)}">\${esc(ev.phase)}</span>
                      <span class="flight-event-title">\${esc(ev.title)}</span>
                    </div>
                    <span class="muted mono flight-event-time">11:59:00</span>
                  </div>
                  \${ev.detail ? \`<div class="muted flight-event-detail">\${esc(ev.detail)}</div>\` : ""}
                  <div class="flight-event-meta mono muted">
                    \${ev.host ? \`<span>host \${esc(ev.host)}</span>\` : ""}
                    \${ev.wall_seconds != null ? \`<span>\${ev.wall_seconds}s</span>\` : ""}
                    \${ev.spent_pico ? \`<span>$0.92</span>\` : ""}
                    \${ev.pointer ? \`<span>\${esc(ev.pointer)}</span>\` : ""}
                  </div>
                </li>\`).join("")}
              </ol>
              <div class="flight-logs">
                <div class="section-label">Evidence &amp; Logs</div>
                <ul class="detail-list">
                  \${fl.log_pointers.map(lp => \`<li class="mono muted">\${esc(lp.label)}: \${esc(lp.pointer)}</li>\`).join("")}
                </ul>
              </div>
            </section>
            <div class="drawer-actions">
              <button type="button" class="btn-ghost btn-sm">Live Worker Tail</button>
              <button type="button" class="btn-ghost btn-sm">Steer</button>
              <button type="button" class="btn-ghost btn-sm">Cancel</button>
            </div>
          </div>
        </div>\`;
      }
      if (drawerMode === "submit-work") {
        return \`<div class="modal-backdrop" role="dialog" aria-modal="true" aria-label="Submit Work">
          <form class="modal-card" onsubmit="event.preventDefault()">
            <div class="panel-head">
              <div>
                <h3>Submit Work</h3>
                <p class="muted">Enqueue a new work item to the pool queue via <code>/v1/commands/submit</code>.</p>
              </div>
              <button type="button" class="btn-ghost btn-sm close-btn" onclick="window.__openDrawer(null)" aria-label="Close">Close</button>
            </div>
            <div class="section-block">
              <div class="section-label">1. Target &amp; Intent</div>
              <label class="field">
                <span>Project</span>
                <select class="mono"><option value="lung">lung</option><option value="vbm-work">vbm-work</option></select>
              </label>
              <label class="field">
                <span>Intent</span>
                <textarea rows="3" placeholder="First line becomes the work-item title; add full task instructions below…">Shared UI (I-14): verify submit-work modal layout</textarea>
              </label>
              <label class="field">
                <span>Done When</span>
                <input type="text" value="implemented cleanly, zero warnings, Tier 1 green" />
              </label>
            </div>
            <div class="section-block">
              <div class="row-between">
                <div class="section-label">2. Scope &amp; Routing</div>
                <button type="button" class="btn-ghost btn-sm">Hide Routing</button>
              </div>
              <label class="field">
                <span>Files (comma-separated, optional)</span>
                <input type="text" class="mono" value="ui/scripts/fixture-shots.mjs, scripts/test_ui_fixtures.sh" />
              </label>
              <div class="field-row">
                <label class="field">
                  <span>Profile (optional)</span>
                  <input type="text" class="mono" value="everyday" />
                </label>
                <label class="field">
                  <span>Target Steward / Identity (optional)</span>
                  <input type="text" class="mono" placeholder="e.g. steward-slug" disabled />
                </label>
              </div>
              <div class="field-row">
                <label class="field">
                  <span>Keys (comma-separated, optional)</span>
                  <input type="text" class="mono" value="ui, i14" />
                </label>
                <label class="field">
                  <span>Depends On (comma-separated, optional)</span>
                  <input type="text" class="mono" placeholder="e.g. item-id-1" />
                </label>
              </div>
              <div class="field-row">
                <label class="field">
                  <span>Priority (non-negative integer, optional)</span>
                  <input type="number" min="0" step="1" class="mono" value="0" />
                </label>
                <label class="field">
                  <span>Thread (optional)</span>
                  <input type="text" class="mono" placeholder="e.g. thread-ref" />
                </label>
              </div>
            </div>
            <div class="modal-actions">
              <button type="button" class="btn-ghost" onclick="window.__openDrawer(null)">Cancel</button>
              <button type="submit">Submit Work</button>
            </div>
          </form>
        </div>\`;
      }
      if (drawerMode === "steward" || drawerMode === "steward-reports") {
        const isReports = drawerMode === "steward-reports";
        const rdata = FIXTURES.reports.data;
        const statusCls = (s) => {
          const v = String(s || "").toLowerCase();
          if (v === "healthy" || v === "active" || v === "ok") return "ready";
          if (v === "attention" || v === "warn") return "warn";
          if (v === "blocked" || v === "error") return "blocked";
          return "insight";
        };
        return \`<div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Contextual Steward Drawer">
          <div class="steward-drawer">
            <div class="panel-head">
              <div>
                <div class="badge-row"><span class="badge insight">Steward</span><span class="badge mono">Root Portfolio</span></div>
                <h3>\${isReports ? "Steward Reports Feed" : "Contextual Steward Chat"}</h3>
              </div>
              <div class="drawer-head-actions">
                <div class="tab-strip" role="tablist" aria-label="Steward drawer sections">
                  <button type="button" role="tab" aria-selected="\${!isReports}" class="btn-ghost btn-sm tab-btn \${!isReports ? "active" : ""}" onclick="window.__openDrawer('steward')">Chat</button>
                  <button type="button" role="tab" aria-selected="\${isReports}" class="btn-ghost btn-sm tab-btn \${isReports ? "active" : ""}" onclick="window.__openDrawer('steward-reports')">Reports (\${rdata.total})</button>
                </div>
                <button type="button" class="btn-ghost btn-sm close-btn" onclick="window.__openDrawer(null)" aria-label="Close">Close</button>
              </div>
            </div>
            \${isReports ? \`<section class="reports-feed" aria-label="Steward reports feed">
              <div class="panel-head">
                <div class="filters">
                  <label class="filter-field"><span class="muted">Project</span><select><option value="">All projects</option><option value="lung">lung</option></select></label>
                  <label class="filter-field"><span class="muted">Steward</span><select><option value="">All stewards</option><option value="steward:lung">steward:lung</option></select></label>
                  <form class="search-form" onsubmit="event.preventDefault()"><input type="search" placeholder="Search reports…" aria-label="Search steward reports" /><button type="submit" class="btn-ghost btn-sm">Search</button></form>
                </div>
                <button type="button" class="btn-ghost btn-sm">Refresh</button>
              </div>
              <div class="cursors-strip" aria-label="Steward outcome cursors">
                \${rdata.cursors.map(cur => \`<div class="cursor-pill">
                  <div class="badge-row">
                    <span class="badge insight mono">\${esc(cur.steward || cur.steward_identity_id)}</span>
                    \${cur.project ? \`<span class="badge mono">\${esc(cur.project)}</span>\` : ""}
                    \${cur.last_reported_status ? \`<span class="badge \${statusCls(cur.last_reported_status)}">\${esc(cur.last_reported_status)}</span>\` : ""}
                  </div>
                  <div class="muted mono cursor-meta"><span>msg #\${cur.last_seen_outcome_msg_id}</span><span>· reported 2026-11-28</span></div>
                </div>\`).join("")}
              </div>
              <ul class="reports-list">
                \${rdata.reports.map((rep, idx) => \`<li class="report-card">
                  <div class="panel-head">
                    <div class="badge-row">
                      <span class="badge insight mono">\${esc(rep.steward)}</span>
                      \${rep.project ? \`<span class="badge mono">\${esc(rep.project)}</span>\` : ""}
                      <span class="badge \${statusCls(rep.report_body?.status)}">\${esc(rep.report_body?.status || "recorded")}</span>
                      <span class="badge mono">cursor #\${rep.cursor_outcome_msg_id}</span>
                    </div>
                    <span class="muted mono report-time">2026-11-28 11:56</span>
                  </div>
                  <p class="report-summary">\${esc(rep.summary_text)}</p>
                  <div class="badge-row">
                    \${rep.mentioned_refs.map(ref => \`<span class="badge mono">\${esc(ref.kind)}: \${esc(ref.label)}</span>\`).join("")}
                  </div>
                  <div class="row-between">
                    <span class="muted mono report-id">\${esc(rep.report_id)} · to \${esc(rep.recipient)}</span>
                    \${idx === 0 ? \`<button type="button" class="btn-ghost btn-sm" aria-expanded="true">Hide Narrative</button>\` : ""}
                  </div>
                  \${idx === 0 ? \`<div class="report-narrative"><div class="markdown"><p>\${esc(rep.narrative)}</p></div></div>\` : ""}
                </li>\`).join("")}
              </ul>
              <div class="pager"><span class="muted">Showing 1–\${rdata.reports.length} of \${rdata.total}</span><div class="pager-actions"><button type="button" class="btn-ghost btn-sm" disabled>Previous</button><button type="button" class="btn-ghost btn-sm" disabled>Next</button></div></div>
            </section>\` : \`<div class="filters"><label class="filter-field"><span>Scope</span><select><option value="lung">lung</option></select></label></div>\`}
          </div>
        </div>\`;
      }
      if (drawerMode === "confirmation-prompt") {
        return \`<div class="modal-backdrop" role="dialog" aria-modal="true" aria-label="Submit Work">
          <form class="modal-card" onsubmit="event.preventDefault()">
            <div class="panel-head">
              <div>
                <h3>Submit Work</h3>
                <p class="muted">Enqueue a new work item to the pool queue via <code>/v1/commands/submit</code>.</p>
              </div>
              <button type="button" class="btn-ghost btn-sm close-btn" onclick="window.__openDrawer(null)" aria-label="Close">Close</button>
            </div>
            <section class="ae-confirm" aria-label="Confirm work submission">
              <div class="ae-confirm-head">
                <strong class="ae-confirm-title">Confirm work submission</strong>
                <span class="ae-confirm-badge ae-confirm-pending">pending</span>
              </div>
              <p class="ae-confirm-summary">Submit new work item to lung queue (requires operator confirmation)</p>
              <dl class="ae-confirm-meta">
                <div><dt>Project</dt><dd><code>lung</code></dd></div>
                <div><dt>Intent</dt><dd>Shared UI (I-14): verify confirmation prompt layout</dd></div>
                <div><dt>Done when</dt><dd>implemented cleanly, zero warnings, Tier 1 green</dd></div>
              </dl>
              <div class="ae-confirm-actions">
                <button type="button" class="btn-ghost btn-sm" onclick="window.__openDrawer(null)">Dismiss</button>
                <button type="button" class="btn-sm">Approve</button>
              </div>
            </section>
            <div class="section-block">
              <div class="section-label">1. Target &amp; Intent</div>
              <label class="field">
                <span>Project</span>
                <select class="mono" disabled><option value="lung">lung</option></select>
              </label>
              <label class="field">
                <span>Intent</span>
                <textarea rows="2" disabled>Shared UI (I-14): verify confirmation prompt layout</textarea>
              </label>
            </div>
            <div class="modal-actions">
              <button type="button" class="btn-ghost" onclick="window.__openDrawer(null)">Cancel</button>
              <button type="submit" disabled>Submit Work</button>
            </div>
          </form>
        </div>\`;
      }
      if (drawerMode === "queue-confirm") {
        const item = FIXTURES.queue.data.items[0].row;
        return \`<div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Task details">
          <div class="drawer">
            <div class="panel-head">
              <div>
                <h3>\${esc(item.title)}</h3>
                <div class="muted mono">\${esc(item.id)}</div>
              </div>
              <button type="button" class="btn-ghost btn-sm close-btn" onclick="window.__openDrawer(null)" aria-label="Close">Close</button>
            </div>
            <dl class="detail-kv">
              <dt>Title</dt><dd>\${esc(item.title)}</dd>
              <dt>Status</dt><dd><span class="badge running">\${esc(item.state)} (\${esc(item.state)})</span></dd>
              <dt>Project</dt><dd class="mono">\${esc(item.project)}</dd>
              <dt>Class</dt><dd class="mono">\${esc(item.class)}</dd>
              <dt>Priority</dt><dd>p\${item.priority}</dd>
              <dt>Holder</dt><dd class="mono">\${esc(item.holder ?? "—")}</dd>
              <dt>Block reason</dt><dd>\${esc(item.block_kind ?? "—")}</dd>
              <dt>Dependencies</dt><dd class="mono">\${esc(item.deps.join(", "))}</dd>
              <dt>Wall time</dt><dd>3m 5s</dd>
              <dt>Spend</dt><dd class="mono">—</dd>
              <dt>Landed commit</dt><dd class="mono">—</dd>
            </dl>
            <section class="ae-confirm" aria-label="Confirm task cancellation">
              <div class="ae-confirm-head">
                <strong class="ae-confirm-title">Confirm task cancellation</strong>
                <span class="ae-confirm-badge ae-confirm-pending">pending</span>
              </div>
              <p class="ae-confirm-summary">Cancel active work item \${esc(item.id)} on \${esc(item.holder)}? (requires operator confirmation)</p>
              <dl class="ae-confirm-meta">
                <div><dt>Project</dt><dd><code>\${esc(item.project)}</code></dd></div>
                <div><dt>Intent</dt><dd>\${esc(item.title)}</dd></div>
              </dl>
              <div class="ae-confirm-actions">
                <button type="button" class="btn-ghost btn-sm" onclick="window.__openDrawer(null)">Dismiss</button>
                <button type="button" class="btn-sm">Approve</button>
              </div>
            </section>
            <div class="drawer-actions">
              <button type="button" class="btn-danger btn-sm" disabled>Cancel task</button>
            </div>
          </div>
        </div>\`;
      }
      if (drawerMode === "backlog-dag") {
        const bl = FIXTURES.backlog.data;
        const upNext = bl.items.filter(it => it.status !== "landed");
        const badgeCls = (s) => (s === "ready" || s === "landed" ? "ready" : s === "claimed" || s === "queued" ? "running" : s === "blocked" ? "blocked" : "");
        return \`<div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Initiative details">
          <div class="drawer">
            <div class="panel-head">
              <div>
                <div class="badge-row">
                  <span class="badge running">active</span>
                  <span class="badge mono">I-14</span>
                  <span class="badge">p0</span>
                </div>
                <h3>Shared UI &amp; Backlog DAG</h3>
                <div class="muted mono">P0 · 3 items</div>
              </div>
              <button type="button" class="btn-ghost btn-sm close-btn" onclick="window.__openDrawer(null)" aria-label="Close">Close</button>
            </div>
            <section class="drawer-section">
              <div class="row-between">
                <div class="section-label">Progress &amp; DAG</div>
                <span class="muted mono">1 done · 0 running · 2 left (33%)</span>
              </div>
              <div class="ini-progress-track" aria-hidden="true">
                <div class="ini-progress-fill" style="width: 33%"></div>
              </div>
              <div class="dag-summary-row" aria-label="Dependency DAG summary">
                <span class="badge ready">\${bl.counts.ready} ready to dispatch</span>
                <span class="badge warn">\${bl.counts.waiting_deps} waiting deps</span>
                <span class="badge mono">\${bl.edges.length} dep edges</span>
              </div>
            </section>
            <section class="drawer-section">
              <div class="section-label">Up next (\${upNext.length} remaining)</div>
              <ul class="item-list">
                \${upNext.map(dag => \`<li class="dag-item-card">
                  <button type="button" class="item-row">
                    <span class="item-main">
                      <span class="badge \${badgeCls(dag.status)}">\${esc(dag.status)}</span>
                      \${dag.ready_to_dispatch ? \`<span class="badge ready">dispatchable</span>\` : dag.unmet_deps.length > 0 ? \`<span class="badge warn">\${dag.unmet_deps.length} unmet dep\${dag.unmet_deps.length === 1 ? "" : "s"}</span>\` : ""}
                      <span>\${esc(dag.title)}</span>
                    </span>
                    <span class="muted mono">\${esc(dag.slug)} · p\${dag.priority}</span>
                  </button>
                  <div class="dag-causality">
                    \${dag.rests_on.length > 0 ? \`<div class="dag-group">
                      <span class="dag-label">Rests on</span>
                      <div class="dag-chips">
                        \${dag.rests_on.map(dep => \`<button type="button" class="dag-chip"><span class="badge \${badgeCls(dep.status)}">\${esc(dep.status)}</span><span class="mono">\${esc(dep.slug)}</span></button>\`).join("")}
                      </div>
                    </div>\` : ""}
                    \${dag.unlocks.length > 0 ? \`<div class="dag-group">
                      <span class="dag-label">Unlocks</span>
                      <div class="dag-chips">
                        \${dag.unlocks.map(ds => \`<button type="button" class="dag-chip"><span class="badge \${badgeCls(ds.status)}">\${esc(ds.status)}</span><span class="mono">\${esc(ds.slug)}</span></button>\`).join("")}
                      </div>
                    </div>\` : ""}
                  </div>
                </li>\`).join("")}
              </ul>
            </section>
          </div>
        </div>\`;
      }
      return "";
    }

    function render() {
      document.getElementById("root").innerHTML = \`
        <div class="canvas-shell">
          <header class="topbar">
            <div class="brand-group"><div class="brand-title">Fleet Oversight</div><span class="badge mono">tenant: fixture</span><span class="freshness-line muted">Updated 12:00:00 · live</span></div>
            <div class="controls"><button type="button" class="btn-ghost" onclick="window.__openDrawer('steward')">Steward Chat</button><label class="toggle"><input type="checkbox" checked /> Auto-refresh (5s)</label><button type="button">Refresh</button></div>
          </header>
          <main class="content">\${renderMain(currentView)}</main>
        </div>
        \${renderDrawer()}
      \`;
    }

    window.__setView = (v) => { currentView = v; drawerMode = null; render(); };
    window.__openDrawer = (m) => { drawerMode = m; render(); };
    window.__toggleAway = () => { holdsState.away = !holdsState.away; render(); };
    window.__toggleHold = () => { holdsState.fleet_held = !holdsState.fleet_held; render(); };
    render();
  </script>
</body>
</html>`;
}

function startFixtureServer() {
  const distIndex = path.join(uiDir, "dist/index.html");
  const hasDist = fs.existsSync(distIndex);

  const server = http.createServer((req, res) => {
    const u = new URL(req.url || "/", "http://127.0.0.1");
    if (u.pathname === "/healthz") {
      res.writeHead(200, { "content-type": "application/json" });
      res.end(JSON.stringify({ ok: true, status: "ok", as_of_ms: 1732752000000 }));
      return;
    }
    if (u.pathname.startsWith("/v1/views/")) {
      const name = u.pathname.slice("/v1/views/".length);
      const map = {
        "scope.v1": FIXTURES.scope,
        "today.v1": FIXTURES.today,
        "goals.v1": FIXTURES.goals,
        "steward-update.v1": FIXTURES.stewardUpdate,
        "register.v1": FIXTURES.register,
        "decisions.v1": FIXTURES.decisions,
        "queue.v1": FIXTURES.queue,
        "fleet.v1": FIXTURES.fleet,
        "decisions-log.v1": FIXTURES.decisionsLog,
        "graveyard.v1": FIXTURES.graveyard,
        "providers.v1": FIXTURES.providers,
        "ask.v1": FIXTURES.askDetail,
        "incident.v1": FIXTURES.incidentDetail,
        "kpi-detail.v1": FIXTURES.kpiDetailCost,
        "costs.v1": FIXTURES.costs,
        "item.v1": FIXTURES.itemDetail,
        "flight.v1": FIXTURES.flight,
        "health.v1": FIXTURES.health,
        "reports.v1": FIXTURES.reports,
        "holds.v1": FIXTURES.holds,
        "backlog.v1": FIXTURES.backlog,
        "causality.v1": FIXTURES.causality,
        "chat-sessions.v1": { view: "chat-sessions.v1", tenant: "fixture", project: null, as_of_ms: 1732752000000, freshness: "live", data: { sessions: [] } },
      };
      const payload = map[name];
      res.writeHead(payload ? 200 : 404, { "content-type": "application/json" });
      res.end(JSON.stringify(payload ?? { error: "not_found" }));
      return;
    }

    if (hasDist) {
      const rel = u.pathname === "/" ? "index.html" : u.pathname.replace(/^\/+/, "");
      const target = path.join(uiDir, "dist", rel);
      if (fs.existsSync(target) && fs.statSync(target).isFile()) {
        const ext = path.extname(target);
        const ct = ext === ".html" ? "text/html" : ext === ".js" ? "application/javascript" : ext === ".css" ? "text/css" : "application/octet-stream";
        res.writeHead(200, { "content-type": ct });
        res.end(fs.readFileSync(target));
        return;
      }
      res.writeHead(200, { "content-type": "text/html" });
      res.end(fs.readFileSync(distIndex));
      return;
    }

    res.writeHead(200, { "content-type": "text/html" });
    res.end(buildOfflineHarnessHtml());
  });

  return new Promise((resolve) => {
    server.listen(0, "127.0.0.1", () => {
      const addr = server.address();
      resolve({ server, url: `http://127.0.0.1:${addr.port}`, mode: hasDist ? "dist" : "offline-harness" });
    });
  });
}

async function runChromiumChecks(baseUrl, outDir) {
  const cdpRoot = os.tmpdir().length > 40 ? "/tmp" : os.tmpdir();
  const userDataDir = fs.mkdtempSync(path.join(cdpRoot, "lcdp-"));
  const chromeEnv = { ...process.env, TMPDIR: cdpRoot };
  const chrome = spawn("chromium", [
    "--headless",
    "--no-sandbox",
    "--disable-gpu",
    "--disable-dev-shm-usage",
    "--remote-debugging-port=0",
    `--user-data-dir=${userDataDir}`,
    baseUrl,
  ], { stdio: ["ignore", "pipe", "pipe"], env: chromeEnv, detached: true });

  let ws = null;
  try {
    const wsUrl = await new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error("chromium DevTools timeout")), 15000);
      let stderrBuf = "";
      chrome.stderr.on("data", (chunk) => {
        stderrBuf += chunk.toString();
        const m = stderrBuf.match(/DevTools listening on (ws:\/\/\S+)/);
        if (m) {
          clearTimeout(timer);
          resolve(m[1]);
        }
      });
      chrome.on("exit", (code) => {
        clearTimeout(timer);
        reject(new Error(`chromium exited early (${code}): ${stderrBuf}`));
      });
    });

    ws = new WebSocket(wsUrl);
    await new Promise((resolve, reject) => {
      ws.onopen = resolve;
      ws.onerror = reject;
    });

    let seq = 0;
    const pending = new Map();
    const consoleErrors = [];
    ws.addEventListener("message", (ev) => {
      const msg = JSON.parse(ev.data);
      if (msg.id && pending.has(msg.id)) {
        const { resolve, reject } = pending.get(msg.id);
        pending.delete(msg.id);
        if (msg.error) reject(new Error(JSON.stringify(msg.error)));
        else resolve(msg.result);
      } else if (msg.method === "Runtime.exceptionThrown") {
        consoleErrors.push(msg.params?.exceptionDetails?.text || "Runtime exception");
      } else if (msg.method === "Runtime.consoleAPICalled" && msg.params?.type === "error") {
        consoleErrors.push(JSON.stringify(msg.params.args));
      }
    });

    function cdp(method, params = {}, sessionId = undefined) {
      const id = ++seq;
      return new Promise((resolve, reject) => {
        pending.set(id, { resolve, reject });
        const payload = sessionId ? { id, method, params, sessionId } : { id, method, params };
        ws.send(JSON.stringify(payload));
      });
    }

    const { targetInfos } = await cdp("Target.getTargets");
    const pageTarget = targetInfos.find((t) => t.type === "page");
    if (!pageTarget) throw new Error("No page target found");
    const { sessionId } = await cdp("Target.attachToTarget", { targetId: pageTarget.targetId, flatten: true });
    await cdp("Page.enable", {}, sessionId);
    await cdp("Runtime.enable", {}, sessionId);

    // Wait for the initial page load & DOM render (under parallel load Chromium may still be parsing/executing).
    const deadline = Date.now() + 10000;
    while (Date.now() < deadline) {
      const readyRes = await cdp("Runtime.evaluate", {
        expression: `Boolean(window.__setView && (document.querySelector("main.content")?.innerText || "").trim().length > 0)`,
        returnByValue: true,
      }, sessionId);
      if (readyRes?.result?.value) break;
      await new Promise((r) => setTimeout(r, 50));
    }

    const viewports = [
      { name: "desktop", width: 1280, height: 800 },
      { name: "mobile", width: 390, height: 844 },
    ];
    const views = [
      { name: "today", fn: "window.__setView && window.__setView('today')" },
      { name: "needs-you", fn: "window.__setView && window.__setView('needs-you')" },
      { name: "goals", fn: "window.__setView && window.__setView('goals')" },
      { name: "initiatives", fn: "window.__setView && window.__setView('initiatives')" },
      { name: "queue", fn: "window.__setView && window.__setView('queue')" },
      { name: "decisions", fn: "window.__setView && window.__setView('decisions')" },
      { name: "graveyard", fn: "window.__setView && window.__setView('graveyard')" },
      { name: "providers", fn: "window.__setView && window.__setView('providers')" },
      { name: "under-hood", fn: "window.__setView && window.__setView('under-hood')" },
      { name: "decision-drawer", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('decision'))" },
      { name: "incident-drawer", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('incident'))" },
      { name: "kpi-cost-drawer", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('kpi-cost'))" },
      { name: "work-unit-drawer", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('work-unit'))" },
      { name: "holds-away", fn: "window.__setView && window.__setView('today')" },
      { name: "submit-work-modal", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('submit-work'))" },
      { name: "steward-reports-drawer", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('steward-reports'))" },
      { name: "confirmation-prompt", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('confirmation-prompt'))" },
      { name: "backlog-dag", fn: "window.__setView && (window.__setView('today'), window.__openDrawer('backlog-dag'))" },
      { name: "causality-graph", fn: "window.__setView && window.__setView('causality-graph')" },
      { name: "causality-force", fn: "window.__setView && window.__setView('causality-force')" },
      { name: "causality-map-rel", fn: "window.__setView && window.__setView('causality-map-rel')" },
      { name: "queue-confirm", fn: "window.__setView && (window.__setView('queue'), window.__openDrawer('queue-confirm'))" },
    ];

    const failures = [];
    let shotsTaken = 0;

    for (const vp of viewports) {
      await cdp("Emulation.setDeviceMetricsOverride", {
        width: vp.width,
        height: vp.height,
        deviceScaleFactor: 1,
        mobile: vp.width < 600,
      }, sessionId);

      for (const v of views) {
        await cdp("Runtime.evaluate", { expression: v.fn, returnByValue: true }, sessionId);
        await new Promise((r) => setTimeout(r, 40));

        const evalRes = await cdp("Runtime.evaluate", {
          expression: `(() => {
            const overflow = document.documentElement.scrollWidth > window.innerWidth;
            const mainText = (document.querySelector("main.content")?.innerText || "").trim().length;
            const clipped = [];
            for (const el of document.querySelectorAll("button, input, select, a")) {
              if (el.closest(".canvas-scroll")) continue;
              const r = el.getBoundingClientRect();
              if (r.width === 0 && r.height === 0) continue;
              if (r.right > window.innerWidth + 1 || r.left < -1) {
                clipped.push({ tag: el.tagName, text: (el.innerText || el.getAttribute("aria-label") || "").slice(0, 40), left: r.left, right: r.right });
              }
            }
            const overlaps = [];
            for (const group of document.querySelectorAll(".panel-head, .filters, .pager, .confirm-row, .ae-confirm-actions, .dag-chips, .causality-mode-toggle, .controls-row, .segmented")) {
              const kids = [...group.querySelectorAll("button, input, select")].map(el => ({ el, r: el.getBoundingClientRect() })).filter(k => k.r.width > 0 && k.r.height > 0);
              for (let i = 0; i < kids.length; i++) {
                for (let j = i + 1; j < kids.length; j++) {
                  const a = kids[i].r, b = kids[j].r;
                  if (a.left < b.right - 1 && a.right > b.left + 1 && a.top < b.bottom - 1 && a.bottom > b.top + 1) {
                    overlaps.push({ a: kids[i].el.innerText.slice(0, 20), b: kids[j].el.innerText.slice(0, 20) });
                  }
                }
              }
            }
            return { overflow, scrollWidth: document.documentElement.scrollWidth, innerWidth: window.innerWidth, mainText, clipped, overlaps };
          })()`,
          returnByValue: true,
        }, sessionId);

        const metrics = evalRes.result.value;
        if (metrics.overflow) {
          failures.push(`${vp.name}/${v.name}: horizontal overflow (${metrics.scrollWidth} > ${metrics.innerWidth})`);
        }
        if (metrics.mainText === 0) {
          failures.push(`${vp.name}/${v.name}: empty main content`);
        }
        if (metrics.clipped.length > 0) {
          failures.push(`${vp.name}/${v.name}: clipped controls ${JSON.stringify(metrics.clipped)}`);
        }
        if (metrics.overlaps.length > 0) {
          failures.push(`${vp.name}/${v.name}: overlapping controls ${JSON.stringify(metrics.overlaps)}`);
        }

        if (outDir) {
          const { data } = await cdp("Page.captureScreenshot", { format: "png" }, sessionId);
          const shotPath = path.join(outDir, `${vp.name}-${v.name}.png`);
          fs.writeFileSync(shotPath, Buffer.from(data, "base64"));
          shotsTaken++;
        }
      }
    }

    if (consoleErrors.length > 0) {
      failures.push(`console/runtime errors: ${consoleErrors.join("; ")}`);
    }
    return { failures, shotsTaken };
  } finally {
    if (ws && ws.readyState === WebSocket.OPEN) ws.close();
    if (chrome.exitCode === null && chrome.signalCode === null) {
      await new Promise((resolve) => {
        const t = setTimeout(resolve, 2000);
        chrome.once("exit", () => { clearTimeout(t); resolve(); });
        try { process.kill(-chrome.pid, "SIGKILL"); } catch { chrome.kill("SIGKILL"); }
      });
    } else if (chrome.pid) {
      try { process.kill(-chrome.pid, "SIGKILL"); } catch {}
    }
    fs.rmSync(userDataDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 100 });
  }
}

async function main() {
  const { outDir, checkColors } = parseArgs(process.argv.slice(2));
  if (outDir) fs.mkdirSync(outDir, { recursive: true });

  if (checkColors) {
    const violations = checkMonochromeTokens();
    if (violations.length > 0) {
      console.error("Monochrome token violations in Svelte components:\n" + violations.join("\n"));
      process.exit(1);
    }
  }

  const { server, url, mode } = await startFixtureServer();
  try {
    const { failures, shotsTaken } = await runChromiumChecks(url, outDir);
    if (failures.length > 0) {
      console.error("Fixture layout failures:\n" + failures.join("\n"));
      process.exit(1);
    }
    console.log(JSON.stringify({ ok: true, mode, shotsTaken }));
  } finally {
    server.close();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
