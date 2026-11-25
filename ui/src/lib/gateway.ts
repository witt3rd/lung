// Typed fail-closed client for the local read-only gateway (fleet.v1, register.v1, decisions.v1, providers.v1).
// Exact pico-dollar integers are decoded as strings/bigint; missing measurements stay null, never 0.

export type ViewName = "fleet.v1" | "register.v1" | "decisions.v1" | "decisions-log.v1" | "providers.v1";

export interface ViewEnvelope<V extends ViewName, D> {
  view: V;
  tenant: string | null;
  project: string | null;
  as_of_ms: number | null;
  freshness: string;
  data: D;
}

export interface KeyedRow<R> {
  key: string;
  row: R;
}

export interface PortfolioRow {
  project: string;
  ready: number;
  held: number;
  blocked: number;
  running: number;
  spent_pico: string;
  budget_pico: string | null;
  alerts: number;
}

export interface WorkerRow {
  host: string;
  instance: string;
  item: string;
  phase: string;
  spent_pico: string | null;
  since_seconds: number;
  idle_seconds: number | null;
}

export interface AlertRow {
  kind: string;
  subject: string;
  since: number;
  title: string;
  project: string;
}

export interface QueueRow {
  id: string;
  project: string;
  title: string;
  state: "ready" | "held" | "claimed" | "landed" | "blocked" | "cancelled";
  priority: number;
  class: string;
  holder: string | null;
  deps: string[];
  block_kind: string | null;
  at: number;
  spent_pico: string | null;
  wall_seconds: number | null;
  landed_sha: string | null;
}

export interface FleetData {
  tenant: string;
  sections: {
    portfolio: KeyedRow<PortfolioRow>[];
    workers: KeyedRow<WorkerRow>[];
    alerts: KeyedRow<AlertRow>[];
    queue: KeyedRow<QueueRow>[];
  };
}

export interface GoalRow {
  slug: string;
  title: string;
  priority: number;
}

export interface InitiativeRow {
  slug: string;
  goal_slug: string | null;
  title: string;
  status: string;
  next_step: string;
  waits_on: string;
  priority: number;
}

export interface AskRow {
  ask_id: string;
  question: string;
  reason_code: string;
  status: "open" | "answered" | "changed" | "withdrawn";
  priority_rank: number;
}

export interface RegisterData {
  goals: GoalRow[];
  initiatives: InitiativeRow[];
  open_asks: AskRow[];
}

export interface DecisionsData {
  open_asks: AskRow[];
}

export interface DecisionRecord {
  decision_id: string;
  decision_number: number;
  scope_type: string;
  scope_id: string;
  areas: string[];
  title: string;
  status: string;
  decided_at: string | null;
  decided_by: string | null;
  sections: {
    context: string;
    decision: string;
    consequences: string;
    open_questions: string;
    alternatives_considered: string;
  };
  design_doc_refs: string[];
}

export interface DecisionsLogData {
  decisions: DecisionRecord[];
}

export interface CancelResult {
  ok: boolean;
  id: string;
  queue: string;
}

export interface ProviderEntry {
  ref: string;
  kind: string;
  priority: number;
  allowance_id: string;
  credential: { ref: string; source: string };
}

export interface RouteHop {
  model: string;
  providerRef: string;
  cache: string | null;
}

export interface ProjectProviders {
  project: string;
  project_id: string;
  providers: ProviderEntry[];
  models: Record<string, RouteHop[] | string>;
}

export interface ProvidersData {
  projects: ProjectProviders[];
}

export class GatewayError extends Error {
  readonly status: number;
  readonly code: string;
  constructor(status: number, code: string, message: string) {
    super(message);
    this.status = status;
    this.code = code;
  }
}

const isObj = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v);
const asStr = (v: unknown, f: string): string => {
  if (typeof v !== "string") throw new GatewayError(502, "decode_error", `expected string for ${f}`);
  return v;
};
const asOptStr = (v: unknown, f: string): string | null => (v == null ? null : asStr(v, f));
const asNum = (v: unknown, f: string): number => {
  if (typeof v !== "number" || !Number.isFinite(v)) throw new GatewayError(502, "decode_error", `expected number for ${f}`);
  return v;
};
const asOptNum = (v: unknown, f: string): number | null => (v == null ? null : asNum(v, f));
const asPico = (v: unknown, f: string): string => {
  if (typeof v === "string" && /^\d+$/.test(v)) return v;
  if (typeof v === "number" && Number.isInteger(v) && v >= 0) return String(v);
  throw new GatewayError(502, "decode_error", `expected pico integer for ${f}`);
};
const asOptPico = (v: unknown, f: string): string | null => (v == null ? null : asPico(v, f));
const asArr = (v: unknown, f: string): unknown[] => {
  if (!Array.isArray(v)) throw new GatewayError(502, "decode_error", `expected array for ${f}`);
  return v;
};

function decodeEnvelope<V extends ViewName, D>(raw: unknown, view: V, decodeData: (d: unknown) => D): ViewEnvelope<V, D> {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "envelope must be an object");
  if (raw.view !== view) throw new GatewayError(502, "decode_error", `expected view ${view}, got ${String(raw.view)}`);
  return {
    view,
    tenant: asOptStr(raw.tenant, "tenant"),
    project: asOptStr(raw.project, "project"),
    as_of_ms: asOptNum(raw.as_of_ms, "as_of_ms"),
    freshness: asStr(raw.freshness, "freshness"),
    data: decodeData(raw.data),
  };
}

function decodeSection<R>(raw: unknown, name: string, decodeRow: (r: Record<string, unknown>) => R): KeyedRow<R>[] {
  return asArr(raw, name).map((item, i) => {
    if (!isObj(item) || !isObj(item.row)) throw new GatewayError(502, "decode_error", `${name}[${i}] invalid`);
    return { key: asStr(item.key, `${name}[${i}].key`), row: decodeRow(item.row) };
  });
}

function decodeFleetData(raw: unknown): FleetData {
  if (!isObj(raw) || !isObj(raw.sections)) throw new GatewayError(502, "decode_error", "fleet.v1 missing sections");
  const s = raw.sections;
  return {
    tenant: asStr(raw.tenant, "data.tenant"),
    sections: {
      portfolio: decodeSection(s.portfolio, "portfolio", (r) => ({
        project: asStr(r.project, "project"),
        ready: asNum(r.ready, "ready"),
        held: asNum(r.held, "held"),
        blocked: asNum(r.blocked, "blocked"),
        running: asNum(r.running, "running"),
        spent_pico: asPico(r.spent_pico, "spent_pico"),
        budget_pico: asOptPico(r.budget_pico, "budget_pico"),
        alerts: asNum(r.alerts, "alerts"),
      })),
      workers: decodeSection(s.workers, "workers", (r) => ({
        host: asStr(r.host, "host"),
        instance: asStr(r.instance, "instance"),
        item: asStr(r.item, "item"),
        phase: asStr(r.phase, "phase"),
        spent_pico: asOptPico(r.spent_pico, "spent_pico"),
        since_seconds: asNum(r.since_seconds, "since_seconds"),
        idle_seconds: asOptNum(r.idle_seconds, "idle_seconds"),
      })),
      alerts: decodeSection(s.alerts, "alerts", (r) => ({
        kind: asStr(r.kind, "kind"),
        subject: asStr(r.subject, "subject"),
        since: asNum(r.since, "since"),
        title: asStr(r.title, "title"),
        project: asStr(r.project, "project"),
      })),
      queue: decodeSection(s.queue, "queue", (r) => ({
        id: asStr(r.id, "id"),
        project: asStr(r.project, "project"),
        title: asStr(r.title, "title"),
        state: asStr(r.state, "state") as QueueRow["state"],
        priority: asNum(r.priority, "priority"),
        class: asStr(r.class, "class"),
        holder: asOptStr(r.holder, "holder"),
        deps: asArr(r.deps, "deps").map((d, idx) => asStr(d, `deps[${idx}]`)),
        block_kind: asOptStr(r.block_kind, "block_kind"),
        at: asNum(r.at, "at"),
        spent_pico: asOptPico(r.spent_pico, "spent_pico"),
        wall_seconds: asOptNum(r.wall_seconds, "wall_seconds"),
        landed_sha: asOptStr(r.landed_sha, "landed_sha"),
      })),
    },
  };
}

const decodeGoal = (r: unknown): GoalRow => {
  if (!isObj(r)) throw new GatewayError(502, "decode_error", "goal must be object");
  return { slug: asStr(r.slug, "slug"), title: asStr(r.title, "title"), priority: asNum(r.priority, "priority") };
};
const decodeInitiative = (r: unknown): InitiativeRow => {
  if (!isObj(r)) throw new GatewayError(502, "decode_error", "initiative must be object");
  return {
    slug: asStr(r.slug, "slug"),
    goal_slug: asOptStr(r.goal_slug, "goal_slug"),
    title: asStr(r.title, "title"),
    status: asStr(r.status, "status"),
    next_step: asStr(r.next_step, "next_step"),
    waits_on: asStr(r.waits_on, "waits_on"),
    priority: asNum(r.priority, "priority"),
  };
};
const decodeAsk = (r: unknown): AskRow => {
  if (!isObj(r)) throw new GatewayError(502, "decode_error", "ask must be object");
  return {
    ask_id: asStr(r.ask_id, "ask_id"),
    question: asStr(r.question, "question"),
    reason_code: asStr(r.reason_code, "reason_code"),
    status: asStr(r.status, "status") as AskRow["status"],
    priority_rank: asNum(r.priority_rank, "priority_rank"),
  };
};

function decodeRegisterData(raw: unknown): RegisterData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "register.v1 data must be object");
  return {
    goals: asArr(raw.goals, "goals").map(decodeGoal),
    initiatives: asArr(raw.initiatives, "initiatives").map(decodeInitiative),
    open_asks: asArr(raw.open_asks, "open_asks").map(decodeAsk),
  };
}

function decodeDecisionsData(raw: unknown): DecisionsData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "decisions.v1 data must be object");
  return { open_asks: asArr(raw.open_asks, "open_asks").map(decodeAsk) };
}

function decodeDecisionRecord(r: unknown): DecisionRecord {
  if (!isObj(r) || !isObj(r.sections)) throw new GatewayError(502, "decode_error", "decision must be object");
  return {
    decision_id: asStr(r.decision_id, "decision_id"),
    decision_number: asNum(r.decision_number, "decision_number"),
    scope_type: asStr(r.scope_type, "scope_type"),
    scope_id: asStr(r.scope_id, "scope_id"),
    areas: asArr(r.areas, "areas").map((a, i) => asStr(a, `areas[${i}]`)),
    title: asStr(r.title, "title"),
    status: asStr(r.status, "status"),
    decided_at: asOptStr(r.decided_at, "decided_at"),
    decided_by: asOptStr(r.decided_by, "decided_by"),
    sections: {
      context: asStr(r.sections.context, "sections.context"),
      decision: asStr(r.sections.decision, "sections.decision"),
      consequences: asStr(r.sections.consequences, "sections.consequences"),
      open_questions: asStr(r.sections.open_questions, "sections.open_questions"),
      alternatives_considered: asStr(r.sections.alternatives_considered, "sections.alternatives_considered"),
    },
    design_doc_refs: asArr(r.design_doc_refs, "design_doc_refs").map((d, i) => asStr(d, `design_doc_refs[${i}]`)),
  };
}

function decodeDecisionsLogData(raw: unknown): DecisionsLogData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "decisions-log.v1 data must be object");
  return { decisions: asArr(raw.decisions, "decisions").map(decodeDecisionRecord) };
}

function decodeProvidersData(raw: unknown): ProvidersData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "providers.v1 data must be object");
  const projects = asArr(raw.projects, "projects").map((p) => {
    if (!isObj(p) || !isObj(p.models)) throw new GatewayError(502, "decode_error", "project entry invalid");
    const providers = asArr(p.providers, "providers").map((pr) => {
      if (!isObj(pr) || !isObj(pr.credential)) throw new GatewayError(502, "decode_error", "provider entry invalid");
      return {
        ref: asStr(pr.ref, "ref"),
        kind: asStr(pr.kind, "kind"),
        priority: asNum(pr.priority, "priority"),
        allowance_id: asStr(pr.allowance_id, "allowance_id"),
        credential: { ref: asStr(pr.credential.ref, "credential.ref"), source: asStr(pr.credential.source, "credential.source") },
      };
    });
    return {
      project: asStr(p.project, "project"),
      project_id: asStr(p.project_id, "project_id"),
      providers,
      models: p.models as Record<string, RouteHop[] | string>,
    };
  });
  return { projects };
}

/** Exact integer formatting from pico-dollars (1 USD = 10^12 pico-dollars), never via float. */
export function formatPicoUsd(pico: string | null): string {
  if (pico === null) return "—";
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

export function sumPico(values: readonly string[]): string {
  let total = 0n;
  for (const s of values) total += BigInt(s);
  return total.toString();
}

export function formatDuration(seconds: number | null): string {
  if (seconds === null) return "—";
  if (seconds < 60) return `${seconds}s`;
  if (seconds < 3600) return `${Math.floor(seconds / 60)}m ${seconds % 60}s`;
  const h = Math.floor(seconds / 3600);
  const m = Math.floor((seconds % 3600) / 60);
  return `${h}h ${m}m`;
}

export class GatewayClient {
  private readonly baseUrl: string;
  constructor(baseUrl = "") {
    this.baseUrl = baseUrl.replace(/\/+$/, "");
  }

  private async fetchView<V extends ViewName, D>(view: V, decodeData: (d: unknown) => D, params?: { tenant?: string; project?: string }): Promise<ViewEnvelope<V, D>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/${view}${suffix}`, { headers: { Accept: "application/json" } });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, view, decodeData);
  }

  fleet(params?: { tenant?: string; project?: string }) {
    return this.fetchView("fleet.v1", decodeFleetData, params);
  }
  register(params?: { tenant?: string; project?: string }) {
    return this.fetchView("register.v1", decodeRegisterData, params);
  }
  decisions(params?: { tenant?: string; project?: string }) {
    return this.fetchView("decisions.v1", decodeDecisionsData, params);
  }
  decisionsLog(params?: { tenant?: string; project?: string }) {
    return this.fetchView("decisions-log.v1", decodeDecisionsLogData, params);
  }
  providers(params?: { tenant?: string; project?: string }) {
    return this.fetchView("providers.v1", decodeProvidersData, params);
  }

  private async postCommand(path: string, payload: unknown): Promise<unknown> {
    const res = await fetch(`${this.baseUrl}${path}`, {
      method: "POST",
      headers: { "Content-Type": "application/json", Accept: "application/json" },
      body: JSON.stringify(payload),
    });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return body;
  }

  async cancelItem(id: string, queue = "pool"): Promise<CancelResult> {
    const raw = await this.postCommand("/v1/commands/cancel", { id, queue });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "cancel response must be object");
    return {
      ok: Boolean(raw.ok),
      id: asStr(raw.id, "id"),
      queue: asStr(raw.queue, "queue"),
    };
  }

  async importProviders(doc: unknown): Promise<ViewEnvelope<"providers.v1", ProvidersData>> {
    const raw = await this.postCommand("/v1/commands/providers-import", doc);
    return decodeEnvelope(raw, "providers.v1", decodeProvidersData);
  }
}
