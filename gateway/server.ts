import { AsyncLocalStorage } from "node:async_hooks";
import { chatImages, generateChatTitle, runChatTurn, type ChatRuntimeEvent } from "../ui/src/lib/server/chat-runtime.ts";
import { bindDomainQuery, handleLungGateway, type EdgeGatewayConfig } from "../ui/src/lib/server/edge-gateway.ts";
import crypto from "node:crypto";
import http from "node:http";
import { execFile, spawn } from "node:child_process";
import { createWriteStream } from "node:fs";
import { access, mkdir, mkdtemp, readdir, readFile, rm, stat, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { isDeepStrictEqual, promisify } from "node:util";

const execFileAsync = promisify(execFile);

export interface GatewayConfig {
  host: string;
  port: number;
  lungHome: string;
  lungQueueBin: string;
  lungAgentBin: string;
  sshBin: string;
  chatSessionsDir: string;
  chatWorkdir: string;
  defaultTenant: string;
  allowedOriginPrefix: string;
  supabaseUrl: string;
  supabaseAnonKey: string;
  supabaseJwtSecret: string;
  domainViewProviders: Record<string, string>;
}

const DOMAIN_VIEW_NAME_RE = /^domain\.([a-z0-9][a-z0-9_-]{0,62})\.([a-z0-9][a-z0-9_-]{0,62})\.v([1-9][0-9]*)$/;

function parseDomainViewProviders(raw: string | undefined): Record<string, string> {
  const trimmed = (raw ?? "").trim();
  if (!trimmed) return {};
  const parsed: unknown = JSON.parse(trimmed);
  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
    throw new Error("LUNG_DOMAIN_VIEWS must be a JSON object");
  }
  const out: Record<string, string> = {};
  for (const [k, v] of Object.entries(parsed)) {
    if (!DOMAIN_VIEW_NAME_RE.test(k)) {
      throw new Error(`LUNG_DOMAIN_VIEWS invalid view name: ${k}`);
    }
    if (typeof v !== "string" || !v.trim()) {
      throw new Error(`LUNG_DOMAIN_VIEWS invalid provider URL for ${k}`);
    }
    const u = new URL(v.trim());
    if (u.protocol !== "http:" && u.protocol !== "https:") {
      throw new Error(`LUNG_DOMAIN_VIEWS unsupported URL scheme for ${k}`);
    }
    out[k] = u.toString().replace(/\/+$/, "");
  }
  return out;
}

export function configFromEnv(argv: string[] = process.argv.slice(2)): GatewayConfig {
  let port = Number(process.env.LUNG_GATEWAY_PORT ?? "8787");
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--port" && argv[i + 1]) {
      port = Number(argv[i + 1]);
      i++;
    }
  }
  const lungHome = process.env.LUNG_HOME ?? path.join(os.homedir(), ".lung");
  return {
    host: process.env.LUNG_GATEWAY_HOST ?? "127.0.0.1",
    port: Number.isFinite(port) && port >= 0 ? port : 8787,
    lungHome,
    lungQueueBin: process.env.LUNG_QUEUE_BIN ?? ".lake/build/bin/lung-queue",
    lungAgentBin: process.env.LUNG_AGENT_BIN ?? ".lake/build/bin/lung-agent",
    sshBin: process.env.LUNG_SSH_BIN ?? "ssh",
    chatSessionsDir: process.env.LUNG_CHAT_SESSIONS_DIR ?? path.join(lungHome, "chat-sessions"),
    chatWorkdir: process.env.LUNG_CHAT_WORKDIR ?? process.cwd(),
    defaultTenant: process.env.LUNG_GATEWAY_TENANT ?? "default",
    allowedOriginPrefix: process.env.LUNG_GATEWAY_CORS_ORIGIN ?? "http://localhost",
    supabaseUrl: (process.env.LUNG_SUPABASE_URL ?? process.env.SUPABASE_URL ?? "").trim().replace(/\/+$/, ""),
    supabaseAnonKey: (process.env.LUNG_SUPABASE_ANON_KEY ?? process.env.SUPABASE_ANON_KEY ?? "").trim(),
    supabaseJwtSecret: (process.env.LUNG_SUPABASE_JWT_SECRET ?? process.env.SUPABASE_JWT_SECRET ?? "").trim(),
    domainViewProviders: parseDomainViewProviders(process.env.LUNG_DOMAIN_VIEWS),
  };
}

interface CmdResult {
  ok: boolean;
  code: number;
  json?: unknown;
  error?: string;
}

const READ_CACHE_TTL_MS = 5000;
const CONFIRMATION_TTL_MS = 15 * 60 * 1000; // Bounds stale authorization replay window

interface ReadCacheEntry {
  expiresAt: number;
  result: CmdResult;
}

interface PendingConfirmation {
  confirmation_id: string;
  nonce: string;
  token: string;
  command_kind: string;
  summary: string;
  actor_id: string | null;
  required_role: string;
  idempotency_key: string | null;
  status: "pending" | "approved" | "rejected" | "consumed";
  created_at_ms: number;
  expires_at_ms: number;
  execute: () => Promise<{ status: number; body: Record<string, unknown> }>;
}

const CHARTER_ASK_REASON_CODES = new Set([
  "propose_goal_change",
  "proposeGoalChange",
  "goal_change",
  "charter_edit",
  "edit_charter",
  "charter",
  "budget_change",
  "budget_missing",
  "edit_decisions",
  "protected_rule",
]);

async function runLungQueue(bin: string, args: string[], parseJson = true, input?: string): Promise<CmdResult> {
  try {
    const run = execFileAsync(bin, args, { maxBuffer: 16 * 1024 * 1024 });
    if (input !== undefined) {
      const stdin = run.child.stdin!;
      stdin.on("error", () => run.child.kill());
      stdin.end(input);
    }
    const { stdout } = await run;
    return { ok: true, code: 0, json: parseJson ? JSON.parse(stdout) : stdout };
  } catch (err: unknown) {
    const e = err as { code?: number | string; stderr?: string; message?: string };
    const exitCode = typeof e.code === "number" ? e.code : 1;
    const msg = (e.stderr && e.stderr.trim()) || e.message || "lung-queue failed";
    return { ok: false, code: exitCode, error: msg };
  }
}

interface RlsActorContext {
  principalId: string;
  tenantId: string;
  role: string;
  scopeIdsCsv: string;
}

const rlsActorStorage = new AsyncLocalStorage<RlsActorContext>();

const UUID_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const ROLE_RANK: Record<string, number> = { viewer: 0, operator: 1, admin: 2, owner: 3 };
const VALID_ROLES = new Set(["viewer", "operator", "admin", "owner"]);
const VALID_KINDS = new Set(["human", "agent", "service"]);
const VALID_STATUSES = new Set(["invited", "active", "suspended", "revoked"]);

function rlsPrefixSql(actor: RlsActorContext): string {
  const safePrincipal = UUID_RE.test(actor.principalId) ? actor.principalId : "";
  const safeTenant = UUID_RE.test(actor.tenantId) ? actor.tenantId : "";
  const safeRole = VALID_ROLES.has(actor.role) ? actor.role : "viewer";
  const safeScopes = actor.scopeIdsCsv
    .split(",")
    .map((s) => s.trim())
    .filter((s) => UUID_RE.test(s))
    .join(",");
  return [
    "BEGIN;",
    `SELECT set_config('app.principal_id', '${safePrincipal}', true);`,
    `SELECT set_config('app.tenant_id', '${safeTenant}', true);`,
    `SELECT set_config('app.actor_role', '${safeRole}', true);`,
    `SELECT set_config('app.scope_ids', '${safeScopes}', true);`,
  ].join("\n");
}

function wrapSqlWithRls(sql: string): string {
  const actor = rlsActorStorage.getStore();
  if (!actor) return sql;
  const trimmed = sql.trim().replace(/;+$/, "");
  return `${rlsPrefixSql(actor)}\n${trimmed};\nCOMMIT;`;
}

async function runPsql(sql: string, vars: Array<[string, string]>, skipRlsWrap = false): Promise<CmdResult> {
  const rawBin = (process.env.LUNG_POOL_PSQL || "psql").trim();
  const parts = rawBin.split(/\s+/).filter(Boolean);
  const cmd = parts[0] || "psql";
  const args = [
    ...parts.slice(1),
    "-X",
    "-qtA",
    "-v",
    "ON_ERROR_STOP=1",
    ...vars.flatMap(([k, v]) => ["-v", `${k}=${v}`]),
  ];
  return new Promise((resolve) => {
    const child = execFile(cmd, args, { maxBuffer: 16 * 1024 * 1024 }, (err, stdout, stderr) => {
      if (err) {
        const e = err as { code?: number | string; message?: string };
        const rawCode = typeof e.code === "number" ? e.code : 1;
        const mappedCode = rawCode === 2 ? 3 : 2;
        const msg = (stderr && stderr.trim()) || e.message || "psql failed";
        resolve({ ok: false, code: mappedCode, error: msg });
        return;
      }
      const trimmed = stdout.trim();
      if (!trimmed) {
        resolve({ ok: true, code: 0, json: null });
        return;
      }
      const lines = trimmed.split(/\r?\n/).map((l) => l.trim()).filter(Boolean);
      const candidate = lines.length > 1 && !skipRlsWrap && rlsActorStorage.getStore() ? lines[lines.length - 1] : trimmed;
      try {
        resolve({ ok: true, code: 0, json: JSON.parse(candidate) });
      } catch {
        resolve({ ok: false, code: 2, error: "invalid JSON from store" });
      }
    });
    const finalSql = skipRlsWrap ? sql : wrapSqlWithRls(sql);
    child.stdin?.end(`${finalSql}\n`);
  });
}

function isNonEmptyParam(v: unknown): v is string {
  return typeof v === "string" && v.trim().length > 0 && !/[\r\n\0]/.test(v);
}

function corsHeaders(req: http.IncomingMessage, cfg: GatewayConfig): Record<string, string> {
  const origin = req.headers.origin ?? "";
  const isLocalOrigin =
    origin.startsWith("http://localhost:") ||
    origin === "http://localhost" ||
    origin.startsWith("http://127.0.0.1:") ||
    origin === "http://127.0.0.1" ||
    origin.startsWith(cfg.allowedOriginPrefix);
  return {
    "Access-Control-Allow-Origin": isLocalOrigin ? origin : cfg.allowedOriginPrefix,
    "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
    "Access-Control-Allow-Headers": "Content-Type, Authorization",
    "Vary": "Origin",
    "Content-Type": "application/json; charset=utf-8",
  };
}

function sendJson(res: http.ServerResponse, status: number, headers: Record<string, string>, body: unknown): void {
  res.writeHead(status, headers);
  res.end(JSON.stringify(body));
}

function failClosed(res: http.ServerResponse, headers: Record<string, string>, view: string, r: CmdResult): void {
  const status = r.code === 2 ? 400 : r.code === 10 ? 409 : 503;
  const error = r.code === 2 ? "bad_request" : r.code === 10 ? "not_applied" : "store_unreachable";
  sendJson(res, status, headers, {
    error,
    view,
    exit_code: r.code,
    detail: r.error ?? "unavailable",
  });
}

async function readJsonBody(req: http.IncomingMessage): Promise<unknown> {
  const chunks: Buffer[] = [];
  for await (const chunk of req) {
    chunks.push(typeof chunk === "string" ? Buffer.from(chunk) : chunk);
  }
  const raw = Buffer.concat(chunks).toString("utf8");
  return JSON.parse(raw);
}

interface PaginationParams {
  limit: number;
  offset: number;
  status: string;
  q: string;
}

function parsePagination(params: URLSearchParams): { ok: true; value: PaginationParams } | { ok: false; detail: string } {
  const rawLimit = params.get("limit");
  const rawOffset = params.get("offset");
  let limit = 20;
  let offset = 0;
  if (rawLimit !== null && rawLimit !== "") {
    if (!/^\d+$/.test(rawLimit)) return { ok: false, detail: "limit must be a non-negative integer" };
    limit = Number(rawLimit);
    if (!Number.isSafeInteger(limit)) return { ok: false, detail: "limit out of range" };
  }
  if (rawOffset !== null && rawOffset !== "") {
    if (!/^\d+$/.test(rawOffset)) return { ok: false, detail: "offset must be a non-negative integer" };
    offset = Number(rawOffset);
    if (!Number.isSafeInteger(offset)) return { ok: false, detail: "offset out of range" };
  }
  const status = (params.get("status") ?? "").trim().toLowerCase();
  const q = (params.get("q") ?? "").trim().toLowerCase();
  return { ok: true, value: { limit, offset, status, q } };
}

interface BlockDigestCursor {
  at_us: number;
  msg_id: number;
}

function parseCursorParam(
  raw: string | null,
): { ok: true; hasCursor: boolean; value: BlockDigestCursor } | { ok: false; detail: string } {
  if (raw === null) return { ok: true, hasCursor: false, value: { at_us: 0, msg_id: 0 } };
  const trimmed = raw.trim();
  if (!trimmed) return { ok: true, hasCursor: false, value: { at_us: 0, msg_id: 0 } };
  const m = trimmed.match(/^(\d+)(?:[:,\s]+)(\d+)$/);
  if (!m) {
    return { ok: false, detail: "cursor must be <at_us>:<msg_id>" };
  }
  const atUs = Number(m[1]);
  const msgId = Number(m[2]);
  if (!Number.isSafeInteger(atUs) || !Number.isSafeInteger(msgId)) {
    return { ok: false, detail: "cursor out of range" };
  }
  return { ok: true, hasCursor: true, value: { at_us: atUs, msg_id: msgId } };
}

function ltCursor(a: BlockDigestCursor, b: BlockDigestCursor): boolean {
  return a.at_us < b.at_us || (a.at_us === b.at_us && a.msg_id < b.msg_id);
}

function maxCursor(a: BlockDigestCursor, b: BlockDigestCursor): BlockDigestCursor {
  return ltCursor(a, b) ? b : a;
}

function computeBlockDigest(rawOutcomes: unknown[], cursor: BlockDigestCursor) {
  let blocked = 0;
  let landed = 0;
  let other = 0;
  let skipped = 0;
  let nextCursor: BlockDigestCursor = { at_us: cursor.at_us, msg_id: cursor.msg_id };
  const byKindMap = new Map<string, number>();

  for (const entry of rawOutcomes) {
    if (typeof entry !== "object" || entry === null || Array.isArray(entry)) {
      skipped++;
      continue;
    }
    const o = entry as Record<string, unknown>;
    const msgId = typeof o.msg_id === "number" && Number.isInteger(o.msg_id) && o.msg_id >= 0 ? o.msg_id : null;
    const atUs = typeof o.at_us === "number" && Number.isInteger(o.at_us) && o.at_us >= 0 ? o.at_us : null;
    const id = typeof o.id === "string" ? o.id : null;
    const outcome = typeof o.outcome === "string" ? o.outcome : null;
    if (msgId === null || atUs === null || id === null || outcome === null) {
      skipped++;
      continue;
    }
    const rowCur: BlockDigestCursor = { at_us: atUs, msg_id: msgId };
    nextCursor = maxCursor(nextCursor, rowCur);
    if (!ltCursor(cursor, rowCur)) continue;
    if (outcome === "blocked") {
      blocked++;
      const kd = typeof o.kind === "string" && o.kind ? o.kind : "blocked";
      byKindMap.set(kd, (byKindMap.get(kd) ?? 0) + 1);
    } else if (outcome === "landed") {
      landed++;
    } else {
      other++;
    }
  }

  const byKind = Array.from(byKindMap.entries())
    .map(([kind, count]) => ({ kind, count }))
    .sort((a, b) => (b.count - a.count) || (a.kind < b.kind ? -1 : a.kind > b.kind ? 1 : 0));

  return {
    blocked,
    landed,
    other,
    skipped,
    cursor: nextCursor,
    next_cursor: `${nextCursor.at_us}:${nextCursor.msg_id}`,
    by_kind: byKind,
  };
}


function asBigIntPico(v: unknown): bigint {
  if (typeof v === "string" && /^\d+$/.test(v)) return BigInt(v);
  if (typeof v === "number" && Number.isInteger(v) && v >= 0) return BigInt(v);
  return 0n;
}

function formatPicoUsd(v: bigint): string {
  const whole = v / 1_000_000_000_000n;
  const rem = v % 1_000_000_000_000n;
  const cents = rem / 10_000_000_000n;
  const sub = (rem / 100_000_000n) % 100n;
  if (whole === 0n && cents === 0n && v > 0n) {
    return `$0.00${String(sub).padStart(2, "0")}`;
  }
  return `$${whole}.${String(cents).padStart(2, "0")}`;
}

interface WindowParams {
  windowStartS: number;
  windowEndS: number;
  windowLenS: number;
  hasExplicitStart: boolean;
}

function parseWindowParams(
  params: URLSearchParams,
  nowMs: number,
): { ok: true; value: WindowParams } | { ok: false; detail: string } {
  const rawWindowStart = params.get("window_start_s");
  const rawWindowLen = params.get("window_len_s");
  let windowLenS = 86400;
  if (rawWindowLen !== null && rawWindowLen.trim() !== "") {
    const s = rawWindowLen.trim();
    if (!/^[0-9]+$/.test(s)) {
      return { ok: false, detail: "window_len_s must be a positive integer" };
    }
    const n = Number(s);
    if (!Number.isSafeInteger(n) || n <= 0) {
      return { ok: false, detail: "window_len_s must be a positive integer" };
    }
    windowLenS = n;
  }
  const nowS = Math.floor(nowMs / 1000);
  let windowStartS = Math.max(0, nowS - windowLenS);
  const hasExplicitStart = rawWindowStart !== null && rawWindowStart.trim() !== "";
  if (hasExplicitStart) {
    const s = rawWindowStart.trim();
    if (!/^[0-9]+$/.test(s)) {
      return { ok: false, detail: "window_start_s must be a non-negative integer" };
    }
    const n = Number(s);
    if (!Number.isSafeInteger(n)) {
      return { ok: false, detail: "window_start_s out of range" };
    }
    windowStartS = n;
  }
  return {
    ok: true,
    value: {
      windowStartS,
      windowEndS: windowStartS + windowLenS,
      windowLenS,
      hasExplicitStart,
    },
  };
}

function objOf(v: unknown): Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v) ? (v as Record<string, unknown>) : {};
}

function arrOf(v: unknown): unknown[] {
  return Array.isArray(v) ? v : [];
}

const SAFE_IDENT_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/;
const SAFE_STEWARD_RE = /^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$/;

function isSafeIdent(v: unknown): v is string {
  return typeof v === "string" && SAFE_IDENT_RE.test(v) && !v.includes("..");
}

function isSafeStewardIdent(v: unknown): v is string {
  return typeof v === "string" && SAFE_STEWARD_RE.test(v) && !v.includes("..");
}

interface ChatSessionMeta {
  session_id: string;
  steward: string;
  project: string | null;
  title?: string | null;
  created_at_ms: number;
  updated_at_ms: number;
}

interface ChatTraceEvent {
  seq: number;
  turn: number;
  kind: string;
  text?: string | null;
  tokens?: number | null;
  digest?: string | null;
  sha256?: string | null;
  id?: string;
  tool?: string;
  input?: string;
  ok?: boolean;
  output?: string;
  size?: number;
  pointer?: string | null;
  promptTokens?: number;
  cachedTokens?: number;
  outputTokens?: number;
  spentPico?: string | null;
  outcome?: string;
  reason?: string | null;
}

async function fileExists(p: string): Promise<boolean> {
  try {
    await access(p);
    return true;
  } catch {
    return false;
  }
}

async function readChatJsonlEvents(jsonlPath: string, afterSeq: number): Promise<ChatTraceEvent[] | null> {
  if (!(await fileExists(jsonlPath))) return null;
  try {
    const raw = await readFile(jsonlPath, "utf8");
    const out: ChatTraceEvent[] = [];
    for (const line of raw.split("\n")) {
      const t = line.trim();
      if (!t) continue;
      const ev = JSON.parse(t) as ChatTraceEvent;
      if (typeof ev.seq === "number" && ev.seq > afterSeq) out.push(ev);
    }
    return out;
  } catch {
    return null;
  }
}

async function runReadOnlySqlForChat(bin: string, sql: string): Promise<{ ok: boolean; output: string }> {
  const r = await runLungQueue(bin, ["chat-query"], true, JSON.stringify({ sql }));
  if (!r.ok) return { ok: false, output: r.error ?? "db_query failed" };
  const { ok, output } = objOf(r.json);
  if (typeof ok !== "boolean" || typeof output !== "string") return { ok: false, output: "invalid db_query result" };
  return { ok, output };
}

async function readChatEvents(bin: string, journalPath: string, afterSeq: number): Promise<{ ok: true; events: ChatTraceEvent[] } | { ok: false; code: number; error: string }> {
  try {
    const { stdout } = await execFileAsync(bin, ["chat-events", journalPath, "--after", String(afterSeq)], { maxBuffer: 16 * 1024 * 1024 });
    const events: ChatTraceEvent[] = [];
    for (const line of stdout.split("\n")) {
      const trimmed = line.trim();
      if (!trimmed) continue;
      events.push(JSON.parse(trimmed) as ChatTraceEvent);
    }
    return { ok: true, events };
  } catch (err: unknown) {
    const e = err as { code?: number | string; stderr?: string; message?: string };
    const exitCode = typeof e.code === "number" ? e.code : 1;
    const msg = (e.stderr && e.stderr.trim()) || e.message || "lung-agent chat-events failed";
    return { ok: false, code: exitCode, error: msg };
  }
}

function buildStewardOrientMarkdown(steward: string, project: string | null): string {
  const scope = project ? `project \`${project}\`` : "the full portfolio across all projects";
  return [
    `# Steward Disposition: ${steward}`,
    "",
    `- Identity: \`${steward}\``,
    `- Role: interactive project steward for ${scope}`,
    "",
    "## Critical Chat Rules",
    "- You are in a live interactive chat with the operator. ALWAYS respond directly with normal assistant text (your plain message ends the turn automatically — NEVER call `finish` with no assistant reply).",
    "- Keep queries fast and focused: use 1 to 3 targeted `db_query` calls to answer the user's question, then reply immediately. Do not exhaustively explore unrelated tables.",
    "- Core Postgres tables: `pgmq.q_pool` (`msg_id, read_ct, vt, message`), `lung.hold` (`q, msg_id, host`), `lung.scopes` (`scope_id, slug, kind, project_id, slot_cap, status`), `lung.goals` (`goal_id, project_id, slug, title, priority`), `lung.initiatives` (`initiative_id, goal_id, slug, title, status, next_step, waiting_on_kind`), `lung.items` (`item_id, initiative_id, slug, title, status, priority`), `lung.outcome` (`at, msg_id, host, body`), `lung.asks` (`ask_id, question, status`), `lung.incidents` (`incident_id, pattern_key, title, status`), `lung.capacity_pools` (`pool_id, kind, max_slots, enabled, draining`).",
    "- Inspect the repository read-only via `python` only when the question actually needs source code.",
    "",
    "## Conversational Style",
    "- Direct, concise, human-friendly replies grounded in live `db_query` results.",
    "",
  ].join("\n");
}
const SHA256_HEX_RE = /^[0-9a-f]{64}$/;

async function hydrateThinkingEvent(ev: ChatTraceEvent, journalPath: string): Promise<ChatTraceEvent> {
  if (ev.kind !== "thinking") return ev;
  if (typeof ev.text === "string" && ev.text.length > 0) return ev;
  const rawDigest = typeof ev.digest === "string" ? ev.digest : typeof ev.sha256 === "string" ? ev.sha256 : null;
  if (!rawDigest || !SHA256_HEX_RE.test(rawDigest)) return ev;
  const reasoningPath = path.join(`${journalPath}.reasoning`, rawDigest);
  try {
    const text = await readFile(reasoningPath, "utf8");
    return { ...ev, text };
  } catch {
    return ev;
  }
}

function isInternalFinishTool(toolName: unknown): boolean {
  return typeof toolName === "string" && toolName === "finish";
}

function isVisibleChatEvent(ev: ChatTraceEvent, hiddenToolCallIds: Set<string>): boolean {
  if (ev.kind === "notice") return false;
  if (ev.kind === "toolCall" && isInternalFinishTool(ev.tool)) {
    if (typeof ev.id === "string" && ev.id) hiddenToolCallIds.add(ev.id);
    return false;
  }
  if (ev.kind === "toolResult" && typeof ev.id === "string" && hiddenToolCallIds.has(ev.id)) {
    return false;
  }
  return true;
}

async function readSessionMeta(metaPath: string): Promise<ChatSessionMeta | null> {
  try {
    const raw = await readFile(metaPath, "utf8");
    const parsed = JSON.parse(raw) as Partial<ChatSessionMeta>;
    if (!isSafeIdent(parsed.session_id) || !isSafeStewardIdent(parsed.steward)) return null;
    return {
      session_id: parsed.session_id,
      steward: parsed.steward,
      project: typeof parsed.project === "string" ? parsed.project : null,
      title: typeof parsed.title === "string" && parsed.title.trim() ? parsed.title.trim() : null,
      created_at_ms: typeof parsed.created_at_ms === "number" ? parsed.created_at_ms : 0,
      updated_at_ms: typeof parsed.updated_at_ms === "number" ? parsed.updated_at_ms : 0,
    };
  } catch {
    return null;
  }
}

function summarizeChatEvents(events: ChatTraceEvent[]): {
  last_seq: number;
  message_count: number;
  usage: {
    prompt_tokens: number;
    cached_tokens: number;
    output_tokens: number;
    spent_pico: string | null;
    cache_share_millionths: number | null;
  };
} {
  let lastSeq = 0;
  let messageCount = 0;
  let promptTokens = 0;
  let cachedTokens = 0;
  let outputTokens = 0;
  let spentPicoSum = 0n;
  let hasAnyPricedUsage = false;
  for (const ev of events) {
    if (ev.seq > lastSeq) lastSeq = ev.seq;
    if (ev.kind === "user") messageCount++;
    if (ev.kind === "usage") {
      promptTokens += typeof ev.promptTokens === "number" ? ev.promptTokens : 0;
      cachedTokens += typeof ev.cachedTokens === "number" ? ev.cachedTokens : 0;
      outputTokens += typeof ev.outputTokens === "number" ? ev.outputTokens : 0;
      if (typeof ev.spentPico === "string" && /^\d+$/.test(ev.spentPico)) {
        spentPicoSum += BigInt(ev.spentPico);
        hasAnyPricedUsage = true;
      }
    }
  }
  const cacheShareMillionths = promptTokens > 0 ? Math.floor((cachedTokens * 1_000_000) / promptTokens) : null;
  return {
    last_seq: lastSeq,
    message_count: messageCount,
    usage: {
      prompt_tokens: promptTokens,
      cached_tokens: cachedTokens,
      output_tokens: outputTokens,
      spent_pico: hasAnyPricedUsage ? spentPicoSum.toString() : null,
      cache_share_millionths: cacheShareMillionths,
    },
  };
}

function uiChunksOfEvent(ev: ChatTraceEvent): Array<Record<string, unknown>> {
  const turn = ev.turn;
  switch (ev.kind) {
    case "user": {
      const id = `turn:${turn}:user:${ev.seq}`;
      return [
        { type: "start", messageId: id, messageMetadata: { seq: ev.seq, turn, role: "user" } },
        { type: "text-start", id },
        { type: "text-delta", id, delta: ev.text ?? "" },
        { type: "text-end", id },
        { type: "finish", finishReason: "stop" },
      ];
    }
    case "notice":
      return [{ type: "data-notice", data: { seq: ev.seq, turn, text: ev.text ?? "" } }];
    case "thinking": {
      const id = `turn:${turn}:thinking:${ev.seq}`;
      const chunks: Array<Record<string, unknown>> = [{ type: "reasoning-start", id }];
      if (typeof ev.text === "string" && ev.text.length > 0) {
        chunks.push({ type: "reasoning-delta", id, delta: ev.text });
      }
      chunks.push({ type: "reasoning-end", id });
      chunks.push({ type: "data-thinking-tokens", data: { seq: ev.seq, turn, tokens: ev.tokens ?? null } });
      return chunks;
    }
    case "toolCall":
      return [
        { type: "tool-input-start", toolCallId: ev.id ?? "", toolName: ev.tool ?? "" },
        { type: "tool-input-available", toolCallId: ev.id ?? "", toolName: ev.tool ?? "", input: ev.input ?? "" },
      ];
    case "toolResult":
      if (ev.ok) {
        return [{
          type: "tool-output-available",
          toolCallId: ev.id ?? "",
          output: { output: ev.output ?? "", size: ev.size ?? 0, pointer: ev.pointer ?? null },
        }];
      }
      return [{ type: "tool-output-error", toolCallId: ev.id ?? "", errorText: ev.output ?? "" }];
    case "assistant": {
      const id = `turn:${turn}:assistant:${ev.seq}`;
      return [
        { type: "text-start", id },
        { type: "text-delta", id, delta: ev.text ?? "" },
        { type: "text-end", id },
      ];
    }
    case "usage":
      return [{
        type: "data-usage",
        data: {
          seq: ev.seq,
          turn,
          promptTokens: ev.promptTokens ?? 0,
          cachedTokens: ev.cachedTokens ?? 0,
          outputTokens: ev.outputTokens ?? 0,
          spentPico: ev.spentPico ?? null,
        },
      }];
    case "turnEnd":
      return [{
        type: "finish",
        finishReason: ev.outcome ?? "answered",
        messageMetadata: { seq: ev.seq, turn, outcome: ev.outcome ?? "answered", reason: ev.reason ?? null },
      }];
    case "refusal":
      return [
        { type: "data-refusal", data: { seq: ev.seq, turn, reason: ev.reason ?? "" } },
        { type: "error", errorText: ev.reason ?? "" },
      ];
    default:
      return [{ type: `data-${ev.kind}`, data: ev }];
  }
}


interface CaseNarrativeStage {
  stage: string;
  tone: "ready" | "running" | "warn" | "blocked" | "neutral";
  title: string;
  detail: string;
  at: number | null;
}

interface CaseNarrativeMention {
  kind: "initiative" | "incident" | "item" | "commit";
  id: string;
  label: string;
}

interface CaseNarrative {
  headline: string;
  summary: string;
  stages: CaseNarrativeStage[];
  mentions: CaseNarrativeMention[];
}

function shortFirstLine(text: unknown): string {
  if (typeof text !== "string") return "";
  return text.split(/\r?\n/, 1)[0].trim();
}

function finiteDurationS(v: unknown): number | null {
  if (typeof v === "number" && Number.isFinite(v) && v >= 0) return v;
  if (typeof v === "string" && v.trim() !== "") {
    const n = Number(v);
    if (Number.isFinite(n) && n >= 0) return n;
  }
  return null;
}

function formatDurationS(v: unknown): string {
  const n = finiteDurationS(v);
  if (n === null) return "unknown";
  return Number.isInteger(n) ? `${n}s` : `${n.toFixed(1)}s`;
}

function hydrateItemCaseNarrative(raw: Record<string, unknown>): CaseNarrative {
  const it = objOf(raw.item);
  const out = raw.outcome && typeof raw.outcome === "object" && !Array.isArray(raw.outcome)
    ? (raw.outcome as Record<string, unknown>)
    : null;
  const followUp = raw.follow_up && typeof raw.follow_up === "object" && !Array.isArray(raw.follow_up)
    ? (raw.follow_up as Record<string, unknown>)
    : null;
  const lineage = arrOf(raw.lineage).map((entry) => objOf(entry));
  const inc = raw.incident && typeof raw.incident === "object" && !Array.isArray(raw.incident)
    ? (raw.incident as Record<string, unknown>)
    : null;

  const id = String(it.id ?? "");
  const slug = String(it.slug ?? id);
  const title = shortFirstLine(it.title) || slug || id;
  const status = String(it.status ?? "unknown");
  const project = typeof it.project === "string" && it.project ? it.project : null;
  const initSlug = typeof it.initiative_slug === "string" && it.initiative_slug ? it.initiative_slug : null;
  const initTitle = typeof it.initiative_title === "string" && it.initiative_title ? it.initiative_title : null;
  const holder = typeof it.holder === "string" && it.holder ? it.holder : (typeof it.host === "string" && it.host ? it.host : null);
  const leaseAge = typeof it.lease_age_seconds === "number" ? it.lease_age_seconds : null;
  const createdAt = typeof it.enqueued_at === "number" ? it.enqueued_at : null;
  const promptText = typeof it.prompt === "string" && it.prompt.trim()
    ? it.prompt.trim()
    : typeof it.intent === "string" && it.intent.trim()
      ? it.intent.trim()
      : "";

  const stages: CaseNarrativeStage[] = [];
  const mentions: CaseNarrativeMention[] = [];
  const bullets: string[] = [];

  const scopeBits: string[] = [];
  if (project) scopeBits.push(`project \`${project}\``);
  if (initSlug) {
    scopeBits.push(`initiative \`${initSlug}\`${initTitle ? ` (${initTitle})` : ""}`);
    mentions.push({ kind: "initiative", id: initSlug, label: initTitle ? `${initSlug}: ${initTitle}` : initSlug });
  }
  const scopeText = scopeBits.length > 0 ? ` in ${scopeBits.join(" / ")}` : "";
  bullets.push(`**Case:** \`${slug}\` (${status})${scopeText} — ${title}`);

  stages.push({
    stage: "Queued",
    tone: "neutral",
    title,
    detail: promptText ? shortFirstLine(promptText) : `Item ${slug}${scopeText}`,
    at: createdAt,
  });

  if (status === "claimed" && holder) {
    const ageLabel = leaseAge !== null ? ` (${leaseAge}s elapsed)` : "";
    bullets.push(`**In Flight:** Claimed by worker on \`${holder}\`${ageLabel}.`);
    stages.push({
      stage: "Running",
      tone: "running",
      title: `Active on ${holder}`,
      detail: leaseAge !== null ? `Lease held for ${leaseAge}s` : "Worker lease active",
      at: null,
    });
  }

  if (out) {
    const outKind = typeof out.kind === "string" && out.kind ? out.kind : String(out.outcome ?? "unknown");
    const outHost = typeof out.host === "string" && out.host ? out.host : "unknown";
    const outWhat = typeof out.what === "string" && out.what ? out.what : "";
    const outAt = typeof out.at === "number" ? out.at : null;
    const spentExact = typeof out.spent_exact === "boolean" ? out.spent_exact : null;
    const spent = out.spent_pico !== null && out.spent_pico !== undefined ? formatPicoUsd(asBigIntPico(out.spent_pico)) : null;
    const observedAgent = typeof out.observed_agent_pico === "string" && /^\d+$/.test(out.observed_agent_pico)
      ? formatPicoUsd(asBigIntPico(out.observed_agent_pico))
      : null;
    const landedSha = typeof out.landed_sha === "string" && out.landed_sha ? out.landed_sha : null;
    const isBlocked = out.outcome === "blocked" || out.outcome === "needsClarification";
    const costBit = spent !== null
      ? `, spend ${spent}`
      : spentExact === false && observedAgent !== null
        ? `, spend unknown (observed agent ${observedAgent}, partial)`
        : spentExact === false
          ? ", spend unknown"
          : "";
    if (landedSha) {
      bullets.push(`**Outcome:** \`${String(out.outcome ?? "landed")}\` (${outKind}) on \`${outHost}\`${costBit}, landed commit \`${landedSha}\`.`);
      mentions.push({ kind: "commit", id: landedSha, label: landedSha });
    } else {
      bullets.push(`**Outcome:** \`${String(out.outcome ?? "unknown")}\` (${outKind}) on \`${outHost}\`${costBit}${outWhat ? ` — ${outWhat}` : ""}.`);
    }
    const wallS = finiteDurationS(out.wall_seconds);
    const stagesS = out.stages_s && typeof out.stages_s === "object" && !Array.isArray(out.stages_s)
      ? (out.stages_s as Record<string, unknown>)
      : out.stagesS && typeof out.stagesS === "object" && !Array.isArray(out.stagesS)
        ? (out.stagesS as Record<string, unknown>)
        : null;
    const durationParts = [
      `wall ${formatDurationS(wallS)}`,
      `prebuild ${formatDurationS(stagesS?.prebuild)}`,
      `agent ${formatDurationS(stagesS?.agent)}`,
      `validate ${formatDurationS(stagesS?.validate)}`,
    ];
    if (stagesS) {
      for (const [k, v] of Object.entries(stagesS)) {
        if (k !== "prebuild" && k !== "agent" && k !== "validate") {
          const d = finiteDurationS(v);
          if (d !== null) durationParts.push(`${k} ${formatDurationS(d)}`);
        }
      }
    }
    bullets.push(`**Durations:** ${durationParts.join(", ")}.`);
    const baseDetail = outWhat || (landedSha ? `commit ${landedSha}` : `host ${outHost}`);
    stages.push({
      stage: isBlocked ? "Blocked" : landedSha ? "Landed" : "Outcome",
      tone: isBlocked ? "blocked" : landedSha ? "ready" : "neutral",
      title: outKind,
      detail: `${baseDetail} (${durationParts.join(", ")})`,
      at: outAt,
    });
  }

  if (followUp) {
    const wakeOutcome = typeof followUp.outcome === "string" && followUp.outcome ? followUp.outcome : "unknown";
    const wakeHost = typeof followUp.host === "string" && followUp.host ? followUp.host : null;
    const wakeWhat = typeof followUp.what === "string" && followUp.what ? followUp.what : "";
    const wakeAt = typeof followUp.at === "number"
      ? followUp.at
      : typeof followUp.archived_at === "number"
        ? followUp.archived_at
        : null;
    const wakeGen = typeof followUp.generation === "string" && followUp.generation ? followUp.generation : null;
    // ServeRun emits done or blocked. An archived message alone is not success.
    const wakeTone: CaseNarrativeStage["tone"] = wakeOutcome === "blocked" ? "blocked" : wakeOutcome === "done" ? "ready" : "neutral";
    const wakeHostBit = wakeHost ? ` on \`${wakeHost}\`` : "";
    const wakeGenBit = wakeGen ? ` (gen ${wakeGen})` : "";
    bullets.push(`**Follow-up Wake:** \`${wakeOutcome}\`${wakeGenBit}${wakeHostBit}${wakeWhat ? ` — ${wakeWhat}` : ""}.`);
    stages.push({
      stage: "Follow-up Wake",
      tone: wakeTone,
      title: `outcome_wake (${wakeOutcome})`,
      detail: wakeWhat || (wakeHost ? `host ${wakeHost}` : "steward wake"),
      at: wakeAt,
    });
  }

  for (const lin of lineage) {
    const note = typeof lin.remediation_note === "string" && lin.remediation_note ? lin.remediation_note : "Auto-remediated";
    const resolvedByItem = typeof lin.resolved_by_item_id === "string" && lin.resolved_by_item_id ? lin.resolved_by_item_id : null;
    const resolvedByCommit = typeof lin.resolved_by_commit === "string" && lin.resolved_by_commit ? lin.resolved_by_commit : null;
    const supersedesId = typeof lin.supersedes_item_id === "string" && lin.supersedes_item_id ? lin.supersedes_item_id : null;
    const linAt = typeof lin.created_at === "number" ? lin.created_at : null;
    const linParts = [note];
    if (resolvedByItem) {
      linParts.push(`retried via \`${resolvedByItem}\``);
      mentions.push({ kind: "item", id: resolvedByItem, label: resolvedByItem });
    }
    if (supersedesId && supersedesId !== id) {
      mentions.push({ kind: "item", id: supersedesId, label: supersedesId });
    }
    if (resolvedByCommit) {
      linParts.push(`resolved by \`${resolvedByCommit}\``);
      mentions.push({ kind: "commit", id: resolvedByCommit, label: resolvedByCommit });
    }
    bullets.push(`**Lineage:** ${linParts.join(" · ")}.`);
    stages.push({
      stage: "Remediation",
      tone: resolvedByCommit ? "ready" : "warn",
      title: note,
      detail: resolvedByCommit ? `commit ${resolvedByCommit}` : (resolvedByItem ?? slug),
      at: linAt,
    });
  }

  if (inc) {
    const incId = String(inc.incident_id ?? "");
    const incPattern = String(inc.pattern_key ?? "");
    const incTitle = String(inc.title ?? incPattern);
    const incStatus = String(inc.status ?? "open");
    const fixItemId = typeof inc.fix_item_id === "string" && inc.fix_item_id ? inc.fix_item_id : null;
    const resolvedCommit = typeof inc.resolved_by_commit === "string" && inc.resolved_by_commit ? inc.resolved_by_commit : null;
    bullets.push(`**Linked Incident:** \`${incPattern}\` (${incStatus}) — ${incTitle}${resolvedCommit ? ` (commit \`${resolvedCommit}\`)` : ""}.`);
    if (incId) mentions.push({ kind: "incident", id: incId, label: incTitle || incId });
    if (fixItemId) mentions.push({ kind: "item", id: fixItemId, label: fixItemId });
    stages.push({
      stage: "Incident",
      tone: incStatus === "resolved" ? "ready" : "warn",
      title: incTitle,
      detail: `${incPattern} (${incStatus})`,
      at: null,
    });
  }

  return {
    headline: `${title} (${status})`,
    summary: bullets.map((b) => `- ${b}`).join("\n"),
    stages,
    mentions,
  };
}


interface FlightTimelineEvent {
  seq: number;
  kind: "created" | "enqueued" | "claimed" | "outcome" | "remediation" | "incident";
  phase: "enqueue" | "claim" | "end" | "remediation";
  title: string;
  detail: string;
  host: string | null;
  at: number | null;
  gen: number | null;
  status: string | null;
  spent_pico: string | null;
  spent_usd: string | null;
  wall_seconds: number | null;
  landed_sha: string | null;
}

function buildFlightTimeline(raw: Record<string, unknown>): {
  run_id: string;
  item_id: string;
  slug: string;
  title: string;
  status: string;
  project: string | null;
  host: string | null;
  events: FlightTimelineEvent[];
  summary: {
    event_count: number;
    first_at: number | null;
    last_at: number | null;
    spent_pico: string | null;
    spent_usd: string | null;
    wall_seconds: number | null;
    landed_sha: string | null;
  };
} {
  const it = objOf(raw.item);
  const id = String(it.id ?? raw.run_id ?? "");
  const slug = String(it.slug ?? id);
  const title = shortFirstLine(it.title) || slug || id;
  const status = String(it.status ?? "unknown");
  const project = typeof it.project === "string" && it.project ? it.project : null;

  const rawEvents: Array<Omit<FlightTimelineEvent, "seq"> & { _order: number }> = [];
  const createdAt = typeof it.created_at === "number" ? it.created_at : null;
  if (createdAt !== null) {
    rawEvents.push({
      _order: 0,
      kind: "created",
      phase: "enqueue",
      title: "Item created",
      detail: title,
      host: null,
      at: createdAt,
      gen: null,
      status: String(it.status ?? "draft"),
      spent_pico: null,
      spent_usd: null,
      wall_seconds: null,
      landed_sha: null,
    });
  }

  for (const qEntry of arrOf(raw.queue_events)) {
    const q = objOf(qEntry);
    const enqAt = typeof q.enqueued_at === "number" ? q.enqueued_at : null;
    const msgId = q.msg_id !== undefined && q.msg_id !== null ? String(q.msg_id) : "";
    const gen = typeof q.gen === "number" ? q.gen : null;
    rawEvents.push({
      _order: 1,
      kind: "enqueued",
      phase: "enqueue",
      title: msgId ? `Enqueued (msg ${msgId})` : "Enqueued",
      detail: typeof q.intent === "string" && q.intent ? shortFirstLine(q.intent) : title,
      host: null,
      at: enqAt,
      gen,
      status: q.archived ? "archived" : "queued",
      spent_pico: null,
      spent_usd: null,
      wall_seconds: null,
      landed_sha: null,
    });
  }

  for (const hEntry of arrOf(raw.holds)) {
    const h = objOf(hEntry);
    const hAt = typeof h.at === "number" ? h.at : null;
    const hHost = typeof h.host === "string" && h.host ? h.host : null;
    const hGen = typeof h.gen === "number" ? h.gen : null;
    rawEvents.push({
      _order: 2,
      kind: "claimed",
      phase: "claim",
      title: hHost ? `Claimed by ${hHost}` : "Claimed",
      detail: hGen !== null ? `Delivery #${hGen}` : "Worker lease acquired",
      host: hHost,
      at: hAt,
      gen: hGen,
      status: "claimed",
      spent_pico: null,
      spent_usd: null,
      wall_seconds: null,
      landed_sha: null,
    });
  }

  let latestHost: string | null = typeof it.holder === "string" && it.holder ? it.holder : (typeof it.host === "string" && it.host ? it.host : null);
  let totalSpentPico = 0n;
  let hasSpent = false;
  let totalWallSeconds: number | null = null;
  let landedSha: string | null = null;

  for (const oEntry of arrOf(raw.outcomes)) {
    const o = objOf(oEntry);
    const oAt = typeof o.at === "number" ? o.at : null;
    const oHost = typeof o.host === "string" && o.host ? o.host : null;
    const oGen = typeof o.gen === "number" ? o.gen : null;
    const outcome = typeof o.outcome === "string" && o.outcome ? o.outcome : "unknown";
    const oKind = typeof o.kind === "string" && o.kind ? o.kind : outcome;
    const oWhat = typeof o.what === "string" && o.what ? o.what : "";
    const sha = typeof o.landed_sha === "string" && o.landed_sha ? o.landed_sha : null;
    const wall = typeof o.wall_seconds === "number" ? o.wall_seconds : (typeof o.wall_seconds === "string" && /^\d+$/.test(o.wall_seconds) ? Number(o.wall_seconds) : null);
    const spRaw = o.spent_pico;
    const spValid = (typeof spRaw === "string" && /^\d+$/.test(spRaw)) || (typeof spRaw === "number" && Number.isInteger(spRaw) && spRaw >= 0);
    const spBig = spValid ? asBigIntPico(spRaw) : null;
    if (spBig !== null) {
      totalSpentPico += spBig;
      hasSpent = true;
    }
    if (wall !== null) {
      totalWallSeconds = (totalWallSeconds ?? 0) + wall;
    }
    if (sha) {
      landedSha = sha;
    }
    if (oHost) {
      latestHost = oHost;
    }
    rawEvents.push({
      _order: 3,
      kind: "outcome",
      phase: "end",
      title: `Outcome: ${outcome} (${oKind})`,
      detail: oWhat || (sha ? `commit ${sha}` : (oHost ? `host ${oHost}` : outcome)),
      host: oHost,
      at: oAt,
      gen: oGen,
      status: outcome,
      spent_pico: spBig !== null ? spBig.toString() : null,
      spent_usd: spBig !== null ? formatPicoUsd(spBig) : null,
      wall_seconds: wall,
      landed_sha: sha,
    });
  }

  for (const lEntry of arrOf(raw.lineage)) {
    const l = objOf(lEntry);
    const lAt = typeof l.created_at === "number" ? l.created_at : null;
    const note = typeof l.remediation_note === "string" && l.remediation_note ? l.remediation_note : "Auto-remediated";
    const resolvedItem = typeof l.resolved_by_item_id === "string" && l.resolved_by_item_id ? l.resolved_by_item_id : null;
    const resolvedCommit = typeof l.resolved_by_commit === "string" && l.resolved_by_commit ? l.resolved_by_commit : null;
    const detailBits = [note];
    if (resolvedItem) detailBits.push(`via ${resolvedItem}`);
    if (resolvedCommit) detailBits.push(`commit ${resolvedCommit}`);
    rawEvents.push({
      _order: 4,
      kind: "remediation",
      phase: "remediation",
      title: "Lineage remediation",
      detail: detailBits.join(" · "),
      host: null,
      at: lAt,
      gen: null,
      status: resolvedCommit ? "resolved" : "remediated",
      spent_pico: null,
      spent_usd: null,
      wall_seconds: null,
      landed_sha: resolvedCommit,
    });
  }

  const inc = raw.incident && typeof raw.incident === "object" && !Array.isArray(raw.incident)
    ? (raw.incident as Record<string, unknown>)
    : null;
  if (inc) {
    const incAt = typeof inc.created_at === "number" ? inc.created_at : null;
    const incTitle = typeof inc.title === "string" && inc.title ? inc.title : String(inc.pattern_key ?? "Incident");
    const incStatus = typeof inc.status === "string" && inc.status ? inc.status : "open";
    rawEvents.push({
      _order: 5,
      kind: "incident",
      phase: "remediation",
      title: `Incident: ${incTitle}`,
      detail: `${String(inc.pattern_key ?? "")} (${incStatus})`.trim(),
      host: null,
      at: incAt,
      gen: null,
      status: incStatus,
      spent_pico: null,
      spent_usd: null,
      wall_seconds: null,
      landed_sha: typeof inc.resolved_by_commit === "string" && inc.resolved_by_commit ? inc.resolved_by_commit : null,
    });
  }

  rawEvents.sort((a, b) => {
    const atA = a.at ?? Number.MAX_SAFE_INTEGER;
    const atB = b.at ?? Number.MAX_SAFE_INTEGER;
    if (atA !== atB) return atA - atB;
    if (a._order !== b._order) return a._order - b._order;
    return (a.gen ?? 0) - (b.gen ?? 0);
  });

  const events: FlightTimelineEvent[] = rawEvents.map((ev, idx) => {
    const { _order: _, ...rest } = ev;
    return { seq: idx + 1, ...rest };
  });

  const dated = events.map((e) => e.at).filter((t): t is number => t !== null);
  return {
    run_id: slug || id,
    item_id: id,
    slug,
    title,
    status,
    project,
    host: latestHost,
    events,
    summary: {
      event_count: events.length,
      first_at: dated.length > 0 ? dated[0] : null,
      last_at: dated.length > 0 ? dated[dated.length - 1] : null,
      spent_pico: hasSpent ? totalSpentPico.toString() : null,
      spent_usd: hasSpent ? formatPicoUsd(totalSpentPico) : null,
      wall_seconds: totalWallSeconds,
      landed_sha: landedSha,
    },
  };
}

function hydrateIncidentCaseNarrative(raw: Record<string, unknown>): CaseNarrative {
  const inc = objOf(raw.incident);
  const occurrences = arrOf(raw.occurrences).map((entry) => objOf(entry));
  const fixItem = raw.fix_item && typeof raw.fix_item === "object" && !Array.isArray(raw.fix_item)
    ? (raw.fix_item as Record<string, unknown>)
    : null;

  const incId = String(inc.incident_id ?? "");
  const patternKey = String(inc.pattern_key ?? "");
  const title = shortFirstLine(inc.title) || patternKey || incId;
  const status = String(inc.status ?? "open");
  const createdAt = typeof inc.created_at === "number" ? inc.created_at : null;
  const resolvedAt = typeof inc.resolved_at === "number" ? inc.resolved_at : null;
  const resolvedCommit = typeof inc.resolved_by_commit === "string" && inc.resolved_by_commit ? inc.resolved_by_commit : null;

  const stages: CaseNarrativeStage[] = [];
  const mentions: CaseNarrativeMention[] = [];
  const bullets: string[] = [];

  bullets.push(`**Incident:** \`${patternKey}\` (${status}) — ${title} across **${occurrences.length}** occurrence(s).`);
  stages.push({
    stage: "Detected",
    tone: "blocked",
    title: `${occurrences.length} occurrence(s)`,
    detail: patternKey,
    at: createdAt,
  });

  for (const occ of occurrences.slice(0, 5)) {
    const itemId = String(occ.item_id ?? "");
    if (itemId) mentions.push({ kind: "item", id: itemId, label: itemId });
  }

  if (fixItem) {
    const fixId = String(fixItem.item_id ?? "");
    const fixSlug = String(fixItem.slug ?? fixId);
    const fixTitle = shortFirstLine(fixItem.title) || fixSlug;
    const fixStatus = String(fixItem.status ?? "queued");
    bullets.push(`**Remediation:** Fix item \`${fixSlug}\` (${fixStatus}) — ${fixTitle}.`);
    if (fixId) mentions.push({ kind: "item", id: fixId, label: fixSlug });
    stages.push({
      stage: "Remediation",
      tone: fixStatus === "landed" ? "ready" : "warn",
      title: fixTitle,
      detail: `${fixSlug} (${fixStatus})`,
      at: null,
    });
  } else if (status === "investigating" || status === "fix_queued") {
    bullets.push(`**Remediation:** ${status === "investigating" ? "Investigator active" : "Fix item queued"}.`);
    stages.push({
      stage: "Remediation",
      tone: "warn",
      title: status === "investigating" ? "Investigator running" : "Fix queued",
      detail: patternKey,
      at: null,
    });
  }

  if (status === "resolved" || resolvedCommit) {
    bullets.push(`**Resolution:** ${resolvedCommit ? `Verified & resolved by commit \`${resolvedCommit}\`.` : "Verified & resolved."}`);
    if (resolvedCommit) mentions.push({ kind: "commit", id: resolvedCommit, label: resolvedCommit });
    stages.push({
      stage: "Resolved",
      tone: "ready",
      title: resolvedCommit ?? "Resolved",
      detail: "Verified & resolved",
      at: resolvedAt,
    });
  }

  return {
    headline: `${title} (${status})`,
    summary: bullets.map((b) => `- ${b}`).join("\n"),
    stages,
    mentions,
  };
}

function computeScopeSmells(
  rootId: string | null,
  nodes: Array<Record<string, unknown>>,
  edges: Array<Record<string, unknown>>,
  rollups: Array<Record<string, unknown>>,
): Array<Record<string, unknown>> {
  const smells: Array<Record<string, unknown>> = [];
  const childrenMap = new Map<string, string[]>();
  const hasIncoming = new Set<string>();
  for (const e of edges) {
    const p = String(e.parent_scope_id ?? "");
    const c = String(e.child_scope_id ?? "");
    if (!p || !c) continue;
    hasIncoming.add(c);
    const list = childrenMap.get(p) ?? [];
    list.push(c);
    childrenMap.set(p, list);
  }
  const reachableFromRoot = new Set<string>();
  if (rootId) {
    const queue = [rootId];
    while (queue.length > 0) {
      const cur = queue.shift()!;
      if (reachableFromRoot.has(cur)) continue;
      reachableFromRoot.add(cur);
      for (const nxt of childrenMap.get(cur) ?? []) {
        if (!reachableFromRoot.has(nxt)) queue.push(nxt);
      }
    }
  }
  const rollupById = new Map<string, Record<string, unknown>>();
  for (const r of rollups) {
    const sid = String(r.scope_id ?? "");
    if (sid) rollupById.set(sid, r);
  }
  for (const n of nodes) {
    const sid = String(n.scope_id ?? "");
    if (!sid) continue;
    if (rootId && sid !== rootId && (!hasIncoming.has(sid) || !reachableFromRoot.has(sid))) {
      smells.push({ kind: "unlinked_scope", scope_id: sid });
    }
    const r = rollupById.get(sid);
    const slotCap = typeof n.slot_cap === "number" ? n.slot_cap : null;
    const activeSlots = r && typeof r.active_slots === "number" ? r.active_slots : 0;
    if (slotCap !== null && activeSlots > slotCap) {
      smells.push({ kind: "misaligned_allocation", scope_id: sid, reason: "slot_cap_exceeded" });
    }
  }
  return smells;
}

type OversightWorkUnitState = "running" | "queued" | "landed" | "planning";
type OversightNextStep = "plan_items" | "dispatch_ready" | "wait_for_ask" | "wait_for_upstream" | "verify_outcome" | "close" | "none";
type OversightNextStepTone = "insight" | "running" | "cost" | "progress";

interface OversightNextStepBadge {
  step: OversightNextStep;
  label: string;
  tone: OversightNextStepTone;
}

interface OversightScopeCrumb {
  scope_id: string;
  slug: string;
  title: string;
  kind: "portfolio" | "org_unit" | "project" | "shared_lib";
  active: boolean;
}

interface OversightWorkUnitRecord {
  kind: "work_unit";
  item_id: string;
  slug: string;
  title: string;
  state: OversightWorkUnitState;
  state_label: string;
  priority: number;
  initiative_slug?: string;
  host?: string;
  landed_sha?: string;
  spent_pico?: number;
}

interface OversightIncidentCaseRecord {
  kind: "incident_case";
  incident_id: string;
  pattern_key: string;
  title: string;
  status: "open" | "investigating" | "remediated" | "blocked" | "resolved";
  occurrence_count: number;
  symptom: string;
  root_cause: string;
  action: string;
  prevention: string;
  stages: Array<{ slot: "symptom" | "root_cause" | "action" | "prevention"; slot_label: string; title: string; detail: string }>;
  fix_item_id?: string;
  resolved_commit?: string;
}

type OversightRecord = OversightWorkUnitRecord | OversightIncidentCaseRecord;

function projectOversightNextStepBadge(rawStep: unknown): OversightNextStepBadge | null {
  const s = typeof rawStep === "string" ? rawStep.trim() : "";
  switch (s) {
    case "plan_items":
      return { step: "plan_items", label: "Needs plan", tone: "insight" };
    case "dispatch_ready":
      return { step: "dispatch_ready", label: "Queued to run", tone: "running" };
    case "verify_outcome":
      return { step: "verify_outcome", label: "In flight", tone: "running" };
    case "wait_for_ask":
      return { step: "wait_for_ask", label: "Needs decision", tone: "cost" };
    case "wait_for_upstream":
      return { step: "wait_for_upstream", label: "Waiting upstream", tone: "cost" };
    case "close":
      return { step: "close", label: "Ready to close", tone: "progress" };
    default:
      return null;
  }
}

function projectOversightBreadcrumbs(
  nodes: Array<Record<string, unknown>>,
  edges: Array<Record<string, unknown>>,
  targetScopeId: string | null,
): OversightScopeCrumb[] {
  if (!targetScopeId) return [];
  const byId = new Map<string, Record<string, unknown>>();
  for (const n of nodes) {
    const sid = String(n.scope_id ?? "");
    if (sid) byId.set(sid, n);
  }
  const parentByChild = new Map<string, string>();
  for (const e of edges) {
    if (String(e.edge_kind ?? "contains") !== "contains") continue;
    const pid = String(e.parent_scope_id ?? "");
    const cid = String(e.child_scope_id ?? "");
    if (pid && cid && !parentByChild.has(cid)) parentByChild.set(cid, pid);
  }
  const chain: OversightScopeCrumb[] = [];
  const visited = new Set<string>();
  let curId: string | undefined = targetScopeId;
  while (curId && !visited.has(curId) && chain.length < nodes.length + 1) {
    visited.add(curId);
    const node = byId.get(curId);
    if (!node) break;
    const rawKind = String(node.kind ?? "project");
    const kind: OversightScopeCrumb["kind"] =
      rawKind === "portfolio" || rawKind === "org_unit" || rawKind === "shared_lib" ? rawKind : "project";
    chain.unshift({
      scope_id: curId,
      slug: String(node.slug ?? curId),
      title: String(node.title ?? node.slug ?? curId),
      kind,
      active: curId === targetScopeId,
    });
    const pid = parentByChild.get(curId);
    curId = pid && byId.has(pid) ? pid : undefined;
  }
  return chain;
}

function projectOversightScorecards(goals: Array<Record<string, unknown>>) {
  return goals.map((g) => {
    const rawKrs = arrOf(g.key_results).map((k) => objOf(k));
    const krs = rawKrs.map((kr) => {
      const cmp = kr.comparator === ">=" || kr.comparator === "==" ? kr.comparator : "<=";
      const st = kr.status === "met" || kr.status === "on_track" || kr.status === "at_risk" || kr.status === "red" ? kr.status : "at_risk";
      return {
        metric_key: String(kr.metric_key ?? ""),
        label: String(kr.label ?? ""),
        comparator: cmp,
        target: typeof kr.target === "number" ? kr.target : 0,
        current: typeof kr.current === "number" ? kr.current : 0,
        unit: String(kr.unit ?? ""),
        status: st,
      };
    });
    const krCounts = { total: krs.length, met: 0, on_track: 0, at_risk: 0, red: 0 };
    for (const k of krs) {
      if (k.status === "met") krCounts.met++;
      else if (k.status === "on_track") krCounts.on_track++;
      else if (k.status === "at_risk") krCounts.at_risk++;
      else krCounts.red++;
    }
    const splitObj = objOf(g.items_split);
    const landed = typeof splitObj.landed === "number" ? splitObj.landed : 0;
    const remaining = typeof splitObj.remaining === "number" ? splitObj.remaining : 0;
    const total = landed + remaining;
    return {
      objective_id: String(g.goal_id ?? ""),
      scope_id: String(g.project_id ?? ""),
      slug: String(g.slug ?? ""),
      title: String(g.title ?? ""),
      priority: typeof g.priority === "number" ? g.priority : 0,
      krs,
      kr_counts: krCounts,
      items_split: { landed, remaining, total },
      total_items: total,
    };
  });
}

function projectOversightRecords(
  inFlight: Array<Record<string, unknown>>,
  selfHealing: Array<Record<string, unknown>>,
): OversightRecord[] {
  const records: OversightRecord[] = [];
  for (const w of inFlight) {
    const itemId = String(w.item ?? "");
    if (!itemId) continue;
    const isPlan = itemId.startsWith("plan-");
    const state: OversightWorkUnitState = isPlan ? "planning" : "running";
    records.push({
      kind: "work_unit",
      item_id: itemId,
      slug: itemId,
      title: itemId,
      state,
      state_label: isPlan ? "Planning Run" : "Running",
      priority: 0,
      ...(typeof w.host === "string" && w.host ? { host: w.host } : {}),
    });
  }
  for (const s of selfHealing) {
    const rawKind = String(s.kind ?? "incident");
    if (rawKind === "auto_remediation") {
      const itemId = String(s.item_id ?? "");
      const title = String(s.item_title ?? s.item_slug ?? itemId);
      const rawStatus = String(s.status ?? "remediated");
      const status: OversightIncidentCaseRecord["status"] =
        rawStatus === "resolved" || rawStatus === "landed" ? "resolved" : rawStatus === "blocked" ? "blocked" : "remediated";
      const symptom = String(s.supersedes_item_title ?? s.supersedes_item_slug ?? "Previous run failed");
      const rootCause = String(s.remediation_note ?? "Auto-remediated failure");
      const action = String(s.item_slug ?? itemId);
      const prevention = s.resolved_by_commit ? `Commit ${String(s.resolved_by_commit)}` : "Verified retry";
      records.push({
        kind: "incident_case",
        incident_id: itemId,
        pattern_key: String(s.item_slug ?? "auto_remediation"),
        title,
        status,
        occurrence_count: 1,
        symptom,
        root_cause: rootCause,
        action,
        prevention,
        stages: [
          { slot: "symptom", slot_label: "Symptom", title: symptom, detail: "" },
          { slot: "root_cause", slot_label: "Root Cause", title: rootCause, detail: "" },
          { slot: "action", slot_label: "Action", title: action, detail: "" },
          { slot: "prevention", slot_label: "Prevention", title: prevention, detail: "" },
        ],
        ...(itemId ? { fix_item_id: itemId } : {}),
        ...(typeof s.resolved_by_commit === "string" && s.resolved_by_commit ? { resolved_commit: s.resolved_by_commit } : {}),
      });
    } else {
      const incId = String(s.incident_id ?? "");
      const pattern = String(s.pattern_key ?? "");
      const title = String(s.title ?? pattern);
      const rawStatus = String(s.status ?? "open");
      const status: OversightIncidentCaseRecord["status"] =
        rawStatus === "resolved" ? "resolved"
        : rawStatus === "investigating" ? "investigating"
        : rawStatus === "fix_queued" ? "remediated"
        : rawStatus === "blocked" ? "blocked"
        : "open";
      const symptom = `${String(typeof s.occurrence_count === "number" ? s.occurrence_count : 1)} occurrence(s) · ${pattern}`;
      const rootCause = pattern || title;
      const action = s.fix_item_id ? `Fix item ${String(s.fix_item_id)}` : status;
      const prevention = s.resolved_by_commit ? `Resolved in ${String(s.resolved_by_commit)}` : "Pending verification";
      records.push({
        kind: "incident_case",
        incident_id: incId,
        pattern_key: pattern,
        title,
        status,
        occurrence_count: typeof s.occurrence_count === "number" ? s.occurrence_count : 1,
        symptom,
        root_cause: rootCause,
        action,
        prevention,
        stages: [
          { slot: "symptom", slot_label: "Symptom", title: symptom, detail: "" },
          { slot: "root_cause", slot_label: "Root Cause", title: rootCause, detail: "" },
          { slot: "action", slot_label: "Action", title: action, detail: "" },
          { slot: "prevention", slot_label: "Prevention", title: prevention, detail: "" },
        ],
        ...(typeof s.fix_item_id === "string" && s.fix_item_id ? { fix_item_id: s.fix_item_id } : {}),
        ...(typeof s.resolved_by_commit === "string" && s.resolved_by_commit ? { resolved_commit: s.resolved_by_commit } : {}),
      });
    }
  }
  return records;
}

function isLocalWorkerHost(host: string): boolean {
  if (process.env.LUNG_FORCE_SSH === "1") return false;
  const h = host.trim().toLowerCase();
  if (!h) return false;
  if (h === "localhost" || h === "127.0.0.1") return true;
  const lungHost = (process.env.LUNG_HOST ?? "").trim().toLowerCase();
  if (lungHost && h === lungHost) return true;
  const osHost = os.hostname().trim().toLowerCase();
  const osShort = osHost.split(".")[0];
  return h === osHost || h === osShort;
}

async function resolveLocalWorkerJournal(lungHome: string, itemId: string): Promise<string | null> {
  const runDir = path.join(lungHome, "runs", itemId);
  const scratchRaw = await readFile(path.join(runDir, "scratch"), "utf8").catch(() => "");
  const scratch = scratchRaw.trim();
  const branchRaw = await readFile(path.join(runDir, "branch"), "utf8").catch(() => "");
  const branch = branchRaw.trim();
  const tid = branch.startsWith("agent/") ? branch.slice("agent/".length) : itemId;
  const candidates: string[] = [];
  if (scratch) {
    candidates.push(path.join(scratch, "journals", `task-${tid}.journal`));
    candidates.push(path.join(scratch, "journals", `task-${itemId}.journal`));
  }
  candidates.push(path.join(lungHome, "kept", itemId, "journals", `task-${tid}.journal`));
  candidates.push(path.join(lungHome, "kept", itemId, "journals", `task-${itemId}.journal`));
  candidates.push(path.join(lungHome, "journals", `task-${itemId}.journal`));
  candidates.push(path.join(lungHome, "journals", `${itemId}.journal`));
  for (const c of candidates) {
    if (await fileExists(c)) return c;
  }
  return null;
}

function buildRemoteJournalTailCmd(itemId: string, afterSeq: number): string {
  // itemId is already validated by isSafeIdent, afterSeq by non-negative integer check.
  // Check both ~/.lung/pgmq/runs (pool/loop LUNG_HOME) and ~/.lung/runs, prefer ~/.lung/pool/bin/lung-agent,
  // and pass LUNG_HOME="$scratch/home" when present so the run's own journal.key verifies the signature.
  const py = [
    "import json, os, re, sys",
    "j = sys.argv[1]",
    "rx = re.compile(r'^[0-9a-f]{64}$')",
    "for l in sys.stdin:",
    "    l = l.strip()",
    "    if not l: continue",
    "    ev = json.loads(l)",
    "    if ev.get('kind') == 'thinking' and not ev.get('text'):",
    "        d = ev.get('digest') or ev.get('sha256') or ''",
    "        if rx.match(d):",
    "            p = os.path.join(j + '.reasoning', d)",
    "            if os.path.isfile(p): ev['text'] = open(p, encoding='utf-8').read()",
    "    print(json.dumps(ev))",
  ].join("\n");
  const pyB64 = Buffer.from(py, "utf8").toString("base64");
  return [
    "sh -c '",
    `id="${itemId}"; after=${afterSeq}; `,
    'rundir=""; ',
    'for base in "${LUNG_HOME:-$HOME/.lung}" "$HOME/.lung/pgmq" "$HOME/.lung"; do ',
    '[ -d "$base/runs/$id" ] && { rundir="$base/runs/$id"; break; }; ',
    'done; ',
    'scratch=""; [ -n "$rundir" ] && [ -r "$rundir/scratch" ] && scratch=$(tr -d "\r\n" < "$rundir/scratch"); ',
    'branch=""; [ -n "$rundir" ] && [ -r "$rundir/branch" ] && branch=$(tr -d "\r\n" < "$rundir/branch"); ',
    'case "$branch" in agent/*) tid="${branch#agent/}" ;; *) tid="$id" ;; esac; ',
    'j=""; ',
    'for cand in ',
    '"${scratch:+$scratch/journals/task-$tid.journal}" ',
    '"${scratch:+$scratch/journals/task-$id.journal}" ',
    '"$HOME/.lung/kept/$id/journals/task-$tid.journal" ',
    '"$HOME/.lung/kept/$id/journals/task-$id.journal" ',
    '"$HOME/.lung/pgmq/kept/$id/journals/task-$tid.journal" ',
    '"$HOME/.lung/pgmq/kept/$id/journals/task-$id.journal" ',
    '"$HOME/.lung/journals/task-$id.journal"; do ',
    '[ -n "$cand" ] && [ -f "$cand" ] && { j="$cand"; break; }; ',
    'done; ',
    '[ -n "$j" ] || exit 3; ',
    'bin="${LUNG_AGENT_BIN:-}"; ',
    '[ -n "$bin" ] || { [ -x "$HOME/.lung/pool/bin/lung-agent" ] && bin="$HOME/.lung/pool/bin/lung-agent" || { command -v lung-agent >/dev/null 2>&1 && bin="lung-agent" || bin="$HOME/.local/bin/lung-agent"; }; }; ',
    'jhome=""; [ -n "$scratch" ] && [ -f "$scratch/home/journal.key" ] && jhome="$scratch/home"; ',
    'if [ -n "$jhome" ]; then LUNG_HOME="$jhome" "$bin" chat-events "$j" --after "$after"; else "$bin" chat-events "$j" --after "$after"; fi | ',
    `if command -v python3 >/dev/null 2>&1; then python3 -c "import base64,sys; exec(base64.b64decode(sys.argv[2]).decode())" "$j" "${pyB64}"; else cat; fi`,
    "'",
  ].join("");
}

async function readRemoteWorkerEvents(
  sshBin: string,
  host: string,
  itemId: string,
  afterSeq: number,
): Promise<{ ok: true; events: ChatTraceEvent[] } | { ok: false; pending: boolean; error: string }> {
  const remoteCmd = buildRemoteJournalTailCmd(itemId, afterSeq);
  try {
    const { stdout } = await execFileAsync(
      sshBin,
      ["-o", "BatchMode=yes", "-o", "ConnectTimeout=5", host, remoteCmd],
      { maxBuffer: 16 * 1024 * 1024, timeout: 15000 },
    );
    const events: ChatTraceEvent[] = [];
    for (const line of stdout.split("\n")) {
      const trimmed = line.trim();
      if (!trimmed) continue;
      events.push(JSON.parse(trimmed) as ChatTraceEvent);
    }
    return { ok: true, events };
  } catch (err: unknown) {
    const e = err as { code?: number | string; stderr?: string; message?: string };
    const code = typeof e.code === "number" ? e.code : 1;
    if (code === 3) {
      return { ok: false, pending: true, error: `Prebuilding worktree on ${host} — journal not yet created for ${itemId}.` };
    }
    const raw = (e.stderr && e.stderr.trim()) || e.message || "ssh journal read failed";
    const clean = raw.startsWith("Command failed: ssh ") ? `SSH tail error on ${host} (exit ${code})` : raw;
    return { ok: false, pending: false, error: clean };
  }
}

async function readWorkerTailEvents(
  cfg: GatewayConfig,
  host: string,
  itemId: string,
  afterSeq: number,
): Promise<{ ok: true; events: ChatTraceEvent[] } | { ok: false; pending: boolean; error: string }> {
  if (isLocalWorkerHost(host)) {
    const journalPath = await resolveLocalWorkerJournal(cfg.lungHome, itemId);
    if (!journalPath) {
      return { ok: false, pending: true, error: `journal not yet created for ${itemId}` };
    }
    const evRes = await readChatEvents(cfg.lungAgentBin, journalPath, afterSeq);
    if (!evRes.ok) {
      return { ok: false, pending: false, error: evRes.error };
    }
    const hydrated = await Promise.all(evRes.events.map((e) => hydrateThinkingEvent(e, journalPath)));
    return { ok: true, events: hydrated };
  }
  return readRemoteWorkerEvents(cfg.sshBin, host, itemId, afterSeq);
}


interface VerifiedJwtIdentity {
  sub: string;
  email: string | null;
  provider: string | null;
}

interface PrincipalRecord {
  principal_id: string;
  tenant_id: string;
  kind: string;
  status: string;
  display_name: string;
  email: string | null;
  provider: string | null;
  created_at: string;
  updated_at: string;
  memberships: Array<{
    membership_id: string;
    scope_id: string;
    scope_slug: string;
    scope_title: string;
    role: string;
  }>;
}

function base64UrlToBuffer(s: string): Buffer {
  const pad = s.length % 4 === 0 ? "" : "=".repeat(4 - (s.length % 4));
  return Buffer.from(s.replace(/-/g, "+").replace(/_/g, "/") + pad, "base64");
}

function extractJwtClaims(payload: Record<string, unknown>): VerifiedJwtIdentity | null {
  const sub = typeof payload.sub === "string" ? payload.sub.trim() : "";
  if (!sub) return null;
  const exp = typeof payload.exp === "number" ? payload.exp : null;
  if (exp !== null && Math.floor(Date.now() / 1000) >= exp) {
    return null;
  }
  const email = typeof payload.email === "string" ? payload.email.trim().toLowerCase() : null;
  const appMeta = objOf(payload.app_metadata);
  const provider = typeof appMeta.provider === "string" ? appMeta.provider : null;
  return { sub, email, provider };
}

function verifyHs256Jwt(token: string, secret: string): VerifiedJwtIdentity | null {
  const parts = token.split(".");
  if (parts.length !== 3) return null;
  const [hdrB64, payB64, sigB64] = parts;
  try {
    const hdr = JSON.parse(base64UrlToBuffer(hdrB64).toString("utf8")) as Record<string, unknown>;
    if (hdr.alg !== "HS256") return null;
    const expected = crypto.createHmac("sha256", secret).update(`${hdrB64}.${payB64}`).digest();
    const actual = base64UrlToBuffer(sigB64);
    if (expected.length !== actual.length || !crypto.timingSafeEqual(expected, actual)) {
      return null;
    }
    const payload = JSON.parse(base64UrlToBuffer(payB64).toString("utf8")) as Record<string, unknown>;
    return extractJwtClaims(payload);
  } catch {
    return null;
  }
}

async function verifyBearerToken(cfg: GatewayConfig, token: string): Promise<VerifiedJwtIdentity | null> {
  if (cfg.supabaseJwtSecret) {
    const hs = verifyHs256Jwt(token, cfg.supabaseJwtSecret);
    if (hs) return hs;
  }
  if (cfg.supabaseUrl) {
    try {
      const headers: Record<string, string> = { Authorization: `Bearer ${token}` };
      if (cfg.supabaseAnonKey) headers.apikey = cfg.supabaseAnonKey;
      const res = await fetch(`${cfg.supabaseUrl}/auth/v1/user`, { headers });
      if (!res.ok) return null;
      const u = (await res.json().catch(() => null)) as Record<string, unknown> | null;
      if (!u || typeof u.id !== "string" || !u.id.trim()) return null;
      const appMeta = objOf(u.app_metadata);
      return {
        sub: u.id.trim(),
        email: typeof u.email === "string" ? u.email.trim().toLowerCase() : null,
        provider: typeof appMeta.provider === "string" ? appMeta.provider : null,
      };
    } catch {
      return null;
    }
  }
  return null;
}

function isAuthConfigured(cfg: GatewayConfig): boolean {
  return Boolean(cfg.supabaseUrl || cfg.supabaseJwtSecret);
}

function extractBearerToken(req: http.IncomingMessage): string | null {
  const raw = req.headers.authorization;
  if (typeof raw !== "string") return null;
  const m = raw.match(/^Bearer\s+(.+)$/i);
  return m && m[1].trim() ? m[1].trim() : null;
}

async function lookupPrincipalByIdentity(id: VerifiedJwtIdentity): Promise<CmdResult> {
  const sql = `select jsonb_build_object(
  'principal_id', p.principal_id::text,
  'tenant_id', p.tenant_id::text,
  'kind', p.kind,
  'status', p.status,
  'display_name', p.display_name,
  'email', nullif(p.metadata->>'email', ''),
  'provider', nullif(p.metadata->>'provider', ''),
  'created_at', to_char(p.created_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
  'updated_at', to_char(p.updated_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
  'memberships', coalesce((
    select jsonb_agg(jsonb_build_object(
      'membership_id', sm.membership_id::text,
      'scope_id', sm.scope_id::text,
      'scope_slug', coalesce(sc.slug, ''),
      'scope_title', coalesce(sc.title, ''),
      'role', sm.role
    ) order by sc.slug asc, sm.membership_id asc)
    from lung.scope_memberships sm
    left join lung.scopes sc on sc.scope_id = sm.scope_id
    where sm.principal_id = p.principal_id
  ), '[]'::jsonb)
)::text
from lung.principals p
where (p.metadata->>'supabase_uid' = :'sub')
   or (nullif(:'email', '') is not null and lower(coalesce(p.metadata->>'email', '')) = lower(:'email'))
order by case when p.metadata->>'supabase_uid' = :'sub' then 0 else 1 end, p.created_at asc
limit 1`;
  return runPsql(sql, [["sub", id.sub], ["email", id.email ?? ""]], true);
}

function highestRoleOfPrincipal(p: PrincipalRecord): string {
  let best = "viewer";
  let bestRank = -1;
  for (const m of p.memberships ?? []) {
    const r = ROLE_RANK[m.role] ?? -1;
    if (r > bestRank) {
      bestRank = r;
      best = m.role;
    }
  }
  return best;
}

function buildActorContext(p: PrincipalRecord): RlsActorContext {
  return {
    principalId: p.principal_id,
    tenantId: p.tenant_id,
    role: highestRoleOfPrincipal(p),
    scopeIdsCsv: (p.memberships ?? []).map((m) => m.scope_id).filter(Boolean).join(","),
  };
}

function principalMeetsRole(p: PrincipalRecord | null, minRole: string): boolean {
  if (!p) return true; // auth not configured (local mode)
  const reqRank = ROLE_RANK[minRole] ?? 99;
  const heldRank = ROLE_RANK[highestRoleOfPrincipal(p)] ?? -1;
  return heldRank >= reqRank;
}

export function createGatewayServer(cfg: GatewayConfig): http.Server {
  const readCache = new Map<string, ReadCacheEntry>();
  // The local canvas requests oversight and goals together. Share their
  // one expensive read only within this unauthenticated operator context.
  let operatorGoals: Promise<CmdResult> | undefined;
  const inFlightTurns = new Map<string, { pid: number | undefined; started_at_ms: number }>();
  const idempotencyResults = new Map<string, { status: number; body: Record<string, unknown> }>();
  const pendingConfirmations = new Map<string, PendingConfirmation>();

  async function runCachedWith(key: string, fn: () => Promise<CmdResult>, refresh: boolean): Promise<CmdResult> {
    const now = Date.now();
    if (!refresh) {
      const hit = readCache.get(key);
      if (hit && hit.expiresAt > now) {
        return hit.result;
      }
      if (hit) readCache.delete(key);
    }
    const r = await fn();
    if (r.ok) {
      readCache.set(key, { expiresAt: Date.now() + READ_CACHE_TTL_MS, result: r });
    } else {
      readCache.delete(key);
    }
    return r;
  }

  async function runCachedView(args: string[], refresh: boolean): Promise<CmdResult> {
    const actor = rlsActorStorage.getStore();
    const scopeKey = actor ? `${actor.principalId}:${JSON.stringify(args)}` : JSON.stringify(args);
    return runCachedWith(scopeKey, () => runLungQueue(cfg.lungQueueBin, args, true), refresh);
  }

  async function runCachedPsql(key: string, sql: string, vars: Array<[string, string]>, refresh: boolean): Promise<CmdResult> {
    const actor = rlsActorStorage.getStore();
    const scopeKey = actor ? `${actor.principalId}:${key}` : key;
    return runCachedWith(scopeKey, () => runPsql(sql, vars), refresh);
  }

  return http.createServer(async (req, res) => {
    const headers = corsHeaders(req, cfg);
    if (req.method === "OPTIONS") {
      res.writeHead(204, headers);
      res.end();
      return;
    }
    if (req.method !== "GET" && req.method !== "POST") {
      sendJson(res, 405, headers, { error: "method_not_allowed" });
      return;
    }

    const url = new URL(req.url ?? "/", `http://${cfg.host}:${cfg.port}`);
    const tenant = url.searchParams.get("tenant") || cfg.defaultTenant;
    const project = url.searchParams.get("project");
    const refresh = url.searchParams.get("refresh") === "1";
    const nowMs = Date.now();

    if (req.method === "POST" && url.pathname.startsWith("/v1/commands/")) {
      operatorGoals = undefined;
      readCache.clear();
    }

    if (url.pathname === "/healthz") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const r = await runLungQueue(cfg.lungQueueBin, ["ping"], false);
      if (!r.ok) {
        sendJson(res, 503, headers, { ok: false, status: "unreachable", exit_code: r.code, detail: r.error });
        return;
      }
      sendJson(res, 200, headers, { ok: true, status: "ok", as_of_ms: nowMs });
      return;
    }

    const authRequired = isAuthConfigured(cfg);
    let currentPrincipal: PrincipalRecord | null = null;

    if (url.pathname === "/v1/auth/me") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!authRequired) {
        return sendJson(res, 200, headers, {
          auth_required: false,
          approved: true,
          supabase_url: null,
          supabase_anon_key: null,
          principal: null,
        });
      }
      const token = extractBearerToken(req);
      if (!token) {
        return sendJson(res, 401, headers, {
          auth_required: true,
          approved: false,
          reason: "missing_bearer_token",
          supabase_url: cfg.supabaseUrl || null,
          supabase_anon_key: cfg.supabaseAnonKey || null,
          principal: null,
        });
      }
      const verified = await verifyBearerToken(cfg, token);
      if (!verified) {
        return sendJson(res, 401, headers, {
          auth_required: true,
          approved: false,
          reason: "invalid_or_expired_token",
          supabase_url: cfg.supabaseUrl || null,
          supabase_anon_key: cfg.supabaseAnonKey || null,
          principal: null,
        });
      }
      const pr = await lookupPrincipalByIdentity(verified);
      if (!pr.ok) return failClosed(res, headers, "auth.me", pr);
      const p = pr.json ? (pr.json as PrincipalRecord) : null;
      if (!p || p.status !== "active") {
        return sendJson(res, 403, headers, {
          auth_required: true,
          approved: false,
          reason: p ? `principal_status_${p.status}` : "not_invited",
          supabase_url: cfg.supabaseUrl || null,
          supabase_anon_key: cfg.supabaseAnonKey || null,
          principal: p,
        });
      }
      return sendJson(res, 200, headers, {
        auth_required: true,
        approved: true,
        supabase_url: cfg.supabaseUrl || null,
        supabase_anon_key: cfg.supabaseAnonKey || null,
        principal: p,
      });
    }

    if (authRequired) {
      const token = extractBearerToken(req);
      if (!token) {
        return sendJson(res, 401, headers, { error: "unauthorized", detail: "missing bearer token" });
      }
      const verified = await verifyBearerToken(cfg, token);
      if (!verified) {
        return sendJson(res, 401, headers, { error: "unauthorized", detail: "invalid or expired token" });
      }
      const pr = await lookupPrincipalByIdentity(verified);
      if (!pr.ok) return failClosed(res, headers, "auth", pr);
      const p = pr.json ? (pr.json as PrincipalRecord) : null;
      if (!p || p.status !== "active") {
        return sendJson(res, 403, headers, {
          error: "not_approved",
          detail: p ? `principal status is ${p.status}` : "principal is not invited",
        });
      }
      currentPrincipal = p;
    }

    const handleAuthed = async (): Promise<void> => {
    const parseIdempotencyKey = (b: Record<string, unknown>): { ok: true; key: string | null } | { ok: false; detail: string } => {
      if (b.idempotency_key === undefined || b.idempotency_key === null) return { ok: true, key: null };
      if (!isNonEmptyParam(b.idempotency_key)) return { ok: false, detail: "idempotency_key must be a non-empty string" };
      return { ok: true, key: b.idempotency_key.trim() };
    };

    const idempotencyScopeKey = (commandKind: string, idempotencyKey: string): string => {
      const actorPart = currentPrincipal ? currentPrincipal.principal_id : "local";
      return `${actorPart}:${commandKind}:${idempotencyKey}`;
    };

    const checkIdempotency = async (
      commandKind: string,
      idempotencyKey: string | null,
    ): Promise<{ hit: false } | { hit: true; status: number; body: Record<string, unknown> } | { hit: false; failRes: CmdResult }> => {
      if (!idempotencyKey) return { hit: false };
      const sKey = idempotencyScopeKey(commandKind, idempotencyKey);
      const cached = idempotencyResults.get(sKey);
      if (cached) {
        return {
          hit: true,
          status: 200,
          body: {
            ...cached.body,
            ok: true,
            accepted: true,
            status: "duplicate",
            idempotency_key: idempotencyKey,
          },
        };
      }
      const r = await runPsql(
        "/* gateway_idempotency_check */ select jsonb_build_object('seen', exists(select 1 from lung.sent where q = :'q' and id = :'id'))::text",
        [["q", `gateway:${commandKind}`], ["id", idempotencyKey]],
      );
      if (!r.ok) return { hit: false, failRes: r };
      if (objOf(r.json).seen === true) {
        return {
          hit: true,
          status: 200,
          body: {
            ok: true,
            accepted: true,
            status: "duplicate",
            idempotency_key: idempotencyKey,
            message_id: null,
          },
        };
      }
      return { hit: false };
    };

    const recordIdempotency = async (
      commandKind: string,
      idempotencyKey: string | null,
      status: number,
      body: Record<string, unknown>,
    ): Promise<void> => {
      if (!idempotencyKey || status < 200 || status >= 300) return;
      const sKey = idempotencyScopeKey(commandKind, idempotencyKey);
      idempotencyResults.set(sKey, { status, body });
      await runPsql(
        "/* gateway_idempotency_record */ insert into lung.sent (q, id) values (:'q', :'id') on conflict (q, id) do nothing",
        [["q", `gateway:${commandKind}`], ["id", idempotencyKey]],
      );
    };

    const createConfirmationChallenge = (opts: {
      commandKind: string;
      summary: string;
      requiredRole: string;
      idempotencyKey: string | null;
      execute: () => Promise<{ status: number; body: Record<string, unknown> }>;
    }): { status: number; body: Record<string, unknown> } => {
      const confirmation_id = `conf-${crypto.randomUUID()}`;
      const nonce = crypto.randomBytes(12).toString("hex");
      const confirmation_token = `${confirmation_id}.${nonce}`;
      const now = Date.now();
      const expires_at_ms = now + CONFIRMATION_TTL_MS;
      pendingConfirmations.set(confirmation_id, {
        confirmation_id,
        nonce,
        token: confirmation_token,
        command_kind: opts.commandKind,
        summary: opts.summary,
        actor_id: currentPrincipal ? currentPrincipal.principal_id : null,
        required_role: opts.requiredRole,
        idempotency_key: opts.idempotencyKey,
        status: "pending",
        created_at_ms: now,
        expires_at_ms,
        execute: opts.execute,
      });
      return {
        status: 409,
        body: {
          error: "confirmation_required",
          refusal: "confirmationRequired",
          status: "confirmation_required",
          confirmation_id,
          nonce,
          confirmation_token,
          command_kind: opts.commandKind,
          summary: opts.summary,
          expires_at_ms,
        },
      };
    };

    const validateConfirmationToken = (
      token: unknown,
      commandKind: string,
    ):
      | { present: false }
      | { present: true; ok: false; status: number; body: Record<string, unknown> }
      | { present: true; ok: true; rec: PendingConfirmation } => {
      if (token === undefined || token === null) return { present: false };
      if (typeof token !== "string" || !token.trim()) {
        return {
          present: true,
          ok: false,
          status: 400,
          body: { error: "bad_request", refusal: "wrongType", detail: "confirmation_token must be a non-empty string" },
        };
      }
      const trimmed = token.trim();
      let rec: PendingConfirmation | undefined;
      for (const entry of pendingConfirmations.values()) {
        if (entry.token === trimmed) {
          rec = entry;
          break;
        }
      }
      if (!rec || rec.command_kind !== commandKind) {
        return {
          present: true,
          ok: false,
          status: 409,
          body: { error: "not_applied", refusal: "confirmationRequired", detail: "unknown or mismatched confirmation_token" },
        };
      }
      if (Date.now() > rec.expires_at_ms) {
        return {
          present: true,
          ok: false,
          status: 409,
          body: { error: "not_applied", refusal: "confirmationRequired", detail: "confirmation_token expired" },
        };
      }
      if (rec.status === "rejected" || rec.status === "consumed") {
        return {
          present: true,
          ok: false,
          status: 409,
          body: { error: "not_applied", refusal: "alreadyResolved", detail: `confirmation already ${rec.status}` },
        };
      }
      if (rec.actor_id && currentPrincipal && rec.actor_id !== currentPrincipal.principal_id && !principalMeetsRole(currentPrincipal, "admin")) {
        return {
          present: true,
          ok: false,
          status: 403,
          body: { error: "forbidden", refusal: "unauthorized", detail: "confirmation actor mismatch" },
        };
      }
      return { present: true, ok: true, rec };
    };


    if (url.pathname === "/v1/views/queue.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const pg = parsePagination(url.searchParams);
      if (!pg.ok) return sendJson(res, 400, headers, { error: "bad_request", view: "queue.v1", detail: pg.detail });

      const rawState = url.searchParams.get("state");
      const rawStatus = url.searchParams.get("status");
      const stateFilter = (rawState !== null ? rawState : (rawStatus ?? "")).trim().toLowerCase();
      const VALID_QUEUE_STATES = new Set(["ready", "held", "claimed", "blocked", "landed", "cancelled"]);
      if (stateFilter && !VALID_QUEUE_STATES.has(stateFilter)) {
        return sendJson(res, 400, headers, {
          error: "bad_request",
          view: "queue.v1",
          detail: "state must be ready, held, claimed, blocked, landed, or cancelled",
        });
      }

      const rawBlockKind = url.searchParams.get("block_kind");
      const blockKindFilter = rawBlockKind === null ? "" : rawBlockKind.trim();
      if (rawBlockKind !== null && blockKindFilter !== "" && !isSafeStewardIdent(blockKindFilter)) {
        return sendJson(res, 400, headers, {
          error: "bad_request",
          view: "queue.v1",
          detail: "block_kind must be a valid identifier",
        });
      }

      const cur = parseCursorParam(url.searchParams.get("cursor"));
      if (!cur.ok) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "queue.v1", detail: cur.detail });
      }

      if (project !== null && (!isNonEmptyParam(project) || !isSafeIdent(project.trim()))) {
        return sendJson(res, 400, headers, {
          error: "bad_request",
          view: "queue.v1",
          detail: "project must be a valid non-empty identifier",
        });
      }
      const projParam = (project ?? "").trim();

      const queueArgs = ["items-page", "--limit", "1000", "--offset", "0"];
      if (stateFilter) queueArgs.push("--status", stateFilter);
      if (pg.value.q) queueArgs.push("--q", pg.value.q);
      if (projParam) queueArgs.push("--project", projParam);

      const outcomesSql = `/* gateway_queue_outcomes */ select coalesce(jsonb_agg(jsonb_build_object(
  'msg_id', o.msg_id,
  'id', coalesce(nullif(a.message->>'id', ''), o.msg_id::text),
  'project', coalesce(nullif(o.body->>'project', ''), nullif(a.message->>'project', ''), ''),
  'outcome', o.body->>'outcome',
  'kind', o.body->>'kind',
  'at_us', floor(extract(epoch from o.at) * 1000000)::bigint
) order by o.at asc, o.msg_id asc), '[]'::jsonb)::text
from lung.outcome o
left join pgmq.a_pool a on a.msg_id = o.msg_id
where o.q = 'pool'
  and (nullif(:'project', '') is null or coalesce(nullif(o.body->>'project', ''), nullif(a.message->>'project', ''), '') = :'project')`;

      const backlogReadySql = `/* gateway_queue_backlog_ready */ select coalesce(jsonb_agg(jsonb_build_object(
  'key', it.slug,
  'row', jsonb_build_object(
    'id', it.slug,
    'project', coalesce(p.slug, s.slug, ''),
    'title', coalesce(it.title, ''),
    'class', 'impl',
    'priority', it.priority,
    'state', case
      when exists (
        select 1 from lung.item_deps d
        join lung.items di on di.item_id = d.depends_on_item_id
        where d.item_id = it.item_id and di.status <> 'landed'
      ) then 'held'
      else 'ready'
    end,
    'holder', null,
    'deps', coalesce((
      select jsonb_agg(di.slug order by di.slug)
      from lung.item_deps d join lung.items di on di.item_id = d.depends_on_item_id
      where d.item_id = it.item_id and di.status <> 'landed'
    ), '[]'::jsonb),
    'at', floor(extract(epoch from it.updated_at))::bigint,
    'wall_seconds', null,
    'spent_pico', null,
    'block_kind', null,
    'landed_sha', null
  )
) order by it.priority asc, it.updated_at desc), '[]'::jsonb)::text
from lung.items it
join lung.initiatives ini on ini.initiative_id = it.initiative_id
left join lung.projects p on p.project_id = it.project_id
left join lung.scopes s on s.project_id = it.project_id
where ini.status = 'active'
  and it.status = 'ready'
  and (nullif(:'project', '') is null or coalesce(p.slug, s.slug, '') = :'project')`;

      const [pageRes, outcomesRes, backlogReadyRes] = await Promise.all([
        runCachedView(queueArgs, refresh),
        runCachedPsql(
          JSON.stringify(["queue.v1:outcomes", projParam]),
          outcomesSql,
          [["project", projParam]],
          refresh,
        ),
        runCachedPsql(
          JSON.stringify(["queue.v1:backlog_ready", projParam]),
          backlogReadySql,
          [["project", projParam]],
          refresh,
        ).catch(() => ({ ok: false as const, code: 1, error: "optional" })),
      ]);
      if (!pageRes.ok) return failClosed(res, headers, "queue.v1", pageRes);
      if (!outcomesRes.ok) return failClosed(res, headers, "queue.v1", outcomesRes);

      const pageRaw = objOf(pageRes.json);
      const baseItems = arrOf(pageRaw.items);
      const seenIds = new Set(baseItems.map((e) => String(objOf(objOf(e).row).id ?? objOf(e).key ?? "")));
      const backlogReadyItems = backlogReadyRes.ok && Array.isArray(backlogReadyRes.json)
        ? backlogReadyRes.json.filter((e) => {
            const r = objOf(objOf(e).row);
            const id = String(r.id ?? "");
            if (!id || seenIds.has(id)) return false;
            if (pg.value.q) {
              const q = pg.value.q.toLowerCase();
              const hay = `${id} ${String(r.title ?? "")} ${String(r.project ?? "")}`.toLowerCase();
              if (!hay.includes(q)) return false;
            }
            return true;
          })
        : [];
      const rawItems = [...backlogReadyItems, ...baseItems];
      const rawOutcomes = arrOf(outcomesRes.json);

      // Build (at_us, msg_id) lookup by item id for cursor filtering on outcome-backed items.
      const outcomeCursorById = new Map<string, BlockDigestCursor>();
      for (const entry of rawOutcomes) {
        const o = objOf(entry);
        const oid = typeof o.id === "string" ? o.id : "";
        const msgId = typeof o.msg_id === "number" && Number.isInteger(o.msg_id) && o.msg_id >= 0 ? o.msg_id : null;
        const atUs = typeof o.at_us === "number" && Number.isInteger(o.at_us) && o.at_us >= 0 ? o.at_us : null;
        if (!oid || msgId === null || atUs === null) continue;
        const next: BlockDigestCursor = { at_us: atUs, msg_id: msgId };
        const prev = outcomeCursorById.get(oid);
        if (!prev || ltCursor(prev, next)) outcomeCursorById.set(oid, next);
      }

      const filteredItems = rawItems.filter((entry) => {
        const row = objOf(objOf(entry).row);
        const rowId = String(row.id ?? objOf(entry).key ?? "");
        const rowState = String(row.state ?? "");
        const rowBlockKind = typeof row.block_kind === "string" ? row.block_kind : "";
        // Exclude internal steward wake envelopes (outcome:steward:* / kind="steward") from the work queue view
        if (rowBlockKind === "steward" || rowId.startsWith("outcome:steward:") || rowId.startsWith("timer:steward:")) {
          return false;
        }
        if (stateFilter && rowState !== stateFilter) return false;
        if (blockKindFilter && rowBlockKind !== blockKindFilter) return false;
        if (cur.hasCursor) {
          const itemId = String(row.id ?? "");
          const oc = outcomeCursorById.get(itemId);
          if (oc) {
            if (!ltCursor(cur.value, oc)) return false;
          } else {
            const atSec = typeof row.at === "number" && Number.isFinite(row.at) && row.at >= 0 ? Math.floor(row.at) : 0;
            const fallbackCur: BlockDigestCursor = { at_us: atSec * 1_000_000, msg_id: Number.MAX_SAFE_INTEGER };
            if (!ltCursor(cur.value, fallbackCur)) return false;
          }
        }
        return true;
      });

      const total = filteredItems.length;
      const pagedItems = filteredItems.slice(pg.value.offset, pg.value.offset + pg.value.limit);
      const digest = computeBlockDigest(rawOutcomes, cur.value);
      const counts = { total, ready: 0, held: 0, claimed: 0, blocked: 0, landed: 0, cancelled: 0 };
      for (const entry of filteredItems) {
        const st = String(objOf(objOf(entry).row).state ?? "");
        if (st === "ready") counts.ready += 1;
        else if (st === "held") counts.held += 1;
        else if (st === "claimed") counts.claimed += 1;
        else if (st === "blocked") counts.blocked += 1;
        else if (st === "landed") counts.landed += 1;
        else if (st === "cancelled") counts.cancelled += 1;
      }
      const block_digest = {
        blocked: digest.blocked,
        landed: digest.landed,
        other: digest.other,
        skipped: digest.skipped,
        by_kind: digest.by_kind.map((k: { kind: string; count: number }) => ({ block_kind: k.kind, kind: k.kind, count: k.count })),
      };
      const cursorStr = cur.hasCursor ? `${cur.value.at_us}:${cur.value.msg_id}` : null;

      return sendJson(res, 200, headers, {
        view: "queue.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          items: pagedItems,
          total,
          limit: pg.value.limit,
          offset: pg.value.offset,
          cursor: cursorStr,
          next_cursor: digest.next_cursor ?? null,
          filters: {
            state: stateFilter || null,
            block_kind: blockKindFilter || null,
            cursor: cursorStr,
          },
          digest,
          block_digest,
          counts,
        },
      });
    }

    if (url.pathname === "/v1/views/fleet.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const pg = parsePagination(url.searchParams);
      if (!pg.ok) return sendJson(res, 400, headers, { error: "bad_request", view: "fleet.v1", detail: pg.detail });
      const pageArgs = ["items-page", "--limit", String(pg.value.limit), "--offset", String(pg.value.offset)];
      if (pg.value.status) pageArgs.push("--status", pg.value.status);
      if (pg.value.q) pageArgs.push("--q", pg.value.q);
      if (project) pageArgs.push("--project", project);
      const [pageRes, summaryRes] = await Promise.all([
        runCachedView(pageArgs, refresh),
        runCachedView(["today-summary", "--json"], refresh),
      ]);
      if (!pageRes.ok) return failClosed(res, headers, "fleet.v1", pageRes);
      if (!summaryRes.ok) return failClosed(res, headers, "fleet.v1", summaryRes);
      const pageRaw = objOf(pageRes.json);
      const sumRaw = objOf(summaryRes.json);
      const items = arrOf(pageRaw.items);
      const total = typeof pageRaw.total === "number" ? pageRaw.total : items.length;
      const portfolio = arrOf(sumRaw.portfolio);
      const workers = arrOf(sumRaw.in_flight).map((entry) => {
        const w = objOf(entry);
        const host = String(w.host ?? "");
        const item = String(w.item ?? "");
        const age = typeof w.age_seconds === "number" ? w.age_seconds : 0;
        return {
          key: item,
          row: {
            host,
            instance: item,
            item,
            phase: "claimed",
            spent_pico: null,
            since_seconds: age,
            idle_seconds: null,
          },
        };
      });
      const alerts = arrOf(sumRaw.recent_blocks).map((entry) => {
        const b = objOf(entry);
        const id = String(b.id ?? "");
        return {
          key: id,
          row: {
            kind: String(b.block_kind ?? "blocked"),
            subject: id,
            since: typeof b.at === "number" ? b.at : 0,
            title: String(b.title ?? ""),
            project: String(b.project ?? ""),
          },
        };
      });
      return sendJson(res, 200, headers, {
        view: "fleet.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          tenant,
          sections: { portfolio, workers, alerts, queue: items, trend: [], digest: [] },
          summary: { portfolio, alerts, trend: [], digest: [] },
          workers,
          items,
          total,
          limit: typeof pageRaw.limit === "number" ? pageRaw.limit : pg.value.limit,
          offset: typeof pageRaw.offset === "number" ? pageRaw.offset : pg.value.offset,
        },
      });
    }

    if (url.pathname === "/v1/views/today.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const r = await runCachedView(["today-summary", "--json"], refresh);
      if (!r.ok) return failClosed(res, headers, "today.v1", r);

      const raw = objOf(r.json);
      const active = typeof raw.active === "number" ? raw.active : 0;
      const idlePaused = typeof raw.idle_paused === "number" ? raw.idle_paused : 0;
      const totalSlots = typeof raw.total_slots === "number" ? raw.total_slots : null;
      const validFleetStatuses = new Set(["Running", "Hosts paused", "Blocked on dependencies", "Queue empty"]);
      const fleetStatus = typeof raw.fleet_status === "string" && validFleetStatuses.has(raw.fleet_status)
        ? raw.fleet_status
        : active > 0
          ? "Running"
          : idlePaused > 0
            ? "Hosts paused"
            : "Queue empty";
      const landed24h = typeof raw.landed_24h === "number" ? raw.landed_24h : 0;
      const blocked24h = typeof raw.blocked_24h === "number" ? raw.blocked_24h : 0;
      const spend24hPico = asBigIntPico(raw.spend_24h_pico);
      const openAsksCount = typeof raw.open_asks_count === "number" ? raw.open_asks_count : 0;
      const inFlight = arrOf(raw.in_flight).map((entry) => {
        const w = objOf(entry);
        const proj = typeof w.project === "string" && w.project.trim() ? w.project.trim() : null;
        return {
          host: String(w.host ?? ""),
          project: proj,
          item: String(w.item ?? ""),
          age_seconds: typeof w.age_seconds === "number" ? w.age_seconds : 0,
        };
      });
      const openAsks = arrOf(raw.open_asks).map((entry) => {
        const a = objOf(entry);
        return {
          kind: "ask" as const,
          id: String(a.id ?? ""),
          title: String(a.title ?? ""),
          reason_code: String(a.reason_code ?? ""),
          priority_rank: typeof a.priority_rank === "number" ? a.priority_rank : 999,
        };
      });
      const needsAttention = openAsks.slice(0, 10);
      const selfHealing = arrOf(raw.self_healing).map((entry) => {
        const s = objOf(entry);
        const kind = String(s.kind ?? "incident");
        if (kind === "auto_remediation") {
          return {
            kind: "auto_remediation" as const,
            item_id: String(s.item_id ?? ""),
            item_slug: typeof s.item_slug === "string" ? s.item_slug : null,
            item_title: typeof s.item_title === "string" ? s.item_title : null,
            supersedes_item_id: typeof s.supersedes_item_id === "string" ? s.supersedes_item_id : null,
            supersedes_item_slug: typeof s.supersedes_item_slug === "string" ? s.supersedes_item_slug : null,
            supersedes_item_title: typeof s.supersedes_item_title === "string" ? s.supersedes_item_title : null,
            resolved_by_item_id: typeof s.resolved_by_item_id === "string" ? s.resolved_by_item_id : null,
            resolved_by_commit: typeof s.resolved_by_commit === "string" ? s.resolved_by_commit : null,
            remediation_note: String(s.remediation_note ?? ""),
            status: String(s.status ?? "remediated"),
            at: typeof s.at === "number" ? s.at : 0,
          };
        }
        return {
          kind: "incident" as const,
          incident_id: String(s.incident_id ?? ""),
          pattern_key: String(s.pattern_key ?? ""),
          title: String(s.title ?? ""),
          status: String(s.status ?? "open"),
          occurrence_count: typeof s.occurrence_count === "number" ? s.occurrence_count : 1,
          fix_item_id: typeof s.fix_item_id === "string" ? s.fix_item_id : null,
          resolved_by_commit: typeof s.resolved_by_commit === "string" ? s.resolved_by_commit : null,
          at: typeof s.at === "number" ? s.at : 0,
        };
      });

      return sendJson(res, 200, headers, {
        view: "today.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          kpis: {
            fleet: { active, idle_paused: idlePaused, total_slots: totalSlots, status: fleetStatus },
            finished_24h: { landed: landed24h, blocked: blocked24h },
            needs_you: openAsksCount,
            spend_24h_usd: formatPicoUsd(spend24hPico),
            spend_24h_pico: spend24hPico.toString(),
          },
          needs_attention: needsAttention,
          self_healing: selfHealing,
          in_flight: inFlight,
        },
      });
    }

    if (url.pathname === "/v1/views/costs.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const rawWindowStart = url.searchParams.get("window_start_s");
      const rawWindowLen = url.searchParams.get("window_len_s");
      let windowLenS = 86400;
      if (rawWindowLen !== null && rawWindowLen.trim() !== "") {
        const s = rawWindowLen.trim();
        if (!/^[0-9]+$/.test(s)) {
          return sendJson(res, 400, headers, { error: "bad_request", view: "costs.v1", detail: "window_len_s must be a positive integer" });
        }
        const n = Number(s);
        if (!Number.isSafeInteger(n) || n <= 0) {
          return sendJson(res, 400, headers, { error: "bad_request", view: "costs.v1", detail: "window_len_s must be a positive integer" });
        }
        windowLenS = n;
      }
      const nowS = Math.floor(nowMs / 1000);
      let windowStartS = Math.max(0, nowS - windowLenS);
      const hasExplicitStart = rawWindowStart !== null && rawWindowStart.trim() !== "";
      if (hasExplicitStart) {
        const s = rawWindowStart.trim();
        if (!/^[0-9]+$/.test(s)) {
          return sendJson(res, 400, headers, { error: "bad_request", view: "costs.v1", detail: "window_start_s must be a non-negative integer" });
        }
        const n = Number(s);
        if (!Number.isSafeInteger(n)) {
          return sendJson(res, 400, headers, { error: "bad_request", view: "costs.v1", detail: "window_start_s out of range" });
        }
        windowStartS = n;
      }
      const windowEndS = windowStartS + windowLenS;
      const projParam = (project ?? "").trim();
      const sql = `with cost_rows as (
  select
    coalesce(nullif(o.body->>'project', ''), nullif(a.message->>'project', ''), '(unassigned)') as project,
    coalesce(
      nullif(o.body->>'routeClass', ''),
      nullif(o.body->>'route_class', ''),
      nullif(o.body->'route'->>'class', ''),
      nullif(a.message->>'route_class', ''),
      'unrouted'
    ) as route_class,
    ((o.body->>'spentPico') ~ '^[0-9]+$') as is_priced,
    case when (o.body->>'spentPico') ~ '^[0-9]+$' then (o.body->>'spentPico')::numeric else 0 end as spent_num
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool'
    and extract(epoch from o.at) >= :'window_start_s'::bigint
    and extract(epoch from o.at) < :'window_end_s'::bigint
),
filtered_rows as (
  select *
  from cost_rows
  where nullif(:'project', '') is null or project = :'project'
)
select jsonb_build_object(
  'window_start_s', :'window_start_s'::bigint,
  'window_end_s', :'window_end_s'::bigint,
  'window_len_s', :'window_len_s'::bigint,
  'total_spend_pico', coalesce((select sum(spent_num) from filtered_rows), 0)::text,
  'run_count', (select count(*)::int from filtered_rows),
  'priced_count', (select count(*) filter (where is_priced)::int from filtered_rows),
  'unpriced_count', (select count(*) filter (where not is_priced)::int from filtered_rows),
  'by_project', coalesce((
    select jsonb_agg(jsonb_build_object(
      'project', sp.project,
      'count', sp.cnt,
      'unpriced_count', sp.unpriced_cnt,
      'spent_pico', sp.spent::text
    ) order by sp.spent desc, sp.project asc)
    from (
      select
        project,
        count(*)::int as cnt,
        count(*) filter (where not is_priced)::int as unpriced_cnt,
        sum(spent_num) as spent
      from filtered_rows
      group by project
    ) sp
  ), '[]'::jsonb),
  'by_route_class', coalesce((
    select jsonb_agg(jsonb_build_object(
      'route_class', sr.route_class,
      'count', sr.cnt,
      'unpriced_count', sr.unpriced_cnt,
      'spent_pico', sr.spent::text
    ) order by sr.spent desc, sr.route_class asc)
    from (
      select
        route_class,
        count(*)::int as cnt,
        count(*) filter (where not is_priced)::int as unpriced_cnt,
        sum(spent_num) as spent
      from filtered_rows
      group by route_class
    ) sr
  ), '[]'::jsonb),
  'by_project_and_route_class', coalesce((
    select jsonb_agg(jsonb_build_object(
      'project', spr.project,
      'route_class', spr.route_class,
      'count', spr.cnt,
      'unpriced_count', spr.unpriced_cnt,
      'spent_pico', spr.spent::text
    ) order by spr.spent desc, spr.project asc, spr.route_class asc)
    from (
      select
        project,
        route_class,
        count(*)::int as cnt,
        count(*) filter (where not is_priced)::int as unpriced_cnt,
        sum(spent_num) as spent
      from filtered_rows
      group by project, route_class
    ) spr
  ), '[]'::jsonb)
)::text`;
      const cacheKey = hasExplicitStart
        ? JSON.stringify(["costs.v1", projParam, windowStartS, windowLenS])
        : JSON.stringify(["costs.v1", projParam, "rolling", windowLenS]);
      const r = await runCachedPsql(
        cacheKey,
        sql,
        [
          ["project", projParam],
          ["window_start_s", String(windowStartS)],
          ["window_end_s", String(windowEndS)],
          ["window_len_s", String(windowLenS)],
        ],
        refresh,
      );
      if (!r.ok) return failClosed(res, headers, "costs.v1", r);
      const raw = objOf(r.json);
      const totalSpendPico = asBigIntPico(raw.total_spend_pico);
      const byProject = arrOf(raw.by_project).map((entry) => {
        const s = objOf(entry);
        const sp = asBigIntPico(s.spent_pico);
        return {
          project: String(s.project ?? "(unassigned)"),
          count: typeof s.count === "number" ? s.count : 0,
          unpriced_count: typeof s.unpriced_count === "number" ? s.unpriced_count : 0,
          spent_pico: sp.toString(),
          spent_usd: formatPicoUsd(sp),
        };
      });
      const byRouteClass = arrOf(raw.by_route_class).map((entry) => {
        const s = objOf(entry);
        const sp = asBigIntPico(s.spent_pico);
        return {
          route_class: String(s.route_class ?? "unrouted"),
          count: typeof s.count === "number" ? s.count : 0,
          unpriced_count: typeof s.unpriced_count === "number" ? s.unpriced_count : 0,
          spent_pico: sp.toString(),
          spent_usd: formatPicoUsd(sp),
        };
      });
      const byProjectAndRouteClass = arrOf(raw.by_project_and_route_class).map((entry) => {
        const s = objOf(entry);
        const sp = asBigIntPico(s.spent_pico);
        return {
          project: String(s.project ?? "(unassigned)"),
          route_class: String(s.route_class ?? "unrouted"),
          count: typeof s.count === "number" ? s.count : 0,
          unpriced_count: typeof s.unpriced_count === "number" ? s.unpriced_count : 0,
          spent_pico: sp.toString(),
          spent_usd: formatPicoUsd(sp),
        };
      });
      return sendJson(res, 200, headers, {
        view: "costs.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          window_start_s: typeof raw.window_start_s === "number" ? raw.window_start_s : windowStartS,
          window_end_s: typeof raw.window_end_s === "number" ? raw.window_end_s : windowEndS,
          window_len_s: typeof raw.window_len_s === "number" ? raw.window_len_s : windowLenS,
          total_spend_pico: totalSpendPico.toString(),
          total_spend_usd: formatPicoUsd(totalSpendPico),
          run_count: typeof raw.run_count === "number" ? raw.run_count : 0,
          priced_count: typeof raw.priced_count === "number" ? raw.priced_count : 0,
          unpriced_count: typeof raw.unpriced_count === "number" ? raw.unpriced_count : 0,
          by_project: byProject,
          by_route_class: byRouteClass,
          by_project_and_route_class: byProjectAndRouteClass,
        },
      });
    }

    if (url.pathname === "/v1/views/health.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const win = parseWindowParams(url.searchParams, nowMs);
      if (!win.ok) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "health.v1", detail: win.detail });
      }
      const { windowStartS, windowEndS, windowLenS, hasExplicitStart } = win.value;
      const projParam = (project ?? "").trim();
      const sql = `with health_rows as (
  select
    floor(extract(epoch from o.at))::bigint as tick,
    coalesce(o.host, '') as host,
    coalesce(nullif(o.body->>'project', ''), nullif(a.message->>'project', ''), '') as project,
    a.message->>'kind' as message_kind,
    o.body->>'outcome' as outcome,
    nullif(o.body->>'kind', '') as kind,
    case when (o.body->>'spentPico') ~ '^[0-9]+$' then o.body->>'spentPico' else null end as spent_pico,
    case when (o.body->>'wallS') ~ '^[0-9]+$' then (o.body->>'wallS')::bigint else null end as wall_s,
    case when (o.body->>'rounds') ~ '^[0-9]+$' then (o.body->>'rounds')::bigint else null end as rounds,
    case when (o.body->>'calls') ~ '^[0-9]+$' then (o.body->>'calls')::bigint else null end as calls,
    case when (o.body->>'promptTokens') ~ '^[0-9]+$' then (o.body->>'promptTokens')::bigint else null end as prompt_tokens,
    case when (o.body->>'cachedTokens') ~ '^[0-9]+$' then (o.body->>'cachedTokens')::bigint else null end as cached_tokens
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool'
    and extract(epoch from o.at) >= :'window_start_s'::bigint
    and extract(epoch from o.at) < :'window_end_s'::bigint
)
select coalesce(jsonb_agg(jsonb_build_object(
  'tick', hr.tick,
  'message_kind', hr.message_kind,
  'host', hr.host,
  'project', hr.project,
  'outcome', hr.outcome,
  'kind', hr.kind,
  'spent_pico', hr.spent_pico,
  'wall_s', hr.wall_s,
  'rounds', hr.rounds,
  'calls', hr.calls,
  'prompt_tokens', hr.prompt_tokens,
  'cached_tokens', hr.cached_tokens
)), '[]'::jsonb)::text
from health_rows hr
where nullif(:'project', '') is null or hr.project = :'project'`;
      const cacheKey = hasExplicitStart
        ? JSON.stringify(["health.v1", projParam, windowStartS, windowLenS])
        : JSON.stringify(["health.v1", projParam, "rolling", windowLenS]);
      const r = await runCachedPsql(
        cacheKey,
        sql,
        [
          ["project", projParam],
          ["window_start_s", String(windowStartS)],
          ["window_end_s", String(windowEndS)],
        ],
        refresh,
      );
      if (!r.ok) return failClosed(res, headers, "health.v1", r);
      const report = await runLungQueue(cfg.lungQueueBin,
        ["health", "--rows", String(windowStartS), String(windowLenS)], true, JSON.stringify(r.json ?? null));
      if (!report.ok) return failClosed(res, headers, "health.v1", report);
      const data = report.json;
      return sendJson(res, 200, headers, {
        view: "health.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data,
      });
    }

    if (url.pathname === "/v1/views/kpi-detail.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const kindParam = (url.searchParams.get("kind") ?? "").trim().toLowerCase();
      if (kindParam !== "landed" && kindParam !== "blocked" && kindParam !== "cost") {
        return sendJson(res, 400, headers, { error: "bad_request", view: "kpi-detail.v1", detail: "kind must be landed, blocked, or cost" });
      }
      const sql = `with out_24h as (
  select
    o.msg_id,
    o.host,
    floor(extract(epoch from o.at))::bigint as at,
    o.body,
    a.message as archived_message,
    coalesce(nullif(a.message->>'id', ''), o.msg_id::text) as item_id_txt,
    coalesce(nullif(o.body->>'project', ''), nullif(a.message->>'project', ''), '(unassigned)') as project,
    coalesce(nullif(a.message->>'goal', ''), nullif(o.body->>'goal', ''), '') as msg_goal,
    coalesce(nullif(a.message->>'initiative', ''), nullif(o.body->>'initiative', ''), '') as msg_ini,
    coalesce(
      nullif(a.message->>'title', ''),
      split_part(coalesce(nullif(o.body->>'what', ''), nullif(o.body->>'intent', ''), a.message->>'intent', ''), E'\n', 1)
    ) as title,
    coalesce(nullif(o.body->>'outcome', ''), 'unknown') as outcome,
    coalesce(nullif(o.body->>'kind', ''), nullif(o.body->>'outcome', ''), 'unknown') as outcome_kind,
    case when o.body->>'outcome' = 'landed' then nullif(o.body->>'landedSha', '') else null end as landed_sha,
    case when (o.body->>'spentPico') ~ '^[0-9]+$' then (o.body->>'spentPico')::numeric else 0 end as spent_num,
    case when (o.body->>'spentPico') ~ '^[0-9]+$' then o.body->>'spentPico' else null end as spent_pico,
    case when (o.body->>'wallS') ~ '^[0-9]+$' then (o.body->>'wallS')::bigint else null end as wall_seconds
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool'
    and o.at >= now() - interval '24 hours'
),
out_enriched as (
  select
    o.*,
    coalesce(
      nullif(o.msg_goal, ''),
      (select g.slug from lung.items it join lung.initiatives i on i.initiative_id = it.initiative_id join lung.goals g on g.goal_id = i.goal_id where it.item_id::text = o.item_id_txt or it.slug = o.item_id_txt limit 1),
      (select g.slug from lung.initiatives i join lung.goals g on g.goal_id = i.goal_id where o.msg_ini <> '' and i.slug = o.msg_ini limit 1),
      'unassigned'
    ) as goal_slug,
    (
      select io.incident_id::text
      from lung.incident_occurrences io
      where (io.q = 'pool' and io.msg_id = o.msg_id) or io.item_id = o.item_id_txt
      order by io.created_at desc
      limit 1
    ) as incident_id,
    exists (
      select 1 from lung.item_lineage il
      where il.supersedes_item_id::text = o.item_id_txt
         or (il.item_id::text = o.item_id_txt and (il.resolved_by_item_id is not null or il.resolved_by_commit is not null))
    ) as is_superseded,
    exists (
      select 1 from lung.incident_occurrences io
      join lung.incidents inc on inc.incident_id = io.incident_id
      where ((io.q = 'pool' and io.msg_id = o.msg_id) or io.item_id = o.item_id_txt)
        and inc.status in ('investigating', 'fix_queued', 'resolved')
    ) as is_incident_handled
  from out_24h o
),
landed_rows as (
  select * from out_enriched where outcome = 'landed' order by at desc, msg_id desc
),
blocked_rows as (
  select * from out_enriched
  where outcome in ('blocked', 'needsClarification')
    and coalesce(outcome_kind, '') <> 'steward'
    and not is_superseded
    and not is_incident_handled
  order by at desc, msg_id desc
)
select jsonb_build_object(
  'kind', :'kind',
  'items', case
    when :'kind' = 'landed' then coalesce((
      select jsonb_agg(jsonb_build_object(
        'id', r.item_id_txt,
        'project', r.project,
        'goal', r.goal_slug,
        'title', r.title,
        'host', r.host,
        'outcome', r.outcome,
        'outcome_kind', r.outcome_kind,
        'landed_sha', r.landed_sha,
        'spent_pico', r.spent_pico,
        'wall_seconds', r.wall_seconds,
        'at', r.at,
        'incident_id', r.incident_id
      )) from landed_rows r
    ), '[]'::jsonb)
    when :'kind' = 'blocked' then coalesce((
      select jsonb_agg(jsonb_build_object(
        'id', r.item_id_txt,
        'project', r.project,
        'goal', r.goal_slug,
        'title', r.title,
        'host', r.host,
        'outcome', r.outcome,
        'outcome_kind', r.outcome_kind,
        'landed_sha', r.landed_sha,
        'spent_pico', r.spent_pico,
        'wall_seconds', r.wall_seconds,
        'at', r.at,
        'incident_id', r.incident_id
      )) from blocked_rows r
    ), '[]'::jsonb)
    else '[]'::jsonb
  end,
  'failure_kinds', case
    when :'kind' = 'blocked' then coalesce((
      select jsonb_agg(jsonb_build_object(
        'kind', fk.outcome_kind,
        'count', fk.cnt
      ) order by fk.cnt desc, fk.outcome_kind asc)
      from (
        select outcome_kind, count(*)::int as cnt
        from blocked_rows
        group by outcome_kind
      ) fk
    ), '[]'::jsonb)
    else '[]'::jsonb
  end,
  'total_spend_pico', coalesce((select sum(spent_num) from out_enriched), 0)::text,
  'spend_by_project', case
    when :'kind' = 'cost' then coalesce((
      select jsonb_agg(jsonb_build_object(
        'key', sp.project,
        'count', sp.cnt,
        'spent_pico', sp.spent::text
      ) order by sp.spent desc, sp.project asc)
      from (
        select project, count(*)::int as cnt, sum(spent_num) as spent
        from out_enriched
        where spent_num > 0
        group by project
      ) sp
    ), '[]'::jsonb)
    else '[]'::jsonb
  end,
  'spend_by_goal', case
    when :'kind' = 'cost' then coalesce((
      select jsonb_agg(jsonb_build_object(
        'key', sg.goal_slug,
        'count', sg.cnt,
        'spent_pico', sg.spent::text
      ) order by sg.spent desc, sg.goal_slug asc)
      from (
        select goal_slug, count(*)::int as cnt, sum(spent_num) as spent
        from out_enriched
        where spent_num > 0
        group by goal_slug
      ) sg
    ), '[]'::jsonb)
    else '[]'::jsonb
  end,
  'spend_by_outcome', case
    when :'kind' = 'cost' then coalesce((
      select jsonb_agg(jsonb_build_object(
        'key', so.outcome_kind,
        'outcome', so.outcome,
        'count', so.cnt,
        'spent_pico', so.spent::text
      ) order by so.spent desc, so.outcome asc, so.outcome_kind asc)
      from (
        select outcome, outcome_kind, count(*)::int as cnt, sum(spent_num) as spent
        from out_enriched
        where spent_num > 0
        group by outcome, outcome_kind
      ) so
    ), '[]'::jsonb)
    else '[]'::jsonb
  end
)::text`;
      const r = await runCachedPsql(JSON.stringify(["kpi-detail.v1", kindParam]), sql, [["kind", kindParam]], refresh);
      if (!r.ok) return failClosed(res, headers, "kpi-detail.v1", r);
      const raw = objOf(r.json);
      const totalSpendPico = asBigIntPico(raw.total_spend_pico);
      const items = arrOf(raw.items).map((entry) => {
        const it = objOf(entry);
        const sp = it.spent_pico == null ? null : asBigIntPico(it.spent_pico);
        return {
          id: String(it.id ?? ""),
          project: String(it.project ?? ""),
          goal: String(it.goal ?? ""),
          title: String(it.title ?? ""),
          host: String(it.host ?? ""),
          outcome: String(it.outcome ?? ""),
          outcome_kind: String(it.outcome_kind ?? ""),
          landed_sha: typeof it.landed_sha === "string" && it.landed_sha ? it.landed_sha : null,
          spent_pico: sp !== null ? sp.toString() : null,
          spent_usd: sp !== null ? formatPicoUsd(sp) : "—",
          wall_seconds: typeof it.wall_seconds === "number" ? it.wall_seconds : null,
          at: typeof it.at === "number" ? it.at : 0,
          incident_id: typeof it.incident_id === "string" && it.incident_id ? it.incident_id : null,
        };
      });
      const failureKinds = arrOf(raw.failure_kinds).map((entry) => {
        const fk = objOf(entry);
        return {
          kind: String(fk.kind ?? "unknown"),
          count: typeof fk.count === "number" ? fk.count : 0,
        };
      });
      const mapSpendRows = (arr: unknown[], withOutcome = false) =>
        arrOf(arr).map((entry) => {
          const s = objOf(entry);
          const sp = asBigIntPico(s.spent_pico);
          return {
            key: String(s.key ?? ""),
            ...(withOutcome ? { outcome: String(s.outcome ?? "") } : {}),
            count: typeof s.count === "number" ? s.count : 0,
            spent_pico: sp.toString(),
            spent_usd: formatPicoUsd(sp),
          };
        });
      return sendJson(res, 200, headers, {
        view: "kpi-detail.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          kind: kindParam,
          items,
          failure_kinds: failureKinds,
          total_spend_pico: totalSpendPico.toString(),
          total_spend_usd: formatPicoUsd(totalSpendPico),
          spend_by_project: mapSpendRows(arrOf(raw.spend_by_project)),
          spend_by_goal: mapSpendRows(arrOf(raw.spend_by_goal)),
          spend_by_outcome: mapSpendRows(arrOf(raw.spend_by_outcome), true),
        },
      });
    }

    if (url.pathname === "/v1/views/register.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const r = await runCachedView(["register", "--json"], refresh);
      if (!r.ok) return failClosed(res, headers, "register.v1", r);
      const env = r.json as Record<string, unknown>;
      return sendJson(res, 200, headers, {
        ...env,
        view: "register.v1",
        tenant: env.tenant ?? tenant,
        project: env.project ?? project ?? null,
        as_of_ms: env.as_of_ms ?? nowMs,
        freshness: env.freshness ?? "live",
      });
    }

    if (url.pathname === "/v1/views/decisions.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const r = await runCachedView(["register", "--json"], refresh);
      if (!r.ok) return failClosed(res, headers, "decisions.v1", r);
      const env = r.json as { data?: { open_asks?: unknown[] }; tenant?: string | null; project?: string | null; as_of_ms?: number | null; freshness?: string };
      return sendJson(res, 200, headers, {
        view: "decisions.v1",
        tenant: env.tenant ?? tenant,
        project: env.project ?? project ?? null,
        as_of_ms: env.as_of_ms ?? nowMs,
        freshness: env.freshness ?? "live",
        data: { open_asks: env.data?.open_asks ?? [] },
      });
    }

    if (url.pathname === "/v1/views/decisions-log.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const pg = parsePagination(url.searchParams);
      if (!pg.ok) return sendJson(res, 400, headers, { error: "bad_request", view: "decisions-log.v1", detail: pg.detail });
      const args = project ? ["decisions", "--json", project] : ["decisions", "--json"];
      const r = await runCachedView(args, refresh);
      if (!r.ok) return failClosed(res, headers, "decisions-log.v1", r);
      const env = r.json as { data?: { decisions?: unknown[] }; tenant?: string | null; project?: string | null; as_of_ms?: number | null; freshness?: string };
      const allDecisions = arrOf(env.data?.decisions);
      const filtered = allDecisions.filter((entry) => {
        const d = objOf(entry);
        if (pg.value.status && String(d.status ?? "").toLowerCase() !== pg.value.status) return false;
        if (pg.value.q) {
          const areas = arrOf(d.areas).map((a) => String(a ?? "")).join(" ");
          const hay = `${String(d.title ?? "")} ${String(d.decision_number ?? "")} ${areas}`.toLowerCase();
          if (!hay.includes(pg.value.q)) return false;
        }
        return true;
      });
      const total = filtered.length;
      const items = filtered.slice(pg.value.offset, pg.value.offset + pg.value.limit);
      const askRes = await runCachedPsql(
        JSON.stringify(["decisions-log.v1:answered_asks", project ?? ""]),
        `select coalesce(jsonb_agg(jsonb_build_object(
          'ask_id', a.ask_id::text,
          'question', a.question,
          'reason_code', a.reason_code,
          'choice', coalesce(aa.choice, 'answered'),
          'note', coalesce(aa.note, ''),
          'responder_name', pr.display_name,
          'answered_at', coalesce(aa.answered_at, a.updated_at)
        ) order by coalesce(aa.answered_at, a.updated_at) desc), '[]'::jsonb)::text
        from lung.asks a
        left join lung.ask_answers aa on aa.answer_id = a.current_answer_id
        left join lung.principals pr on pr.principal_id = aa.responder_principal_id
        where a.status = 'answered' and a.current_answer_id is not null`,
        [],
        refresh
      );
      const answeredAsks = askRes.ok && Array.isArray(askRes.json) ? askRes.json : [];
      return sendJson(res, 200, headers, {
        view: "decisions-log.v1",
        tenant: env.tenant ?? tenant,
        project: env.project ?? project ?? null,
        as_of_ms: env.as_of_ms ?? nowMs,
        freshness: env.freshness ?? "live",
        data: {
          decisions: items,
          items,
          answered_asks: answeredAsks,
          total,
          limit: pg.value.limit,
          offset: pg.value.offset,
        },
      });
    }

    if (url.pathname === "/v1/views/providers.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const args = project ? ["providers", project] : ["providers"];
      const r = await runCachedView(args, refresh);
      if (!r.ok) return failClosed(res, headers, "providers.v1", r);
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/views/holds.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const rawScope = url.searchParams.get("scope");
      const scopeFilter = rawScope === null ? "" : rawScope.trim();
      if (rawScope !== null && scopeFilter !== "fleet" && scopeFilter !== "project" && scopeFilter !== "item" && scopeFilter !== "away") {
        return sendJson(res, 400, headers, { error: "bad_request", view: "holds.v1", detail: "scope must be fleet, project, item, or away" });
      }
      const rawTargetId = url.searchParams.get("target_id");
      const targetFilter = rawTargetId === null ? "" : rawTargetId.trim();
      if (rawTargetId !== null && (!isNonEmptyParam(targetFilter) || !isSafeStewardIdent(targetFilter))) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "holds.v1", detail: "target_id must be a valid non-empty identifier" });
      }
      const projParam = (project ?? "").trim();
      const tenantId = currentPrincipal ? currentPrincipal.tenant_id : "00000000-0000-0000-0000-000000000000";
      const sql = `select coalesce(jsonb_agg(jsonb_build_object(
  'hold_id', h.hold_id::text,
  'tenant_id', h.tenant_id::text,
  'scope_type', h.scope_type,
  'target_id', h.target_id,
  'active', h.active,
  'reason', h.reason,
  'expires_at_epoch_s', case when h.expires_at is null then null else floor(extract(epoch from h.expires_at))::bigint end,
  'expires_at', case when h.expires_at is null then null else to_char(h.expires_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"') end,
  'created_by', h.created_by::text,
  'created_at', to_char(h.created_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
  'updated_at', to_char(h.updated_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"')
) order by h.created_at desc, h.hold_id asc), '[]'::jsonb)::text
from lung.holds h
where h.tenant_id = :'tenant_id'::uuid
  and h.active = true
  and (h.expires_at is null or h.expires_at > now())
  and h.scope_type in ('fleet', 'project', 'item', 'away')
  and (nullif(:'scope', '') is null or h.scope_type = :'scope')
  and (nullif(:'target_id', '') is null or h.target_id = :'target_id')
  and (
    nullif(:'project', '') is null
    or h.scope_type in ('fleet', 'away')
    or (h.scope_type = 'project' and h.target_id = :'project')
    or (h.scope_type = 'item' and exists (
      select 1 from lung.items it
      join lung.projects pr on pr.project_id = it.project_id
      where (it.item_id::text = h.target_id or it.slug = h.target_id)
        and (pr.slug = :'project' or pr.project_id::text = :'project')
    ))
  )`;
      const r = await runCachedPsql(
        JSON.stringify(["holds.v1", tenantId, scopeFilter, targetFilter, projParam]),
        sql,
        [
          ["tenant_id", tenantId],
          ["scope", scopeFilter],
          ["target_id", targetFilter],
          ["project", projParam],
        ],
        refresh,
      );
      if (!r.ok) return failClosed(res, headers, "holds.v1", r);
      const holds = arrOf(r.json).map((entry) => {
        const h = objOf(entry);
        return {
          hold_id: String(h.hold_id ?? ""),
          tenant_id: String(h.tenant_id ?? tenantId),
          scope_type: String(h.scope_type ?? ""),
          target_id: String(h.target_id ?? ""),
          active: Boolean(h.active ?? true),
          reason: String(h.reason ?? ""),
          expires_at_epoch_s: typeof h.expires_at_epoch_s === "number" ? h.expires_at_epoch_s : null,
          expires_at: typeof h.expires_at === "string" && h.expires_at ? h.expires_at : null,
          created_by: String(h.created_by ?? ""),
          created_at: typeof h.created_at === "string" && h.created_at ? h.created_at : null,
          updated_at: typeof h.updated_at === "string" && h.updated_at ? h.updated_at : null,
        };
      });
      const fleetHolds = holds.filter((h) => h.scope_type === "fleet");
      const projectHolds = holds.filter((h) => h.scope_type === "project");
      const itemHolds = holds.filter((h) => h.scope_type === "item");
      const awayHolds = holds.filter((h) => h.scope_type === "away");
      return sendJson(res, 200, headers, {
        view: "holds.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          holds,
          fleet_held: fleetHolds.length > 0,
          away: awayHolds.length > 0,
          fleet_hold: fleetHolds[0] ?? null,
          away_hold: awayHolds[0] ?? null,
          project_holds: projectHolds,
          item_holds: itemHolds,
          counts: {
            total: holds.length,
            fleet: fleetHolds.length,
            project: projectHolds.length,
            item: itemHolds.length,
            away: awayHolds.length,
          },
        },
      });
    }


    if (url.pathname === "/v1/views/backlog.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const rawProj = project === null ? "" : project.trim();
      if (project !== null && (!isNonEmptyParam(rawProj) || !isSafeIdent(rawProj))) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "backlog.v1", detail: "project must be a valid non-empty identifier" });
      }
      const sql = `with project_lookup as (
  select
    p.project_id,
    p.slug as project_slug
  from lung.projects p
  where nullif(:'project', '') is null or p.slug = :'project' or p.project_id::text = :'project'
),
live_q as (
  select
    q.msg_id,
    coalesce(nullif(q.message->>'id', ''), q.msg_id::text) as msg_key,
    h.host,
    q.vt,
    case
      when q.vt > clock_timestamp() and h.host is not null then 'claimed'
      when q.vt > clock_timestamp() then 'claimed'
      else 'queued'
    end as queue_state
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
),
active_item_holds as (
  select distinct hd.target_id
  from lung.holds hd
  where hd.active = true
    and (hd.expires_at is null or hd.expires_at > now())
    and hd.scope_type = 'item'
),
raw_items as (
  select
    it.item_id,
    it.project_id,
    it.initiative_id,
    it.slug,
    split_part(it.title, E'\n', 1) as title,
    it.status as db_status,
    it.priority,
    coalesce(to_jsonb(it.files), '[]'::jsonb) as files,
    ini.slug as initiative_slug,
    ini.title as initiative_title,
    coalesce(
      (select p.slug from lung.projects p where p.project_id = it.project_id limit 1),
      (select h.payload->>'project' from lung.project_provider_history h where h.project_id = it.project_id order by h.recorded_at desc, h.version desc limit 1)
    ) as project_slug,
    (select lq.host from live_q lq where lq.msg_key in (it.item_id::text, it.slug) order by (lq.queue_state = 'claimed') desc, lq.msg_id desc limit 1) as holder,
    (select lq.queue_state from live_q lq where lq.msg_key in (it.item_id::text, it.slug) order by (lq.queue_state = 'claimed') desc, lq.msg_id desc limit 1) as queue_state,
    exists (select 1 from active_item_holds aih where aih.target_id in (it.item_id::text, it.slug)) as is_held
  from lung.items it
  left join lung.initiatives ini on ini.initiative_id = it.initiative_id
),
filtered_items as (
  select
    ri.*,
    case
      when ri.is_held and ri.db_status not in ('landed', 'cancelled') then 'held'
      when ri.queue_state = 'claimed' and ri.db_status not in ('landed', 'cancelled') then 'claimed'
      when ri.queue_state = 'queued' and ri.db_status in ('draft', 'ready') then 'queued'
      else ri.db_status
    end as effective_status
  from raw_items ri
  where nullif(:'project', '') is null
     or ri.project_slug = :'project'
     or ri.project_id::text = :'project'
     or exists (select 1 from project_lookup pl where pl.project_id = ri.project_id)
),
edges_raw as (
  select
    d.item_id,
    d.depends_on_item_id
  from lung.item_deps d
  join filtered_items dst on dst.item_id = d.item_id
  join filtered_items src on src.item_id = d.depends_on_item_id
),
enriched_items as (
  select
    fi.*,
    coalesce((
      select jsonb_agg(dep.slug order by dep.priority asc, dep.slug asc)
      from edges_raw e
      join filtered_items dep on dep.item_id = e.depends_on_item_id
      where e.item_id = fi.item_id
    ), '[]'::jsonb) as deps,
    coalesce((
      select jsonb_agg(dep.slug order by dep.priority asc, dep.slug asc)
      from edges_raw e
      join filtered_items dep on dep.item_id = e.depends_on_item_id
      where e.item_id = fi.item_id and dep.effective_status <> 'landed'
    ), '[]'::jsonb) as unmet_deps,
    coalesce((
      select jsonb_agg(ds.slug order by ds.priority asc, ds.slug asc)
      from edges_raw e
      join filtered_items ds on ds.item_id = e.item_id
      where e.depends_on_item_id = fi.item_id
    ), '[]'::jsonb) as dependents,
    coalesce((
      select jsonb_agg(jsonb_build_object(
        'item_id', dep.item_id::text,
        'slug', dep.slug,
        'title', dep.title,
        'status', dep.effective_status
      ) order by dep.priority asc, dep.slug asc)
      from edges_raw e
      join filtered_items dep on dep.item_id = e.depends_on_item_id
      where e.item_id = fi.item_id
    ), '[]'::jsonb) as rests_on,
    coalesce((
      select jsonb_agg(jsonb_build_object(
        'item_id', ds.item_id::text,
        'slug', ds.slug,
        'title', ds.title,
        'status', ds.effective_status
      ) order by ds.priority asc, ds.slug asc)
      from edges_raw e
      join filtered_items ds on ds.item_id = e.item_id
      where e.depends_on_item_id = fi.item_id
    ), '[]'::jsonb) as unlocks
  from filtered_items fi
)
select jsonb_build_object(
  'project', nullif(:'project', ''),
  'items', coalesce((
    select jsonb_agg(jsonb_build_object(
      'item_id', ei.item_id::text,
      'slug', ei.slug,
      'title', ei.title,
      'status', ei.effective_status,
      'priority', ei.priority,
      'files', ei.files,
      'deps', ei.deps,
      'unmet_deps', ei.unmet_deps,
      'dependents', ei.dependents,
      'ready_to_dispatch', (ei.effective_status in ('ready', 'draft') and jsonb_array_length(ei.unmet_deps) = 0),
      'initiative_id', ei.initiative_id::text,
      'initiative_slug', ei.initiative_slug,
      'initiative_title', ei.initiative_title,
      'holder', ei.holder,
      'queue_state', ei.queue_state,
      'rests_on', ei.rests_on,
      'unlocks', ei.unlocks
    ) order by ei.priority asc, ei.slug asc)
    from enriched_items ei
  ), '[]'::jsonb),
  'edges', coalesce((
    select jsonb_agg(jsonb_build_object(
      'item_id', e.item_id::text,
      'depends_on_item_id', e.depends_on_item_id::text
    ) order by e.item_id::text, e.depends_on_item_id::text)
    from edges_raw e
  ), '[]'::jsonb)
)::text`;
      const r = await runCachedPsql(JSON.stringify(["backlog.v1", rawProj]), sql, [["project", rawProj]], refresh);
      if (!r.ok) return failClosed(res, headers, "backlog.v1", r);
      const raw = objOf(r.json);
      const items = arrOf(raw.items).map((entry) => {
        const it = objOf(entry);
        const deps = arrOf(it.deps).map((d) => String(d));
        const unmetDeps = arrOf(it.unmet_deps).map((d) => String(d));
        const dependents = arrOf(it.dependents).map((d) => String(d));
        const status = String(it.status ?? "draft");
        const readyToDispatch = typeof it.ready_to_dispatch === "boolean"
          ? it.ready_to_dispatch
          : (status === "ready" || status === "draft") && unmetDeps.length === 0;
        return {
          item_id: String(it.item_id ?? ""),
          slug: String(it.slug ?? ""),
          title: String(it.title ?? ""),
          status,
          priority: typeof it.priority === "number" ? it.priority : 0,
          files: arrOf(it.files).map((f) => String(f)),
          deps,
          unmet_deps: unmetDeps,
          dependents,
          ready_to_dispatch: readyToDispatch,
          initiative_id: typeof it.initiative_id === "string" && it.initiative_id ? it.initiative_id : null,
          initiative_slug: typeof it.initiative_slug === "string" && it.initiative_slug ? it.initiative_slug : null,
          initiative_title: typeof it.initiative_title === "string" && it.initiative_title ? it.initiative_title : null,
          holder: typeof it.holder === "string" && it.holder ? it.holder : null,
          queue_state: typeof it.queue_state === "string" && it.queue_state ? it.queue_state : null,
          rests_on: arrOf(it.rests_on).map((ref) => {
            const rf = objOf(ref);
            return {
              item_id: String(rf.item_id ?? ""),
              slug: String(rf.slug ?? ""),
              title: String(rf.title ?? ""),
              status: String(rf.status ?? ""),
            };
          }),
          unlocks: arrOf(it.unlocks).map((ref) => {
            const rf = objOf(ref);
            return {
              item_id: String(rf.item_id ?? ""),
              slug: String(rf.slug ?? ""),
              title: String(rf.title ?? ""),
              status: String(rf.status ?? ""),
            };
          }),
        };
      });
      const edges = arrOf(raw.edges).map((e) => {
        const edge = objOf(e);
        return {
          item_id: String(edge.item_id ?? ""),
          depends_on_item_id: String(edge.depends_on_item_id ?? ""),
        };
      });
      const counts = {
        total: items.length,
        ready: items.filter((it) => it.ready_to_dispatch).length,
        queued: items.filter((it) => it.status === "queued").length,
        claimed: items.filter((it) => it.status === "claimed").length,
        landed: items.filter((it) => it.status === "landed").length,
        blocked: items.filter((it) => it.status === "blocked").length,
        waiting_deps: items.filter((it) => it.unmet_deps.length > 0 && it.status !== "landed" && it.status !== "cancelled").length,
      };
      return sendJson(res, 200, headers, {
        view: "backlog.v1",
        tenant,
        project: rawProj || null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          project: rawProj || null,
          items,
          edges,
          counts,
        },
      });
    }

    // CLI evidence uses the operator connection, never the per-actor SQL context.
    const localOperator = () => {
      if (authRequired || req.headers.authorization || cfg.host !== '127.0.0.1' ||
          req.socket.remoteAddress !== '127.0.0.1' || req.headers.forwarded || req.headers['x-forwarded-for']) return false;
      const local = (host: string) => ['127.0.0.1', 'localhost', '[::1]'].includes(host);
      try {
        return local(new URL(`http://${req.headers.host}`).hostname) &&
          (!req.headers.origin || local(new URL(req.headers.origin).hostname));
      } catch { return false; }
    };
    const readGoals = async () => {
      if (!localOperator()) return runCachedPsql(JSON.stringify(["goals.v1"]), "select lung.goals_overview('pool')::text", [], refresh);
      if (!refresh && operatorGoals) return operatorGoals;
      const pending = operatorGoals = runPsql(
        `select jsonb_build_object('goals', coalesce(jsonb_agg(g.row || jsonb_build_object('verdicts',
          jsonb_path_query_array(s.metadata->'mandate'->'goals'->(g.row->>'goal_id'), '$.epics[*].stories[*].verdict'))
          order by g.n),'[]'::jsonb)) from jsonb_array_elements(lung.goals_overview('pool')->'goals') with ordinality as g(row,n)
          left join lung.scopes s on s.scope_id::text=g.row->>'project_id' and s.kind='project' and s.status='active'
          and s.project_id=s.scope_id`, []);
      try { return await pending; }
      finally { if (operatorGoals === pending) operatorGoals = undefined; }
    };
    if (url.pathname === "/v1/views/goals.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const r = await readGoals();
      if (!r.ok) return failClosed(res, headers, "goals.v1", r);
      const data = objOf(r.json);
      return sendJson(res, 200, headers, {
        view: "goals.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: { goals: arrOf(data.goals) },
      });
    }

    if (url.pathname === "/v1/views/story.v1") {
      headers["Cache-Control"] = "no-store";
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!localOperator()) {
        return sendJson(res, 403, headers, { error: "operator_only" });
      }
      const id = url.searchParams.get("q");
      if (!project || !UUID_RE.test(project) || !id?.trim() || id.includes("\0")) {
        return sendJson(res, 400, headers, { error: "bad_request" });
      }
      const [trace, history] = await Promise.all([
        runLungQueue(cfg.lungQueueBin, ["mandate", "trace", project, "story", id]),
        runLungQueue(cfg.lungQueueBin, ["mandate", "history", project, id]),
      ]);
      if (!trace.ok || !history.ok) return sendJson(res, 503, headers, { error: "story_unavailable" });
      const t = objOf(trace.json), h = objOf(history.json);
      const paths = arrOf(t.paths), edge = objOf(paths[0]);
      const publications = arrOf(h.publications), latest = objOf(publications.at(-1)), record = objOf(latest.record);
      if (t.project_id !== project || h.project_id !== project || h.story_id !== id || paths.length !== 1 ||
          objOf(edge.story).id !== id || h.current_generation !== publications.length - 1 ||
          latest.generation !== h.current_generation || latest.revision !== t.revision || latest.stories_blob !== t.stories_blob ||
          record.goal_id !== edge.goal_id || record.epic_id !== edge.epic_id || !isDeepStrictEqual(record.story, edge.story)) {
        return sendJson(res, 409, headers, { error: "story_changed" });
      }
      return sendJson(res, 200, headers, { view: "story.v1", project, tenant, freshness: "live", as_of_ms: nowMs,
        data: { revision: t.revision, goal: edge.goal_id, epic: edge.epic_id, work: edge.work, publications } });
    }

    if (url.pathname === "/v1/views/goal.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const id = url.searchParams.get("id") ?? "";
      if (!isNonEmptyParam(id)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "goal.v1", detail: "id is required" });
      }
      const sql = `with target_goal as (
  select g.goal_id, g.project_id, g.slug, g.title, g.metric, g.horizon, g.priority
  from lung.goals g
  where g.goal_id::text = :'id' or g.slug = :'id'
  order by g.priority asc, g.slug asc
  limit 1
),
goal_inis as (
  select i.initiative_id, i.slug, i.title, i.status, i.next_step, i.waiting_on_kind, i.waiting_ask_id, i.priority
  from lung.initiatives i
  join target_goal tg on tg.goal_id = i.goal_id
  order by i.priority asc, i.slug asc
),
goal_items as (
  select
    it.item_id, it.initiative_id, it.slug, it.title, it.status, it.priority,
    ini.slug as initiative_slug, ini.title as initiative_title
  from lung.items it
  join goal_inis ini on ini.initiative_id = it.initiative_id
),
ini_counts as (
  select
    gi.initiative_id,
    count(*)::bigint as total_cnt,
    count(*) filter (where gi.status = 'ready')::bigint as ready_cnt,
    count(*) filter (where gi.status = 'queued')::bigint as queued_cnt,
    count(*) filter (where gi.status = 'claimed')::bigint as claimed_cnt,
    count(*) filter (where gi.status = 'blocked')::bigint as blocked_cnt,
    count(*) filter (where gi.status = 'landed')::bigint as landed_cnt,
    count(*) filter (where gi.status = 'cancelled')::bigint as cancelled_cnt,
    count(*) filter (where gi.status in ('draft', 'ready', 'queued', 'claimed'))::bigint as remaining_cnt
  from goal_items gi
  group by gi.initiative_id
),
live_q as (
  select
    q.msg_id,
    coalesce(nullif(q.message->>'id', ''), q.msg_id::text) as msg_key,
    h.host,
    q.vt,
    q.read_ct,
    q.message,
    greatest(0, floor(extract(epoch from (clock_timestamp() - coalesce(h.at, q.enqueued_at))))::bigint) as age_seconds
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
),
out_7d as (
  select
    o.at,
    coalesce(nullif((select a.message->>'id' from pgmq.a_pool a where a.msg_id = o.msg_id), ''), o.msg_id::text) as msg_key,
    case when (o.body->>'spentPico') ~ '^[0-9]+$' then (o.body->>'spentPico')::numeric else 0 end as spent
  from lung.outcome o
  where o.q = 'pool' and o.at >= now() - interval '7 days'
),
in_flight_rows as (
  select
    gi.item_id::text as item_id,
    gi.slug,
    split_part(coalesce(nullif(gi.title, ''), lq.message->>'intent', ''), E'\n', 1) as title,
    coalesce(lq.host, '') as host,
    lq.age_seconds,
    gi.initiative_slug
  from goal_items gi
  join live_q lq on (lq.msg_key = gi.item_id::text or lq.msg_key = gi.slug)
  where lq.vt > clock_timestamp()
  order by lq.age_seconds desc, gi.priority asc, gi.slug asc
),
waiting_rows as (
  select
    gi.item_id::text as item_id,
    gi.slug,
    split_part(gi.title, E'\n', 1) as title,
    gi.status,
    gi.priority,
    gi.initiative_slug,
    coalesce((
      select jsonb_agg(jsonb_build_object(
        'item_id', dep.item_id::text,
        'slug', dep.slug,
        'title', split_part(dep.title, E'\n', 1),
        'status', dep.status
      ) order by dep.priority asc, dep.slug asc)
      from lung.item_deps d
      join lung.items dep on dep.item_id = d.depends_on_item_id
      where d.item_id = gi.item_id
    ), '[]'::jsonb) as rests_on,
    coalesce((
      select jsonb_agg(jsonb_build_object(
        'item_id', ds.item_id::text,
        'slug', ds.slug,
        'title', split_part(ds.title, E'\n', 1),
        'status', ds.status
      ) order by ds.priority asc, ds.slug asc)
      from lung.item_deps d
      join lung.items ds on ds.item_id = d.item_id
      where d.depends_on_item_id = gi.item_id
    ), '[]'::jsonb) as unlocks
  from goal_items gi
  where gi.status in ('draft', 'ready', 'queued')
  order by gi.priority asc, gi.slug asc
),
blocked_rows as (
  select
    gi.item_id::text as item_id,
    gi.slug,
    split_part(gi.title, E'\n', 1) as title,
    gi.status,
    gi.priority,
    gi.initiative_slug,
    coalesce((
      select jsonb_agg(jsonb_build_object(
        'item_id', dep.item_id::text,
        'slug', dep.slug,
        'title', split_part(dep.title, E'\n', 1),
        'status', dep.status
      ) order by dep.priority asc, dep.slug asc)
      from lung.item_deps d
      join lung.items dep on dep.item_id = d.depends_on_item_id
      where d.item_id = gi.item_id
    ), '[]'::jsonb) as rests_on,
    coalesce((
      select jsonb_agg(jsonb_build_object(
        'item_id', ds.item_id::text,
        'slug', ds.slug,
        'title', split_part(ds.title, E'\n', 1),
        'status', ds.status
      ) order by ds.priority asc, ds.slug asc)
      from lung.item_deps d
      join lung.items ds on ds.item_id = d.item_id
      where d.depends_on_item_id = gi.item_id
    ), '[]'::jsonb) as unlocks
  from goal_items gi
  where gi.status = 'blocked'
  order by gi.priority asc, gi.slug asc
)
select case
  when not exists (select 1 from target_goal) then null
  else (
    select jsonb_build_object(
      'scorecard', (select jsonb_build_object(
        'mission', s.metadata->>'problem_statement',
        'generation', case when :'operator'::boolean then coalesce(jsonb_array_length(s.metadata->'mandate_history'),0) end,
        'revision', s.metadata->'mandate'->>'revision',
        'stories_blob', s.metadata->'mandate'->>'stories_blob',
        'mission_blob', s.metadata->'mandate'->>'mission_blob',
        'objective', s.metadata->'mandate'->'goals'->(tg.goal_id::text))
        from lung.scopes s where s.project_id=tg.project_id and s.kind='project' and s.status='active'
        and s.metadata->'mandate'->'goals' ? tg.goal_id::text),
      'goal', jsonb_build_object(
        'goal_id', tg.goal_id::text,
        'project_id', tg.project_id::text,
        'slug', tg.slug,
        'title', tg.title,
        'metric', tg.metric,
        'horizon', tg.horizon,
        'priority', tg.priority
      ),
      'key_results', coalesce((
        select jsonb_agg(jsonb_build_object(
          'kr_id', kr.kr_id::text,
          'metric_key', kr.metric_key,
          'label', kr.label,
          'comparator', kr.comparator,
          'target', kr.target,
          'current', kr.current,
          'unit', kr.unit,
          'status', kr.status,
          'priority', kr.priority
        ) order by kr.priority asc, kr.metric_key asc)
        from lung.key_results kr
        where kr.goal_id = tg.goal_id
      ), '[]'::jsonb),
      'items_split', jsonb_build_object(
        'landed', (select count(*)::bigint from goal_items gi where gi.status = 'landed'),
        'remaining', (select count(*)::bigint from goal_items gi where gi.status in ('draft', 'ready', 'queued', 'claimed')),
        'blocked', (select count(*)::bigint from goal_items gi where gi.status = 'blocked')
      ),
      'allocation', jsonb_build_object(
        'active_workers', (select count(*)::bigint from in_flight_rows),
        'queued_items', (select count(*)::bigint from goal_items gi where gi.status in ('ready', 'queued')),
        'spend_24h_pico', coalesce((
          select sum(o.spent) from out_7d o
          where o.at >= now() - interval '24 hours'
            and exists (select 1 from goal_items gi where o.msg_key = gi.item_id::text or o.msg_key = gi.slug)
        ), 0)::text,
        'spend_7d_pico', coalesce((
          select sum(o.spent) from out_7d o
          where exists (select 1 from goal_items gi where o.msg_key = gi.item_id::text or o.msg_key = gi.slug)
        ), 0)::text
      ),
      'initiatives', coalesce((
        select jsonb_agg(jsonb_build_object(
          'initiative_id', ini.initiative_id::text,
          'slug', ini.slug,
          'title', ini.title,
          'status', ini.status,
          'next_step', (
            case
              when ini.status in ('completed', 'abandoned', 'paused') or (ini.status = 'proposed' and ini.next_step = 'none') then 'none'
              when ini.status = 'waiting_decision' then 'wait_for_ask'
              when ini.status = 'blocked' then
                case ini.waiting_on_kind
                  when 'ask' then 'wait_for_ask'
                  when 'upstream_project' then 'wait_for_upstream'
                  else 'plan_items'
                end
              when ini.waiting_on_kind = 'ask' or exists (
                select 1 from lung.asks a where a.ask_id = ini.waiting_ask_id and a.status = 'open'
              ) then 'wait_for_ask'
              when ini.waiting_on_kind = 'upstream_project' then 'wait_for_upstream'
              when coalesce(ic.total_cnt, 0) = 0 then 'plan_items'
              when coalesce(ic.ready_cnt, 0) > 0 or coalesce(ic.queued_cnt, 0) > 0 then 'dispatch_ready'
              when coalesce(ic.claimed_cnt, 0) > 0 then 'verify_outcome'
              when coalesce(ic.blocked_cnt, 0) > 0 then 'plan_items'
              when (coalesce(ic.landed_cnt, 0) + coalesce(ic.cancelled_cnt, 0)) = coalesce(ic.total_cnt, 0) then
                case when ini.next_step = 'close' then 'close' else 'plan_items' end
              else coalesce(nullif(ini.next_step, ''), 'plan_items')
            end
          ),
          'items_split', jsonb_build_object(
            'landed', coalesce(ic.landed_cnt, 0),
            'running', coalesce(ic.claimed_cnt, 0) + (
              select count(*)::bigint from in_flight_rows ifr
              where ifr.initiative_slug = ini.slug
            ),
            'left', greatest(0, coalesce(ic.remaining_cnt, 0) - coalesce(ic.claimed_cnt, 0) - (
              select count(*)::bigint from in_flight_rows ifr
              where ifr.initiative_slug = ini.slug
            )),
            'remaining', coalesce(ic.remaining_cnt, 0),
            'blocked', coalesce(ic.blocked_cnt, 0)
          ),
          'waiting_on_kind', ini.waiting_on_kind,
          'waiting_ask_id', ini.waiting_ask_id::text,
          'priority', ini.priority
        ) order by ini.priority asc, ini.slug asc)
        from goal_inis ini
        left join ini_counts ic on ic.initiative_id = ini.initiative_id
      ), '[]'::jsonb),
      'in_flight', coalesce((select jsonb_agg(to_jsonb(ifr)) from in_flight_rows ifr), '[]'::jsonb),
      'waiting_items', coalesce((select jsonb_agg(to_jsonb(wr)) from waiting_rows wr), '[]'::jsonb),
      'blocked_items', coalesce((select jsonb_agg(to_jsonb(br)) from blocked_rows br), '[]'::jsonb)
    )
    from target_goal tg
  )
end::text`;
      const operator = String(localOperator());
      const r = await runCachedPsql(JSON.stringify(["goal.v1", id.trim(), operator]), sql, [["id", id.trim()], ["operator",operator]], refresh);
      if (!r.ok) return failClosed(res, headers, "goal.v1", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", view: "goal.v1", detail: "goal not found" });
      return sendJson(res, 200, headers, {
        view: "goal.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: r.json,
      });
    }

    if (url.pathname === "/v1/views/causality.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const projParam = (project ?? "").trim();
      const goalParam = (url.searchParams.get("goal") ?? "").trim();
      const sql = `with target_goals as (
  select
    g.goal_id,
    g.project_id,
    g.slug,
    g.title,
    g.priority,
    coalesce(
      (select p.slug from lung.projects p where p.project_id = g.project_id limit 1),
      (select h.payload->>'project' from lung.project_provider_history h where h.project_id = g.project_id order by h.recorded_at desc, h.version desc limit 1)
    ) as project_slug
  from lung.goals g
),
filtered_goals as (
  select *
  from target_goals tg
  where (nullif(:'project', '') is null or tg.project_slug = :'project' or tg.project_id::text = :'project')
    and (nullif(:'goal', '') is null or tg.goal_id::text = :'goal' or tg.slug = :'goal')
),
target_inis as (
  select
    i.initiative_id,
    i.project_id,
    i.goal_id,
    i.slug,
    i.title,
    i.status,
    i.next_step,
    i.waiting_on_kind,
    i.waiting_on_ref,
    i.waiting_ask_id,
    i.priority,
    fg.slug as goal_slug,
    fg.title as goal_title,
    coalesce(
      fg.project_slug,
      (select p.slug from lung.projects p where p.project_id = i.project_id limit 1),
      (select h.payload->>'project' from lung.project_provider_history h where h.project_id = i.project_id order by h.recorded_at desc, h.version desc limit 1)
    ) as project_slug
  from lung.initiatives i
  join filtered_goals fg on fg.goal_id = i.goal_id
),
live_q as (
  select
    q.msg_id,
    coalesce(nullif(q.message->>'id', ''), q.msg_id::text) as msg_key,
    h.host,
    q.vt,
    q.read_ct,
    greatest(0, floor(extract(epoch from (clock_timestamp() - coalesce(h.at, q.enqueued_at))))::bigint) as age_seconds
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
),
raw_items as (
  select
    it.item_id,
    it.project_id,
    it.initiative_id,
    it.slug,
    split_part(it.title, E'\n', 1) as title,
    it.status,
    it.priority,
    coalesce(ti.slug, '') as initiative_slug,
    coalesce(ti.title, '') as initiative_title,
    coalesce(ti.goal_slug, '') as goal_slug,
    coalesce(
      ti.project_slug,
      (select p.slug from lung.projects p where p.project_id = it.project_id limit 1),
      (select h.payload->>'project' from lung.project_provider_history h where h.project_id = it.project_id order by h.recorded_at desc, h.version desc limit 1)
    ) as project_slug,
    (select lq.host from live_q lq where lq.msg_key in (it.item_id::text, it.slug) and lq.vt > clock_timestamp() order by lq.age_seconds asc limit 1) as active_host,
    (select lq.age_seconds from live_q lq where lq.msg_key in (it.item_id::text, it.slug) and lq.vt > clock_timestamp() order by lq.age_seconds asc limit 1) as lease_age_seconds
  from lung.items it
  left join target_inis ti on ti.initiative_id = it.initiative_id
),
target_items as (
  select *
  from raw_items ri
  where (nullif(:'project', '') is null or ri.project_slug = :'project' or ri.project_id::text = :'project')
    and (nullif(:'goal', '') is null or ri.initiative_id is not null)
),
edges_raw as (
  select
    d.item_id,
    d.depends_on_item_id,
    src.status as from_status,
    dst.status as to_status,
    (src.initiative_id is distinct from dst.initiative_id) as cross_initiative,
    (src.initiative_id is null or dst.initiative_id is null) as standalone_edge,
    (src.status not in ('landed', 'cancelled')) as blocking
  from lung.item_deps d
  join target_items src on src.item_id = d.depends_on_item_id
  join target_items dst on dst.item_id = d.item_id
),
ini_edges_raw as (
  select
    src.initiative_id as from_ini_id,
    dst.initiative_id as to_ini_id,
    count(*)::bigint as item_edge_count,
    count(*) filter (where e.blocking)::bigint as blocking_item_count,
    bool_or(e.blocking) as blocking,
    src.status as from_status,
    dst.status as to_status
  from edges_raw e
  join target_items src on src.item_id = e.depends_on_item_id
  join target_items dst on dst.item_id = e.item_id
  where src.initiative_id is not null
    and dst.initiative_id is not null
    and src.initiative_id <> dst.initiative_id
  group by src.initiative_id, dst.initiative_id, src.status, dst.status
),
goal_edges_raw as (
  select
    ol.child_goal_id as from_id,
    ol.parent_goal_id as to_id,
    ol.link_kind as kind,
    ol.weight::float8 as weight,
    cg.slug as from_slug,
    pg.slug as to_slug,
    (ol.link_kind = 'blocks') as blocking
  from lung.objective_links ol
  join filtered_goals cg on cg.goal_id = ol.child_goal_id
  join filtered_goals pg on pg.goal_id = ol.parent_goal_id
)
select jsonb_build_object(
  'goals', coalesce((
    select jsonb_agg(jsonb_build_object(
      'goal_id', fg.goal_id::text,
      'slug', fg.slug,
      'title', fg.title,
      'priority', fg.priority,
      'project', fg.project_slug
    ) order by fg.priority asc, fg.slug asc)
    from filtered_goals fg
  ), '[]'::jsonb),
  'initiatives', coalesce((
    select jsonb_agg(jsonb_build_object(
      'initiative_id', ti.initiative_id::text,
      'slug', ti.slug,
      'title', ti.title,
      'status', ti.status,
      'next_step', ti.next_step,
      'waiting_on_kind', ti.waiting_on_kind,
      'waiting_on_ref', ti.waiting_on_ref,
      'waiting_ask_id', ti.waiting_ask_id::text,
      'priority', ti.priority,
      'goal_slug', ti.goal_slug,
      'goal_title', ti.goal_title,
      'project', ti.project_slug,
      'rests_on', coalesce((
        select jsonb_agg(jsonb_build_object(
          'kind', 'initiative',
          'id', src.initiative_id::text,
          'slug', src.slug,
          'title', src.title,
          'status', src.status
        ) order by src.priority asc, src.slug asc)
        from ini_edges_raw ie
        join target_inis src on src.initiative_id = ie.from_ini_id
        where ie.to_ini_id = ti.initiative_id
      ), '[]'::jsonb),
      'unlocks', coalesce((
        select jsonb_agg(jsonb_build_object(
          'kind', 'initiative',
          'id', dst.initiative_id::text,
          'slug', dst.slug,
          'title', dst.title,
          'status', dst.status
        ) order by dst.priority asc, dst.slug asc)
        from ini_edges_raw ie
        join target_inis dst on dst.initiative_id = ie.to_ini_id
        where ie.from_ini_id = ti.initiative_id
      ), '[]'::jsonb)
    ) order by ti.priority asc, ti.slug asc)
    from target_inis ti
  ), '[]'::jsonb),
  'items', coalesce((
    select jsonb_agg(jsonb_build_object(
      'item_id', it.item_id::text,
      'slug', it.slug,
      'title', it.title,
      'status', it.status,
      'priority', it.priority,
      'initiative_id', coalesce(it.initiative_id::text, ''),
      'initiative_slug', it.initiative_slug,
      'goal_slug', it.goal_slug,
      'project', it.project_slug,
      'holder', it.active_host,
      'lease_age_seconds', it.lease_age_seconds,
      'rests_on', coalesce((
        select jsonb_agg(jsonb_build_object(
          'kind', 'item',
          'id', dep.item_id::text,
          'slug', dep.slug,
          'title', dep.title,
          'status', dep.status
        ) order by dep.priority asc, dep.slug asc)
        from edges_raw e
        join target_items dep on dep.item_id = e.depends_on_item_id
        where e.item_id = it.item_id
      ), '[]'::jsonb),
      'unlocks', coalesce((
        select jsonb_agg(jsonb_build_object(
          'kind', 'item',
          'id', ds.item_id::text,
          'slug', ds.slug,
          'title', ds.title,
          'status', ds.status
        ) order by ds.priority asc, ds.slug asc)
        from edges_raw e
        join target_items ds on ds.item_id = e.item_id
        where e.depends_on_item_id = it.item_id
      ), '[]'::jsonb)
    ) order by it.priority asc, it.slug asc)
    from target_items it
  ), '[]'::jsonb),
  'edges', coalesce((
    select jsonb_agg(jsonb_build_object(
      'from_id', e.depends_on_item_id::text,
      'to_id', e.item_id::text,
      'kind', 'rests_on',
      'blocking', e.blocking,
      'from_status', e.from_status,
      'to_status', e.to_status,
      'cross_initiative', e.cross_initiative,
      'standalone', e.standalone_edge
    ) order by e.depends_on_item_id::text, e.item_id::text)
    from edges_raw e
  ), '[]'::jsonb),
  'initiative_edges', coalesce((
    select jsonb_agg(jsonb_build_object(
      'from_id', ie.from_ini_id::text,
      'to_id', ie.to_ini_id::text,
      'kind', 'rests_on',
      'blocking', ie.blocking,
      'from_status', ie.from_status,
      'to_status', ie.to_status,
      'item_edge_count', ie.item_edge_count,
      'blocking_item_count', ie.blocking_item_count
    ) order by ie.from_ini_id::text, ie.to_ini_id::text)
    from ini_edges_raw ie
  ), '[]'::jsonb),
  'goal_edges', coalesce((
    select jsonb_agg(jsonb_build_object(
      'from_id', ge.from_id::text,
      'to_id', ge.to_id::text,
      'kind', ge.kind,
      'weight', ge.weight,
      'from_slug', ge.from_slug,
      'to_slug', ge.to_slug,
      'blocking', ge.blocking
    ) order by ge.from_id::text, ge.to_id::text)
    from goal_edges_raw ge
  ), '[]'::jsonb)
)::text`;
      const r = await runCachedPsql(
        JSON.stringify(["causality.v1", projParam, goalParam]),
        sql,
        [["project", projParam], ["goal", goalParam]],
        refresh,
      );
      if (!r.ok) return failClosed(res, headers, "causality.v1", r);
      const raw = objOf(r.json);
      const goals = arrOf(raw.goals);
      const initiatives = arrOf(raw.initiatives);
      const items = arrOf(raw.items);
      const edges = arrOf(raw.edges).map((entry) => {
        const e = objOf(entry);
        return {
          from_id: String(e.from_id ?? ""),
          to_id: String(e.to_id ?? ""),
          kind: typeof e.kind === "string" ? e.kind : "rests_on",
          blocking: Boolean(e.blocking),
          from_status: typeof e.from_status === "string" ? e.from_status : "",
          to_status: typeof e.to_status === "string" ? e.to_status : "",
          cross_initiative: Boolean(e.cross_initiative),
          standalone: Boolean(e.standalone),
        };
      });
      const initiativeEdges = arrOf(raw.initiative_edges).map((entry) => {
        const e = objOf(entry);
        return {
          from_id: String(e.from_id ?? ""),
          to_id: String(e.to_id ?? ""),
          kind: typeof e.kind === "string" ? e.kind : "rests_on",
          blocking: Boolean(e.blocking),
          from_status: typeof e.from_status === "string" ? e.from_status : "",
          to_status: typeof e.to_status === "string" ? e.to_status : "",
          item_edge_count: typeof e.item_edge_count === "number" ? e.item_edge_count : 1,
          blocking_item_count: typeof e.blocking_item_count === "number" ? e.blocking_item_count : (e.blocking ? 1 : 0),
        };
      });
      const goalEdges = arrOf(raw.goal_edges).map((entry) => {
        const e = objOf(entry);
        return {
          from_id: String(e.from_id ?? ""),
          to_id: String(e.to_id ?? ""),
          kind: typeof e.kind === "string" ? e.kind : "contributes_to",
          weight: typeof e.weight === "number" ? e.weight : Number(e.weight ?? 1),
          from_slug: typeof e.from_slug === "string" ? e.from_slug : "",
          to_slug: typeof e.to_slug === "string" ? e.to_slug : "",
          blocking: Boolean(e.blocking),
        };
      });
      const edgeSupply = {
        total_edges: edges.length + initiativeEdges.length + goalEdges.length,
        item_edges: edges.length,
        blocking_item_edges: edges.filter((e) => e.blocking).length,
        cross_initiative_edges: edges.filter((e) => e.cross_initiative).length,
        standalone_edges: edges.filter((e) => e.standalone).length,
        initiative_edges: initiativeEdges.length,
        blocking_initiative_edges: initiativeEdges.filter((e) => e.blocking).length,
        goal_edges: goalEdges.length,
        blocking_goal_edges: goalEdges.filter((e) => e.blocking).length,
        standalone_items: items.filter((it) => {
          const obj = objOf(it);
          return !String(obj.initiative_id ?? "");
        }).length,
      };
      return sendJson(res, 200, headers, {
        view: "causality.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          goals,
          initiatives,
          items,
          edges,
          initiative_edges: initiativeEdges,
          goal_edges: goalEdges,
          edge_supply: edgeSupply,
        },
      });
    }

    if (url.pathname === "/v1/views/scope.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const rawId = url.searchParams.get("id");
      const idParam = rawId === null ? "" : rawId.trim();
      if (rawId !== null && !isNonEmptyParam(rawId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "scope.v1", detail: "id must be non-empty" });
      }
      const sql = `with target_scope as (
  select s.scope_id
  from lung.scopes s
  where nullif(:'id', '') is not null
    and (s.scope_id::text = :'id' or s.slug = :'id')
  limit 1
)
select case
  when nullif(:'id', '') is not null and not exists (select 1 from target_scope) then null
  else (
    select lung.scope_projection(
      case when nullif(:'id', '') is not null then (select scope_id from target_scope) else null end,
      'pool'
    )::text
  )
end`;
      const r = await runCachedPsql(JSON.stringify(["scope.v1", idParam]), sql, [["id", idParam]], refresh);
      if (!r.ok) return failClosed(res, headers, "scope.v1", r);
      if (r.json === null) {
        return sendJson(res, 404, headers, { error: "not_found", view: "scope.v1", detail: "scope not found" });
      }
      const raw = objOf(r.json);
      const rootScopeId = typeof raw.root_scope_id === "string" && raw.root_scope_id ? raw.root_scope_id : null;
      const nodes = arrOf(raw.nodes).map((n) => objOf(n));
      const edges = arrOf(raw.edges).map((e) => objOf(e));
      const objectiveLinks = arrOf(raw.objective_links).map((l) => objOf(l));
      const rollups = arrOf(raw.rollups).map((rp) => objOf(rp));
      const deliverables = arrOf(raw.deliverables).map((d) => objOf(d));
      const portfolioRoot =
        nodes.find((n) => String(n.kind ?? "") === "portfolio" && typeof n.scope_id === "string" && n.scope_id) ??
        null;
      const smellRootId = (portfolioRoot ? String(portfolioRoot.scope_id) : null) ?? rootScopeId;
      const smells = Array.isArray(raw.smells)
        ? raw.smells.map((s) => objOf(s))
        : computeScopeSmells(smellRootId, nodes, edges, rollups);
      const selectedScope = idParam
        ? (nodes.find((n) => String(n.scope_id ?? "") === idParam || String(n.slug ?? "") === idParam) ?? null)
        : (rootScopeId ? (nodes.find((n) => String(n.scope_id ?? "") === rootScopeId) ?? null) : null);
      const selectedScopeId = selectedScope ? String(selectedScope.scope_id ?? "") : rootScopeId;
      return sendJson(res, 200, headers, {
        view: "scope.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          root_scope_id: rootScopeId,
          selected_scope_id: selectedScopeId,
          selected_scope: selectedScope,
          nodes,
          edges,
          objective_links: objectiveLinks,
          rollups,
          deliverables,
          smells,
          pgmq_attached: Boolean(raw.pgmq_attached),
        },
      });
    }


    if (url.pathname === "/v1/views/oversight.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const rawId = url.searchParams.get("scope_id");
      const idParam = rawId === null ? "" : rawId.trim();
      const scopeSql = `with target_scope as (
  select s.scope_id
  from lung.scopes s
  where nullif(:'id', '') is not null
    and (s.scope_id::text = :'id' or s.slug = :'id')
  limit 1
)
select case
  when nullif(:'id', '') is not null and not exists (select 1 from target_scope) then null
  else (
    select lung.scope_projection(
      case when nullif(:'id', '') is not null then (select scope_id from target_scope) else null end,
      'pool'
    )::text
  )
end`;
      const [scopeRes, todayRes, goalsRes] = await Promise.all([
        runCachedPsql(JSON.stringify(["oversight.scope", idParam]), scopeSql, [["id", idParam]], refresh),
        runCachedView(["today-summary", "--json"], refresh),
        readGoals(),
      ]);
      if (!todayRes.ok) return failClosed(res, headers, "oversight.v1", todayRes);
      if (!scopeRes.ok) return failClosed(res, headers, "oversight.v1", scopeRes);
      if (scopeRes.json === null) {
        return sendJson(res, 404, headers, { error: "not_found", view: "oversight.v1", detail: "scope not found" });
      }
      const scopeRaw = objOf(scopeRes.json);
      const nodes = arrOf(scopeRaw.nodes).map((n) => objOf(n));
      const edges = arrOf(scopeRaw.edges).map((e) => objOf(e));
      const rootScopeId = typeof scopeRaw.root_scope_id === "string" && scopeRaw.root_scope_id ? scopeRaw.root_scope_id : null;
      const selectedScope = idParam
        ? (nodes.find((n) => String(n.scope_id ?? "") === idParam || String(n.slug ?? "") === idParam) ?? null)
        : (rootScopeId ? (nodes.find((n) => String(n.scope_id ?? "") === rootScopeId) ?? null) : null);
      const targetScopeId = selectedScope ? String(selectedScope.scope_id ?? "") : rootScopeId;

      const todayRaw = objOf(todayRes.json);
      const inFlight = arrOf(todayRaw.in_flight).map((w) => objOf(w));
      const selfHealing = arrOf(todayRaw.self_healing).map((s) => objOf(s));
      const goalsRaw = goalsRes.ok ? arrOf(objOf(goalsRes.json).goals).map((g) => objOf(g)) : [];

      const nextBadges: OversightNextStepBadge[] = [];
      for (const g of goalsRaw) {
        const inis = arrOf(objOf(g.initiatives).items).map((i) => objOf(i));
        for (const ini of inis) {
          const badge = projectOversightNextStepBadge(ini.next_step);
          if (badge) nextBadges.push(badge);
        }
      }

      const breadcrumbs = projectOversightBreadcrumbs(nodes, edges, targetScopeId);
      const scorecards = projectOversightScorecards(goalsRaw);
      const records = projectOversightRecords(inFlight, selfHealing);

      return sendJson(res, 200, headers, {
        view: "oversight.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          breadcrumbs,
          scorecards,
          records,
          next_badges: nextBadges,
          drawer: { drawer: "closed" },
        },
      });
    }

    if (url.pathname === "/v1/views/worker-tail.v1/stream") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const rawId = url.searchParams.get("id") ?? "";
      if (!isSafeIdent(rawId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "worker-tail.v1", detail: "invalid id" });
      }
      const rawHost = url.searchParams.get("host");
      if (rawHost !== null && rawHost !== "" && !isSafeIdent(rawHost)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "worker-tail.v1", detail: "invalid host" });
      }
      const lastEventIdHeader = typeof req.headers["last-event-id"] === "string" ? req.headers["last-event-id"].trim() : "";
      const rawAfter = url.searchParams.get("after_seq") ?? (lastEventIdHeader || "0");
      if (!/^\d+$/.test(rawAfter)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "worker-tail.v1", detail: "after_seq must be a non-negative integer" });
      }
      let cursor = Number(rawAfter);
      const hostOverride = rawHost && rawHost.trim() ? rawHost.trim() : null;

      let targetHost = hostOverride;
      let resolvedItemId = rawId.trim();
      let workerStatus = "unknown";

      if (!targetHost) {
        const sql = `with target_item as (
  select it.item_id, it.slug, it.status
  from lung.items it
  where it.item_id::text = :'id' or it.slug = :'id'
  limit 1
),
live_msg as (
  select q.msg_id, coalesce(nullif(q.message->>'id', ''), q.msg_id::text) as msg_key,
    h.host, q.vt
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
  where coalesce(q.message->>'id', '') = :'id' or q.msg_id::text = :'id'
     or exists (select 1 from target_item ti where coalesce(q.message->>'id', '') in (ti.item_id::text, ti.slug))
  order by q.msg_id desc limit 1
),
latest_out as (
  select o.msg_id, o.host, o.body
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool' and (o.msg_id::text = :'id' or coalesce(a.message->>'id', '') = :'id'
    or exists (select 1 from target_item ti where coalesce(a.message->>'id', '') in (ti.item_id::text, ti.slug)))
  order by o.at desc limit 1
)
select case
  when not exists (select 1 from target_item) and not exists (select 1 from live_msg) and not exists (select 1 from latest_out) then null
  else jsonb_build_object(
    'item_id', coalesce((select msg_key from live_msg), (select slug from target_item), :'id'),
    'host', coalesce((select host from live_msg), (select host from latest_out)),
    'status', coalesce(
      (select case when lm.vt > clock_timestamp() and lm.host is not null then 'claimed' else 'pending' end from live_msg lm),
      (select ti.status from target_item ti),
      (select lo.body->>'outcome' from latest_out lo),
      'unknown'
    )
  )
end::text`;
        const r = await runPsql(sql, [["id", rawId.trim()]]);
        if (!r.ok) return failClosed(res, headers, "worker-tail.v1", r);
        if (r.json === null) {
          return sendJson(res, 404, headers, { error: "not_found", view: "worker-tail.v1", detail: "worker item not found" });
        }
        const resolved = objOf(r.json);
        targetHost = typeof resolved.host === "string" && resolved.host.trim() ? resolved.host.trim() : null;
        if (typeof resolved.item_id === "string" && isSafeIdent(resolved.item_id)) {
          resolvedItemId = resolved.item_id;
        }
        if (typeof resolved.status === "string" && resolved.status) {
          workerStatus = resolved.status;
        }
        if (!targetHost) {
          return sendJson(res, 404, headers, { error: "not_found", view: "worker-tail.v1", detail: "no active or recorded worker host for item" });
        }
      } else {
        workerStatus = "claimed";
      }

      res.writeHead(200, {
        ...headers,
        "Content-Type": "text/event-stream; charset=utf-8",
        "Cache-Control": "no-cache, no-transform",
        "Connection": "keep-alive",
        "x-vercel-ai-ui-message-stream": "v1",
      });

      let closed = false;
      let timer: NodeJS.Timeout | undefined;
      let polling = false;
      const hiddenFinishIds = new Set<string>();
      let promptTokens = 0;
      let cachedTokens = 0;
      let outputTokens = 0;
      let spentPicoSum = 0n;
      let hasPricedUsage = false;
      let terminalReached = false;

      const writeWorkerEvent = (ev: ChatTraceEvent): void => {
        if (closed) return;
        if (ev.kind === "usage") {
          promptTokens += typeof ev.promptTokens === "number" ? ev.promptTokens : 0;
          cachedTokens += typeof ev.cachedTokens === "number" ? ev.cachedTokens : 0;
          outputTokens += typeof ev.outputTokens === "number" ? ev.outputTokens : 0;
          if (typeof ev.spentPico === "string" && /^\d+$/.test(ev.spentPico)) {
            spentPicoSum += BigInt(ev.spentPico);
            hasPricedUsage = true;
          }
        }
        if (ev.kind === "turnEnd" || ev.kind === "refusal") {
          terminalReached = true;
        }
        const chunks = uiChunksOfEvent(ev);
        const spentPico = hasPricedUsage ? spentPicoSum.toString() : null;
        const spentUsd = hasPricedUsage ? formatPicoUsd(spentPicoSum) : null;
        res.write(`id: ${ev.seq}
event: worker-event
data: ${JSON.stringify({
          item_id: resolvedItemId,
          host: targetHost,
          event: ev,
          chunks,
          spend: {
            prompt_tokens: promptTokens,
            cached_tokens: cachedTokens,
            output_tokens: outputTokens,
            spent_pico: spentPico,
            spent_usd: spentUsd,
          },
        })}

`);
      };

      const poll = async (): Promise<void> => {
        if (closed || polling) return;
        polling = true;
        try {
          const evRes = await readWorkerTailEvents(cfg, targetHost!, resolvedItemId, cursor);
          if (evRes.ok) {
            for (const ev of evRes.events) {
              if (ev.seq > cursor) {
                if (isVisibleChatEvent(ev, hiddenFinishIds)) {
                  writeWorkerEvent(ev);
                }
                cursor = ev.seq;
              }
            }
            if (terminalReached || (workerStatus !== "claimed" && workerStatus !== "unknown")) {
              res.write(`event: idle
data: ${JSON.stringify({
                item_id: resolvedItemId,
                host: targetHost,
                status: workerStatus,
                last_seq: cursor,
                spend: {
                  prompt_tokens: promptTokens,
                  cached_tokens: cachedTokens,
                  output_tokens: outputTokens,
                  spent_pico: hasPricedUsage ? spentPicoSum.toString() : null,
                  spent_usd: hasPricedUsage ? formatPicoUsd(spentPicoSum) : null,
                },
              })}

`);
            }
          } else {
            res.write(`event: ${evRes.pending ? "waiting" : "worker-error"}
data: ${JSON.stringify({ item_id: resolvedItemId, host: targetHost, detail: evRes.error })}

`);
          }
        } finally {
          polling = false;
        }
      };

      await poll();
      if (!closed) {
        timer = setInterval(() => {
          void poll();
        }, 500);
      }

      req.on("close", () => {
        closed = true;
        if (timer) clearInterval(timer);
      });
      return;
    }


    if (url.pathname === "/v1/views/flight.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const rawRunId = url.searchParams.get("run_id") ?? url.searchParams.get("id") ?? "";
      if (!isNonEmptyParam(rawRunId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "flight.v1", detail: "run_id or id is required" });
      }
      const runId = rawRunId.trim();
      const sql = `with target_item as (
  select it.item_id, it.slug, it.title, it.status,
    extract(epoch from it.created_at)::bigint as created_at,
    extract(epoch from it.updated_at)::bigint as updated_at,
    (select h.payload->>'project' from lung.project_provider_history h where h.project_id = it.project_id order by h.recorded_at desc, h.version desc limit 1) as project_slug
  from lung.items it
  where it.item_id::text = :'id' or it.slug = :'id'
  limit 1
),
live_q as (
  select q.msg_id, q.read_ct as gen, q.message, false as archived,
    floor(extract(epoch from q.enqueued_at))::bigint as enqueued_at,
    floor(extract(epoch from q.vt))::bigint as vt,
    h.host as holder
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
  where coalesce(q.message->>'id', '') = :'id' or q.msg_id::text = :'id'
     or exists (select 1 from target_item ti where coalesce(q.message->>'id', '') in (ti.item_id::text, ti.slug))
),
arch_q as (
  select a.msg_id, a.read_ct as gen, a.message, true as archived,
    floor(extract(epoch from a.enqueued_at))::bigint as enqueued_at,
    floor(extract(epoch from a.vt))::bigint as vt,
    null::text as holder
  from pgmq.a_pool a
  where coalesce(a.message->>'id', '') = :'id' or a.msg_id::text = :'id'
     or exists (select 1 from target_item ti where coalesce(a.message->>'id', '') in (ti.item_id::text, ti.slug))
),
all_q as (
  select * from live_q
  union all
  select * from arch_q
),
hold_rows as (
  select h.msg_id, h.gen, h.host, floor(extract(epoch from h.at))::bigint as at
  from lung.hold h
  where h.q = 'pool'
    and exists (select 1 from all_q aq where aq.msg_id = h.msg_id)
  order by h.at asc, h.gen asc
),
outcome_rows as (
  select o.msg_id, o.gen, o.host, floor(extract(epoch from o.at))::bigint as at, o.body, a.message as archived_message
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool'
    and (
      o.msg_id::text = :'id'
      or coalesce(a.message->>'id', '') = :'id'
      or exists (select 1 from target_item ti where coalesce(a.message->>'id', '') in (ti.item_id::text, ti.slug))
      or exists (select 1 from all_q aq where aq.msg_id = o.msg_id)
    )
  order by o.at asc, o.msg_id asc
),
lineage_rows as (
  select
    il.lineage_id::text as lineage_id,
    il.item_id::text as item_id,
    il.supersedes_item_id::text as supersedes_item_id,
    il.resolved_by_item_id::text as resolved_by_item_id,
    il.resolved_by_commit,
    il.remediation_note,
    floor(extract(epoch from il.created_at))::bigint as created_at
  from lung.item_lineage il
  where il.item_id::text = :'id' or il.supersedes_item_id::text = :'id' or il.resolved_by_item_id::text = :'id'
     or exists (select 1 from target_item ti where il.item_id = ti.item_id or il.supersedes_item_id = ti.item_id or il.resolved_by_item_id = ti.item_id)
  order by il.created_at asc
),
linked_inc as (
  select inc.incident_id::text as incident_id, inc.pattern_key, inc.title, inc.status,
    inc.fix_item_id::text as fix_item_id, inc.resolved_by_commit,
    floor(extract(epoch from inc.created_at))::bigint as created_at
  from lung.incident_occurrences io
  join lung.incidents inc on inc.incident_id = io.incident_id
  where io.item_id = :'id'
     or exists (select 1 from target_item ti where io.item_id in (ti.item_id::text, ti.slug))
     or exists (select 1 from outcome_rows o where io.q = 'pool' and io.msg_id = o.msg_id)
     or exists (select 1 from all_q aq where io.q = 'pool' and io.msg_id = aq.msg_id)
  order by io.created_at desc limit 1
)
select case
  when not exists (select 1 from target_item) and not exists (select 1 from all_q) and not exists (select 1 from outcome_rows) then null
  else jsonb_build_object(
    'run_id', :'id',
    'item', coalesce(
      (select jsonb_build_object(
        'id', ti.item_id::text,
        'slug', ti.slug,
        'title', coalesce((select nullif(aq.message->>'title', '') from all_q aq order by aq.msg_id desc limit 1), ti.title),
        'status', case when exists (select 1 from live_q lq where lq.holder is not null) then 'claimed' else ti.status end,
        'project', coalesce(nullif(ti.project_slug, ''), (select nullif(aq.message->>'project', '') from all_q aq order by aq.msg_id desc limit 1), (select nullif(o.body->>'project', '') from outcome_rows o order by o.at desc limit 1)),
        'created_at', ti.created_at,
        'updated_at', ti.updated_at,
        'holder', (select lq.holder from live_q lq order by lq.msg_id desc limit 1)
      ) from target_item ti),
      (select jsonb_build_object(
        'id', coalesce(nullif(aq.message->>'id', ''), :'id'),
        'slug', coalesce(nullif(aq.message->>'id', ''), :'id'),
        'title', coalesce(nullif(aq.message->>'title', ''), split_part(coalesce(aq.message->>'intent', ''), E'
', 1)),
        'status', case when aq.archived then coalesce((select o.body->>'outcome' from outcome_rows o where o.msg_id = aq.msg_id order by o.at desc limit 1), 'archived') when aq.holder is not null then 'claimed' else 'pending' end,
        'project', nullif(aq.message->>'project', ''),
        'created_at', aq.enqueued_at,
        'updated_at', aq.enqueued_at,
        'holder', aq.holder
      ) from all_q aq order by aq.msg_id desc limit 1),
      (select jsonb_build_object(
        'id', :'id',
        'slug', :'id',
        'title', coalesce(nullif(o.archived_message->>'title', ''), split_part(coalesce(nullif(o.body->>'what', ''), nullif(o.body->>'intent', ''), o.archived_message->>'intent', ''), E'
', 1)),
        'status', coalesce(o.body->>'outcome', 'unknown'),
        'project', nullif(o.body->>'project', ''),
        'created_at', o.at,
        'updated_at', o.at,
        'holder', o.host
      ) from outcome_rows o order by o.at desc limit 1)
    ),
    'queue_events', coalesce((
      select jsonb_agg(jsonb_build_object(
        'msg_id', aq.msg_id,
        'gen', aq.gen,
        'archived', aq.archived,
        'enqueued_at', aq.enqueued_at,
        'vt', aq.vt,
        'intent', nullif(aq.message->>'intent', '')
      ) order by aq.enqueued_at asc, aq.msg_id asc)
      from all_q aq
    ), '[]'::jsonb),
    'holds', coalesce((
      select jsonb_agg(jsonb_build_object(
        'msg_id', hr.msg_id,
        'gen', hr.gen,
        'host', hr.host,
        'at', hr.at
      ) order by hr.at asc, hr.gen asc)
      from hold_rows hr
    ), '[]'::jsonb),
    'outcomes', coalesce((
      select jsonb_agg(jsonb_build_object(
        'msg_id', o.msg_id,
        'gen', o.gen,
        'host', o.host,
        'at', o.at,
        'outcome', o.body->>'outcome',
        'kind', o.body->>'kind',
        'what', o.body->>'what',
        'landed_sha', o.body->>'landedSha',
        'spent_pico', o.body->>'spentPico',
        'wall_seconds', o.body->>'wallS'
      ) order by o.at asc, o.msg_id asc)
      from outcome_rows o
    ), '[]'::jsonb),
    'lineage', coalesce((select jsonb_agg(to_jsonb(lr)) from lineage_rows lr), '[]'::jsonb),
    'incident', (select to_jsonb(li) from linked_inc li)
  )
end::text`;
      const r = await runCachedPsql(JSON.stringify(["flight.v1", runId]), sql, [["id", runId]], refresh);
      if (!r.ok) return failClosed(res, headers, "flight.v1", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", view: "flight.v1", detail: "run not found" });
      const flightData = buildFlightTimeline(objOf(r.json));
      return sendJson(res, 200, headers, {
        view: "flight.v1",
        tenant,
        project: flightData.project ?? project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: flightData,
      });
    }

    if (url.pathname === "/v1/views/item.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const itemId = url.searchParams.get("id") ?? "";
      if (!isNonEmptyParam(itemId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "item.v1", detail: "id is required" });
      }
      const sql = `with target_item as (
  select it.item_id, it.slug, it.title, it.status, it.priority, it.files,
    extract(epoch from it.created_at)::bigint as created_at,
    extract(epoch from it.updated_at)::bigint as updated_at,
    ini.slug as initiative_slug, ini.title as initiative_title,
    (select h.payload->>'project' from lung.project_provider_history h where h.project_id = it.project_id order by h.recorded_at desc, h.version desc limit 1) as project_slug
  from lung.items it
  left join lung.initiatives ini on ini.initiative_id = it.initiative_id
  where it.item_id::text = :'id' or it.slug = :'id'
  limit 1
),
live_msg as (
  select q.msg_id, q.read_ct as gen, q.message,
    h.host as holder,
    case when h.at is not null then greatest(0, floor(extract(epoch from (clock_timestamp() - h.at))))::bigint else null end as lease_age_seconds,
    floor(extract(epoch from q.enqueued_at))::bigint as enqueued_at,
    floor(extract(epoch from q.vt))::bigint as vt,
    case
      when q.vt > clock_timestamp() and h.host is not null then 'claimed'
      else 'pending'
    end as live_status
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
  where coalesce(q.message->>'id', '') = :'id' or q.msg_id::text = :'id'
     or exists (select 1 from target_item ti where coalesce(q.message->>'id', '') in (ti.item_id::text, ti.slug))
  order by q.msg_id desc limit 1
),
latest_out as (
  select o.msg_id, o.gen, o.host, floor(extract(epoch from o.at))::bigint as at, o.body, a.message as archived_message,
    floor(extract(epoch from a.enqueued_at))::bigint as enqueued_at
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool'
    and coalesce(a.message->>'kind', '') <> 'outcome_wake'
    and (o.msg_id::text = :'id' or coalesce(a.message->>'id', '') = :'id'
      or exists (select 1 from target_item ti where coalesce(a.message->>'id', '') in (ti.item_id::text, ti.slug)))
  order by o.at desc limit 1
),
follow_up_wake as (
  select
    w.msg_id,
    floor(extract(epoch from w.enqueued_at))::bigint as enqueued_at,
    floor(extract(epoch from w.archived_at))::bigint as archived_at,
    w.message as archived_message,
    wo.host,
    floor(extract(epoch from wo.at))::bigint as at,
    wo.gen,
    wo.body
  from latest_out lo
  join pgmq.a_pool w on w.message->>'kind' = 'outcome_wake'
    and w.message->>'item_id' = coalesce(nullif(lo.archived_message->>'id', ''),lo.body->>'id')
    and nullif(w.message->>'project', '') = coalesce(
      nullif(lo.archived_message->>'project', ''),
      nullif(lo.body->>'project', ''),
      (select nullif(ti.project_slug, '') from target_item ti)
    )
    and coalesce(nullif(w.message->>'generation', ''), nullif(w.message->>'gen', '')) = lo.gen::text
  left join lung.outcome wo on wo.q = 'pool' and wo.msg_id = w.msg_id
  order by coalesce(wo.at, w.archived_at, w.enqueued_at) desc, w.msg_id desc
  limit 1
),
lineage_rows as (
  select jsonb_build_object(
    'lineage_id', il.lineage_id::text,
    'item_id', il.item_id::text,
    'supersedes_item_id', il.supersedes_item_id::text,
    'resolved_by_item_id', il.resolved_by_item_id::text,
    'resolved_by_commit', il.resolved_by_commit,
    'remediation_note', il.remediation_note,
    'created_at', floor(extract(epoch from il.created_at))::bigint
  ) as obj
  from lung.item_lineage il
  where il.item_id::text = :'id' or il.supersedes_item_id::text = :'id' or il.resolved_by_item_id::text = :'id'
     or exists (select 1 from target_item ti where il.item_id = ti.item_id or il.supersedes_item_id = ti.item_id or il.resolved_by_item_id = ti.item_id)
  order by il.created_at asc
),
linked_inc as (
  select inc.incident_id::text as incident_id, inc.pattern_key, inc.title, inc.status,
    inc.fix_item_id::text as fix_item_id, inc.resolved_by_commit
  from lung.incident_occurrences io
  join lung.incidents inc on inc.incident_id = io.incident_id
  where io.item_id = :'id'
     or exists (select 1 from target_item ti where io.item_id in (ti.item_id::text, ti.slug))
     or exists (select 1 from latest_out lo where io.q = 'pool' and io.msg_id = lo.msg_id)
     or exists (select 1 from live_msg lm where io.q = 'pool' and io.msg_id = lm.msg_id)
  order by io.created_at desc limit 1
)
select case
  when not exists (select 1 from target_item) and not exists (select 1 from live_msg) and not exists (select 1 from latest_out) then null
  else jsonb_build_object(
    'item', coalesce(
      (select jsonb_build_object(
        'id', ti.item_id::text, 'slug', ti.slug,
        'title', coalesce((select nullif(lm.message->>'title', '') from live_msg lm), (select nullif(lo.archived_message->>'title', '') from latest_out lo), ti.title),
        'status', case when exists (select 1 from live_msg lm where lm.live_status = 'claimed') then 'claimed' else ti.status end,
        'priority', ti.priority, 'files', ti.files,
        'project', coalesce(nullif(ti.project_slug, ''), (select nullif(lm.message->>'project', '') from live_msg lm), (select nullif(lo.body->>'project', '') from latest_out lo)),
        'initiative_slug', ti.initiative_slug, 'initiative_title', ti.initiative_title,
        'created_at', ti.created_at, 'updated_at', ti.updated_at,
        'host', (select lm.holder from live_msg lm),
        'holder', (select lm.holder from live_msg lm),
        'lease_age_seconds', (select lm.lease_age_seconds from live_msg lm),
        'prompt', coalesce((select nullif(lm.message->>'intent', '') from live_msg lm), (select nullif(lo.archived_message->>'intent', '') from latest_out lo)),
        'intent', coalesce((select nullif(lm.message->>'intent', '') from live_msg lm), (select nullif(lo.archived_message->>'intent', '') from latest_out lo)),
        'deps', coalesce((select lm.message->'deps' from live_msg lm), '[]'::jsonb),
        'class', (select nullif(lm.message->>'class', '') from live_msg lm),
        'enqueued_at', coalesce((select lm.enqueued_at from live_msg lm), (select lo.enqueued_at from latest_out lo)),
        'vt', (select lm.vt from live_msg lm)
      ) from target_item ti),
      (select jsonb_build_object(
        'id', coalesce(nullif(lm.message->>'id', ''), :'id'),
        'slug', coalesce(nullif(lm.message->>'id', ''), :'id'),
        'title', coalesce(nullif(lm.message->>'title', ''), split_part(coalesce(lm.message->>'intent', ''), E'\n', 1)),
        'status', lm.live_status,
        'priority', case when (lm.message->>'priority') ~ '^[0-9]+$' then (lm.message->>'priority')::int else 0 end,
        'files', '[]'::jsonb,
        'project', nullif(lm.message->>'project', ''),
        'initiative_slug', null, 'initiative_title', null,
        'created_at', lm.enqueued_at, 'updated_at', lm.enqueued_at,
        'host', lm.holder,
        'holder', lm.holder,
        'lease_age_seconds', lm.lease_age_seconds,
        'prompt', nullif(lm.message->>'intent', ''),
        'intent', nullif(lm.message->>'intent', ''),
        'deps', coalesce(lm.message->'deps', '[]'::jsonb),
        'class', nullif(lm.message->>'class', ''),
        'enqueued_at', lm.enqueued_at,
        'vt', lm.vt
      ) from live_msg lm),
      (select jsonb_build_object(
        'id', :'id', 'slug', :'id',
        'title', coalesce(nullif(lo.archived_message->>'title', ''), split_part(coalesce(nullif(lo.body->>'what', ''), nullif(lo.body->>'intent', ''), lo.archived_message->>'intent', ''), E'\n', 1)),
        'status', coalesce(lo.body->>'outcome', 'unknown'),
        'priority', 0, 'files', '[]'::jsonb,
        'project', coalesce(nullif(lo.body->>'project', ''), nullif(lo.archived_message->>'project', '')),
        'initiative_slug', null, 'initiative_title', null,
        'created_at', coalesce(lo.enqueued_at, lo.at), 'updated_at', lo.at,
        'enqueued_at', lo.enqueued_at,
        'prompt', coalesce(nullif(lo.archived_message->>'intent', ''), nullif(lo.body->>'intent', '')),
        'intent', coalesce(nullif(lo.archived_message->>'intent', ''), nullif(lo.body->>'intent', ''))
      ) from latest_out lo)
    ),
    'outcome', (select jsonb_build_object(
      'msg_id', lo.msg_id, 'host', lo.host, 'at', lo.at,
      'outcome', lo.body->>'outcome', 'kind', lo.body->>'kind',
      'what', lo.body->>'what', 'landed_sha', case
        when (lo.body->>'landedCommit') ~ '^[0-9a-fA-F]{40}$' or (lo.body->>'landedCommit') ~ '^[0-9a-fA-F]{64}$'
          then lo.body->>'landedCommit'
        when nullif(lo.body->>'landedSha', '') in ('plan_wave', 'plan_wa')
          then null
        else nullif(lo.body->>'landedSha', '')
      end,
      'spent_pico', lo.body->>'spentPico',
      'spent_exact', case when jsonb_typeof(lo.body->'spentExact') = 'boolean' then (lo.body->>'spentExact')::boolean else null end,
      'observed_agent_pico', case when (lo.body->'recovery'->>'observedAgentPico') ~ '^[0-9]+$' then lo.body->'recovery'->>'observedAgentPico' else null end,
      'wall_seconds', lo.body->>'wallS',
      'stages_s', lo.body->'stagesS',
      'cause', lo.body->'cause'
    ) from latest_out lo),
    'follow_up', (select jsonb_build_object(
      'msg_id', fw.msg_id,
      'kind', fw.archived_message->>'kind',
      'item_id', fw.archived_message->>'item_id',
      'project', fw.archived_message->>'project',
      'generation', coalesce(nullif(fw.archived_message->>'generation', ''), nullif(fw.archived_message->>'gen', '')),
      'enqueued_at', fw.enqueued_at,
      'archived_at', fw.archived_at,
      'host', fw.host,
      'at', coalesce(fw.at, fw.archived_at),
      'outcome', coalesce(fw.body->>'outcome', case when fw.archived_at is not null then 'archived' else null end),
      'what', fw.body->>'what',
      'cause', fw.body->'cause'
    ) from follow_up_wake fw),
    'lineage', coalesce((select jsonb_agg(obj) from lineage_rows), '[]'::jsonb),
    'incident', (select to_jsonb(li) from linked_inc li)
  )
end::text`;
      const r = await runCachedPsql(JSON.stringify(["item.v1", itemId.trim()]), sql, [["id", itemId.trim()]], refresh);
      if (!r.ok) return failClosed(res, headers, "item.v1", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", view: "item.v1", detail: "item not found" });
      const itemData = objOf(r.json);
      return sendJson(res, 200, headers, {
        view: "item.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          ...itemData,
          case_narrative: hydrateItemCaseNarrative(itemData),
        },
      });
    }

    if (url.pathname === "/v1/views/incident.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const incidentId = url.searchParams.get("id") ?? "";
      if (!isNonEmptyParam(incidentId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "incident.v1", detail: "id is required" });
      }
      const sql = `select case
  when inc.incident_id is null then null
  else jsonb_build_object(
    'incident', jsonb_build_object(
      'incident_id', inc.incident_id::text,
      'pattern_key', inc.pattern_key,
      'title', inc.title,
      'status', inc.status,
      'fix_item_id', inc.fix_item_id::text,
      'resolved_by_commit', inc.resolved_by_commit,
      'created_at', floor(extract(epoch from inc.created_at))::bigint,
      'resolved_at', case when inc.resolved_at is null then null else floor(extract(epoch from inc.resolved_at))::bigint end
    ),
    'occurrences', coalesce((
      select jsonb_agg(jsonb_build_object(
        'occurrence_id', io.occurrence_id::text,
        'q', io.q,
        'msg_id', io.msg_id,
        'item_id', io.item_id,
        'created_at', floor(extract(epoch from io.created_at))::bigint
      ) order by io.created_at desc)
      from lung.incident_occurrences io where io.incident_id = inc.incident_id
    ), '[]'::jsonb),
    'fix_item', (
      select jsonb_build_object(
        'item_id', it.item_id::text,
        'slug', it.slug,
        'title', it.title,
        'status', it.status
      )
      from lung.items it where it.item_id = inc.fix_item_id
    )
  )
end::text
from (select null::uuid as dummy) d
left join lung.incidents inc on inc.incident_id::text = :'id'`;
      const r = await runCachedPsql(JSON.stringify(["incident.v1", incidentId.trim()]), sql, [["id", incidentId.trim()]], refresh);
      if (!r.ok) return failClosed(res, headers, "incident.v1", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", view: "incident.v1", detail: "incident not found" });
      const incData = objOf(r.json);
      return sendJson(res, 200, headers, {
        view: "incident.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          ...incData,
          case_narrative: hydrateIncidentCaseNarrative(incData),
        },
      });
    }

    if (url.pathname === "/v1/views/initiative.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const slug = url.searchParams.get("slug") ?? "";
      if (!isNonEmptyParam(slug)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "initiative.v1", detail: "slug is required" });
      }
      const sql = `with live_holds as (
  select distinct coalesce(nullif(q.message->>'id', ''), '') as slug
  from lung.hold h
  join pgmq.q_pool q on q.msg_id = h.msg_id
  where h.q = 'pool' and q.vt > clock_timestamp()
),
ini_items as (
  select
    it.initiative_id,
    it.item_id,
    it.slug,
    it.title,
    case
      when it.status in ('ready', 'queued', 'claimed') and lh.slug is not null then 'running'
      else it.status
    end as live_status,
    it.priority
  from lung.items it
  left join live_holds lh on lh.slug = it.slug
),
ini_counts as (
  select
    initiative_id,
    count(*) filter (where live_status = 'running') as running_cnt,
    count(*) filter (where live_status in ('ready', 'queued', 'claimed')) as left_cnt,
    count(*) filter (where live_status = 'blocked') as blocked_cnt
  from ini_items
  group by initiative_id
)
select case
  when ini.initiative_id is null then null
  else jsonb_build_object(
    'initiative', jsonb_build_object(
      'initiative_id', ini.initiative_id::text,
      'slug', ini.slug,
      'goal_slug', case when g.slug = 'unassigned' then null else g.slug end,
      'title', ini.title,
      'summary', ini.summary,
      'status', ini.status,
      'next_step', case
        when ini.status in ('completed', 'abandoned', 'paused') or (ini.status = 'proposed' and ini.next_step = 'none') then 'none'
        when coalesce(ic.running_cnt, 0) > 0 then 'verify_outcome'
        when coalesce(ic.left_cnt, 0) > 0 then 'dispatch_ready'
        when ini.waiting_on_kind = 'ask' and exists (select 1 from lung.asks a where a.status = 'open' and (a.ask_id = ini.waiting_ask_id or a.evidence_refs->>'initiative_slug' = ini.slug or a.evidence_refs->>'initiative_id' = ini.initiative_id::text)) then 'wait_for_ask'
        when ini.next_step = 'close' then 'close'
        else 'plan_items'
      end,
      'next_step_note', ini.next_step_note,
      'waiting_on_kind', ini.waiting_on_kind,
      'waiting_on_ref', ini.waiting_on_ref,
      'waiting_ask_id', ini.waiting_ask_id::text,
      'priority', ini.priority,
      'progress_evidence', ini.progress_evidence
    ),
    'items', coalesce((
      select jsonb_agg(jsonb_build_object(
        'item_id', it.item_id::text,
        'slug', it.slug,
        'title', it.title,
        'status', case when it.live_status = 'running' then 'claimed' else it.live_status end,
        'priority', it.priority
      ) order by
        case it.live_status when 'running' then 0 when 'queued' then 1 when 'ready' then 2 when 'blocked' then 3 when 'landed' then 4 else 5 end,
        it.priority asc, it.slug asc)
      from ini_items it where it.initiative_id = ini.initiative_id
    ), '[]'::jsonb),
    'open_asks', coalesce((
      select jsonb_agg(jsonb_build_object(
        'ask_id', a.ask_id::text,
        'question', a.question,
        'reason_code', a.reason_code,
        'why_yours', a.why_yours,
        'worst_consequence', a.worst_consequence,
        'options', a.options,
        'silence_default', a.silence_default,
        'status', a.status,
        'stage', a.stage,
        'floored', a.floored,
        'priority_rank', a.priority_rank
      ) order by a.priority_rank asc, a.ask_id asc)
      from lung.asks a
      where a.status = 'open'
        and (a.ask_id = ini.waiting_ask_id
             or a.evidence_refs->>'initiative_slug' = ini.slug
             or a.evidence_refs->>'initiative_id' = ini.initiative_id::text)
    ), '[]'::jsonb)
  )
end::text
from (select null::uuid as dummy) d
left join lung.initiatives ini on ini.slug = :'slug' or ini.initiative_id::text = :'slug'
left join lung.goals g on g.goal_id = ini.goal_id
left join ini_counts ic on ic.initiative_id = ini.initiative_id`;
      const r = await runCachedPsql(JSON.stringify(["initiative.v1", slug.trim()]), sql, [["slug", slug.trim()]], refresh);
      if (!r.ok) return failClosed(res, headers, "initiative.v1", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", view: "initiative.v1", detail: "initiative not found" });
      return sendJson(res, 200, headers, {
        view: "initiative.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: r.json,
      });
    }

    if (url.pathname === "/v1/views/steward-update.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const projParam = (project ?? "").trim();
      const sql = `with ranked_reports as (
  select
    sr.report_id::text as report_id,
    sr.project_id::text as project_id,
    sr.steward_identity_id::text as steward_identity_id,
    sr.recipient,
    sr.report_body,
    sr.summary_text,
    sr.narrative_md,
    floor(extract(epoch from sr.reported_at))::bigint as reported_at,
    coalesce(
      nullif(sr.report_body->>'steward', ''),
      sr.steward_identity_id::text
    ) as steward,
    coalesce(
      (select h.payload->>'project' from lung.project_provider_history h where h.project_id = sr.project_id order by h.recorded_at desc, h.version desc limit 1),
      nullif(sr.report_body->>'project', '')
    ) as project_slug,
    row_number() over (
      partition by sr.project_id, coalesce(nullif(sr.report_body->>'steward', ''), sr.steward_identity_id::text)
      order by (coalesce(btrim(sr.narrative_md), '') <> '') desc, sr.reported_at desc, sr.report_id desc
    ) as rn
  from lung.steward_reports sr
  where (
    nullif(:'project', '') is null
    or sr.report_body->>'project' = :'project'
    or sr.project_id::text = :'project'
  )
),
latest_per_steward as (
  select *
  from ranked_reports
  where rn = 1
  order by reported_at desc, report_id desc
),
report_rows as (
  select jsonb_build_object(
    'report_id', tr.report_id,
    'project_id', tr.project_id,
    'project', tr.project_slug,
    'steward', tr.steward,
    'steward_identity_id', tr.steward_identity_id,
    'recipient', tr.recipient,
    'summary_text', tr.summary_text,
    'narrative', coalesce(
      nullif(tr.narrative_md, ''),
      nullif(tr.report_body->>'narrative', ''),
      nullif(tr.report_body->>'summary', ''),
      tr.summary_text
    ),
    'reported_at', tr.reported_at,
    'mentioned_refs', coalesce(
      case when jsonb_typeof(tr.report_body->'mentioned_refs') = 'array' then tr.report_body->'mentioned_refs' else null end,
      '[]'::jsonb
    )
  ) as obj
  from latest_per_steward tr
)
select jsonb_build_object(
  'report', (select obj from report_rows limit 1),
  'reports', coalesce((select jsonb_agg(obj) from report_rows), '[]'::jsonb)
)::text`;
      const r = await runCachedPsql(JSON.stringify(["steward-update.v1", projParam]), sql, [["project", projParam]], refresh);
      if (!r.ok) return failClosed(res, headers, "steward-update.v1", r);
      const raw = objOf(r.json);
      const validKinds = new Set(["initiative", "decision", "incident", "item"]);
      const normalizeReport = (entry: unknown) => {
        if (!entry || typeof entry !== "object" || Array.isArray(entry)) return null;
        const rawRep = entry as Record<string, unknown>;
        return {
          report_id: String(rawRep.report_id ?? ""),
          project_id: String(rawRep.project_id ?? ""),
          project: typeof rawRep.project === "string" && rawRep.project ? rawRep.project : null,
          steward: String(rawRep.steward ?? rawRep.steward_identity_id ?? "steward"),
          steward_identity_id: String(rawRep.steward_identity_id ?? ""),
          recipient: String(rawRep.recipient ?? "owner"),
          summary_text: String(rawRep.summary_text ?? ""),
          narrative: String(rawRep.narrative ?? rawRep.summary_text ?? ""),
          reported_at: typeof rawRep.reported_at === "number" ? rawRep.reported_at : 0,
          mentioned_refs: arrOf(rawRep.mentioned_refs)
            .map((mEntry) => {
              const m = objOf(mEntry);
              const kind = String(m.kind ?? "");
              const id = String(m.id ?? "").trim();
              const label = String(m.label ?? id).trim();
              if (!validKinds.has(kind) || !id) return null;
              return { kind, id, label: label || id };
            })
            .filter((x): x is { kind: string; id: string; label: string } => x !== null),
        };
      };
      const rawReports = arrOf(raw.reports)
        .map(normalizeReport)
        .filter((x): x is NonNullable<ReturnType<typeof normalizeReport>> => x !== null);
      const single = normalizeReport(raw.report);
      const reports = rawReports.length > 0 ? rawReports : (single ? [single] : []);
      const report = single ?? reports[0] ?? null;
      return sendJson(res, 200, headers, {
        view: "steward-update.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: { report, reports },
      });
    }

    if (url.pathname === "/v1/views/reports.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const pg = parsePagination(url.searchParams);
      if (!pg.ok) return sendJson(res, 400, headers, { error: "bad_request", view: "reports.v1", detail: pg.detail });
      const rawStewardId = url.searchParams.get("steward_id");
      const stewardId = rawStewardId === null ? "" : rawStewardId.trim();
      if (stewardId && !isSafeStewardIdent(stewardId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "reports.v1", detail: "steward_id must be a valid identifier" });
      }
      const projParam = (project ?? "").trim();
      const sql = `with all_reports as (
  select
    sr.report_id::text as report_id,
    sr.project_id::text as project_id,
    coalesce(
      (select p.slug from lung.projects p where p.project_id = sr.project_id limit 1),
      (select h.payload->>'project' from lung.project_provider_history h where h.project_id = sr.project_id order by h.recorded_at desc, h.version desc limit 1),
      nullif(sr.report_body->>'project', '')
    ) as project_slug,
    coalesce(
      nullif(sr.report_body->>'steward', ''),
      (select id.slug from lung.identities id where id.identity_id = sr.steward_identity_id limit 1),
      sr.steward_identity_id::text
    ) as steward,
    sr.steward_identity_id::text as steward_identity_id,
    sr.recipient,
    sr.summary_text,
    coalesce(
      nullif(sr.narrative_md, ''),
      nullif(sr.report_body->>'narrative', ''),
      nullif(sr.report_body->>'summary', ''),
      sr.summary_text
    ) as narrative,
    sr.report_body,
    sr.cursor_outcome_at_us,
    sr.cursor_outcome_msg_id,
    floor(extract(epoch from sr.reported_at))::bigint as reported_at,
    coalesce(
      case when jsonb_typeof(sr.report_body->'mentioned_refs') = 'array' then sr.report_body->'mentioned_refs' else null end,
      '[]'::jsonb
    ) as mentioned_refs
  from lung.steward_reports sr
),
filtered_reports as (
  select *
  from all_reports r
  where (nullif(:'project', '') is null or r.project_slug = :'project' or r.project_id = :'project')
    and (nullif(:'steward_id', '') is null or r.steward_identity_id = :'steward_id' or r.steward = :'steward_id')
    and (nullif(:'status', '') is null or lower(coalesce(r.report_body->>'status', '')) = :'status')
    and (
      nullif(:'q', '') is null
      or lower(r.summary_text || ' ' || r.narrative || ' ' || r.steward || ' ' || coalesce(r.project_slug, '') || ' ' || r.recipient) like '%' || lower(:'q') || '%'
    )
  order by r.reported_at desc, r.report_id desc
),
all_cursors as (
  select
    sc.project_id::text as project_id,
    coalesce(
      (select p.slug from lung.projects p where p.project_id = sc.project_id limit 1),
      (select h.payload->>'project' from lung.project_provider_history h where h.project_id = sc.project_id order by h.recorded_at desc, h.version desc limit 1),
      (select nullif(sr2.report_body->>'project', '') from lung.steward_reports sr2 where sr2.project_id = sc.project_id and nullif(sr2.report_body->>'project', '') is not null order by sr2.reported_at desc limit 1)
    ) as project_slug,
    sc.steward_identity_id::text as steward_identity_id,
    coalesce(
      (select id.slug from lung.identities id where id.identity_id = sc.steward_identity_id limit 1),
      (select nullif(sr2.report_body->>'steward', '') from lung.steward_reports sr2 where sr2.steward_identity_id = sc.steward_identity_id and nullif(sr2.report_body->>'steward', '') is not null order by sr2.reported_at desc limit 1)
    ) as steward,
    case when sc.last_seen_outcome_at is null then null else to_char(sc.last_seen_outcome_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"') end as last_seen_outcome_at,
    sc.last_seen_outcome_msg_id,
    case when sc.last_seen_ask_at is null then null else to_char(sc.last_seen_ask_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"') end as last_seen_ask_at,
    case when sc.last_reported_at is null then null else to_char(sc.last_reported_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"') end as last_reported_at,
    sc.last_reported_status,
    case when sc.updated_at is null then null else to_char(sc.updated_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"') end as updated_at
  from lung.steward_cursors sc
),
filtered_cursors as (
  select *
  from all_cursors c
  where (nullif(:'project', '') is null or c.project_slug = :'project' or c.project_id = :'project')
    and (nullif(:'steward_id', '') is null or c.steward_identity_id = :'steward_id' or c.steward = :'steward_id')
  order by c.updated_at desc nulls last, c.project_id asc, c.steward_identity_id asc
)
select jsonb_build_object(
  'reports', coalesce((
    select jsonb_agg(jsonb_build_object(
      'report_id', p.report_id,
      'project_id', p.project_id,
      'project', p.project_slug,
      'steward', p.steward,
      'steward_identity_id', p.steward_identity_id,
      'recipient', p.recipient,
      'summary_text', p.summary_text,
      'narrative', p.narrative,
      'report_body', p.report_body,
      'cursor_outcome_at_us', p.cursor_outcome_at_us,
      'cursor_outcome_msg_id', p.cursor_outcome_msg_id,
      'reported_at', p.reported_at,
      'mentioned_refs', p.mentioned_refs
    ))
    from (select * from filtered_reports limit :'limit'::int offset :'offset'::int) p
  ), '[]'::jsonb),
  'cursors', coalesce((
    select jsonb_agg(jsonb_build_object(
      'project_id', c.project_id,
      'project', c.project_slug,
      'steward_identity_id', c.steward_identity_id,
      'steward', c.steward,
      'last_seen_outcome_at', c.last_seen_outcome_at,
      'last_seen_outcome_msg_id', c.last_seen_outcome_msg_id,
      'last_seen_ask_at', c.last_seen_ask_at,
      'last_reported_at', c.last_reported_at,
      'last_reported_status', c.last_reported_status,
      'updated_at', c.updated_at
    ))
    from filtered_cursors c
  ), '[]'::jsonb),
  'total', (select count(*)::int from filtered_reports),
  'limit', :'limit'::int,
  'offset', :'offset'::int
)::text`;
      const r = await runCachedPsql(
        JSON.stringify(["reports.v1", projParam, stewardId, pg.value.limit, pg.value.offset, pg.value.status, pg.value.q]),
        sql,
        [
          ["project", projParam],
          ["steward_id", stewardId],
          ["limit", String(pg.value.limit)],
          ["offset", String(pg.value.offset)],
          ["status", pg.value.status],
          ["q", pg.value.q],
        ],
        refresh,
      );
      if (!r.ok) return failClosed(res, headers, "reports.v1", r);
      const raw = objOf(r.json);
      const validKinds = new Set(["initiative", "decision", "incident", "item"]);
      const reports = arrOf(raw.reports)
        .filter((entry): entry is Record<string, unknown> => Boolean(entry) && typeof entry === "object" && !Array.isArray(entry))
        .map((rawRep) => ({
          report_id: String(rawRep.report_id ?? ""),
          project_id: String(rawRep.project_id ?? ""),
          project: typeof rawRep.project === "string" && rawRep.project ? rawRep.project : null,
          steward: String(rawRep.steward ?? rawRep.steward_identity_id ?? "steward"),
          steward_identity_id: String(rawRep.steward_identity_id ?? ""),
          recipient: String(rawRep.recipient ?? "owner"),
          summary_text: String(rawRep.summary_text ?? ""),
          narrative: String(rawRep.narrative ?? rawRep.summary_text ?? ""),
          report_body: objOf(rawRep.report_body),
          cursor_outcome_at_us: typeof rawRep.cursor_outcome_at_us === "number" ? rawRep.cursor_outcome_at_us : 0,
          cursor_outcome_msg_id: typeof rawRep.cursor_outcome_msg_id === "number" ? rawRep.cursor_outcome_msg_id : 0,
          reported_at: typeof rawRep.reported_at === "number" ? rawRep.reported_at : 0,
          mentioned_refs: arrOf(rawRep.mentioned_refs)
            .map((mEntry) => {
              const m = objOf(mEntry);
              const kind = String(m.kind ?? "");
              const id = String(m.id ?? "").trim();
              const label = String(m.label ?? id).trim();
              if (!validKinds.has(kind) || !id) return null;
              return { kind, id, label: label || id };
            })
            .filter((x): x is { kind: string; id: string; label: string } => x !== null),
        }));
      const cursors = arrOf(raw.cursors)
        .filter((entry): entry is Record<string, unknown> => Boolean(entry) && typeof entry === "object" && !Array.isArray(entry))
        .map((c) => ({
          project_id: String(c.project_id ?? ""),
          project: typeof c.project === "string" && c.project ? c.project : null,
          steward_identity_id: String(c.steward_identity_id ?? ""),
          steward: typeof c.steward === "string" && c.steward ? c.steward : null,
          last_seen_outcome_at: typeof c.last_seen_outcome_at === "string" && c.last_seen_outcome_at ? c.last_seen_outcome_at : null,
          last_seen_outcome_msg_id: typeof c.last_seen_outcome_msg_id === "number" ? c.last_seen_outcome_msg_id : 0,
          last_seen_ask_at: typeof c.last_seen_ask_at === "string" && c.last_seen_ask_at ? c.last_seen_ask_at : null,
          last_reported_at: typeof c.last_reported_at === "string" && c.last_reported_at ? c.last_reported_at : null,
          last_reported_status: typeof c.last_reported_status === "string" ? c.last_reported_status : "",
          updated_at: typeof c.updated_at === "string" && c.updated_at ? c.updated_at : null,
        }));
      return sendJson(res, 200, headers, {
        view: "reports.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          reports,
          cursors,
          total: typeof raw.total === "number" ? raw.total : reports.length,
          limit: typeof raw.limit === "number" ? raw.limit : pg.value.limit,
          offset: typeof raw.offset === "number" ? raw.offset : pg.value.offset,
        },
      });
    }

    if (url.pathname === "/v1/views/graveyard.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const pg = parsePagination(url.searchParams);
      if (!pg.ok) return sendJson(res, 400, headers, { error: "bad_request", view: "graveyard.v1", detail: pg.detail });
      const kindParam = (url.searchParams.get("kind") ?? "").trim().toLowerCase();
      if (kindParam && kindParam !== "initiative" && kindParam !== "decision" && kindParam !== "incident") {
        return sendJson(res, 400, headers, { error: "bad_request", view: "graveyard.v1", detail: "kind must be initiative, decision, or incident" });
      }
      const sql = `with entries as (
  select
    'initiative' as kind,
    ini.initiative_id::text as id,
    ini.slug as ref,
    ini.title as title,
    ini.status as status,
    coalesce(nullif(ini.next_step_note, ''), nullif(ini.summary, ''), 'Abandoned initiative') as why,
    nullif(ini.waiting_on_ref, '') as superseded_by,
    (select h.payload->>'project' from lung.project_provider_history h where h.project_id = ini.project_id order by h.recorded_at desc, h.version desc limit 1) as project,
    floor(extract(epoch from ini.updated_at))::bigint as died_at
  from lung.initiatives ini
  where ini.status = 'abandoned'
  union all
  select
    'decision' as kind,
    d.decision_id::text as id,
    '#' || lpad(d.decision_number::text, 4, '0') as ref,
    d.title as title,
    d.status as status,
    coalesce(
      nullif(d.sections->>'consequences', ''),
      nullif(d.sections->>'decision', ''),
      nullif(d.sections->>'context', ''),
      case when d.status = 'superseded' then 'Superseded by a newer decision' else 'Rejected decision' end
    ) as why,
    (
      select '#' || lpad(d2.decision_number::text, 4, '0')
      from lung.decision_links dl
      join lung.decisions d2 on d2.decision_id = dl.from_decision_id
      where dl.to_decision_id = d.decision_id and dl.link_kind = 'supersedes'
      order by d2.decision_number desc
      limit 1
    ) as superseded_by,
    null::text as project,
    floor(extract(epoch from coalesce(d.decided_at, d.updated_at)))::bigint as died_at
  from lung.decisions d
  where d.status in ('rejected', 'superseded')
  union all
  select
    'incident' as kind,
    inc.incident_id::text as id,
    inc.pattern_key as ref,
    inc.title as title,
    inc.status as status,
    coalesce(
      case when inc.resolved_by_commit is not null then 'Resolved by commit ' || inc.resolved_by_commit else null end,
      'Resolved systemic incident'
    ) as why,
    coalesce(inc.resolved_by_commit, inc.fix_item_id::text) as superseded_by,
    null::text as project,
    floor(extract(epoch from coalesce(inc.resolved_at, inc.created_at)))::bigint as died_at
  from lung.incidents inc
  where inc.status = 'resolved'
),
filtered as (
  select *
  from entries e
  where (nullif(:'kind', '') is null or e.kind = :'kind')
    and (
      nullif(:'q', '') is null
      or lower(e.title || ' ' || e.ref || ' ' || e.why || ' ' || e.status) like '%' || lower(:'q') || '%'
    )
  order by e.died_at desc, e.kind asc, e.ref asc
)
select jsonb_build_object(
  'entries', coalesce((
    select jsonb_agg(to_jsonb(p))
    from (select * from filtered limit :'limit'::int offset :'offset'::int) p
  ), '[]'::jsonb),
  'total', (select count(*)::int from filtered),
  'limit', :'limit'::int,
  'offset', :'offset'::int
)::text`;
      const r = await runCachedPsql(
        JSON.stringify(["graveyard.v1", pg.value.limit, pg.value.offset, kindParam, pg.value.q]),
        sql,
        [
          ["limit", String(pg.value.limit)],
          ["offset", String(pg.value.offset)],
          ["kind", kindParam],
          ["q", pg.value.q],
        ],
        refresh,
      );
      if (!r.ok) return failClosed(res, headers, "graveyard.v1", r);
      const raw = objOf(r.json);
      const entries = arrOf(raw.entries).map((entry) => {
        const e = objOf(entry);
        return {
          kind: String(e.kind ?? "incident"),
          id: String(e.id ?? ""),
          ref: String(e.ref ?? ""),
          title: String(e.title ?? ""),
          status: String(e.status ?? ""),
          why: String(e.why ?? ""),
          superseded_by: typeof e.superseded_by === "string" && e.superseded_by ? e.superseded_by : null,
          project: typeof e.project === "string" && e.project ? e.project : null,
          died_at: typeof e.died_at === "number" ? e.died_at : 0,
        };
      });
      return sendJson(res, 200, headers, {
        view: "graveyard.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          entries,
          total: typeof raw.total === "number" ? raw.total : entries.length,
          limit: typeof raw.limit === "number" ? raw.limit : pg.value.limit,
          offset: typeof raw.offset === "number" ? raw.offset : pg.value.offset,
        },
      });
    }

    if (url.pathname === "/v1/views/ask.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const askId = url.searchParams.get("id") ?? "";
      if (!isNonEmptyParam(askId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "ask.v1", detail: "id is required" });
      }
      const sql = `select case
  when a.ask_id is null then null
  else jsonb_build_object(
    'ask_id', a.ask_id::text,
    'question', a.question,
    'reason_code', a.reason_code,
    'why_yours', a.why_yours,
    'worst_consequence', a.worst_consequence,
    'options', a.options,
    'silence_default', a.silence_default,
    'evidence_refs', a.evidence_refs,
    'status', a.status,
    'stage', a.stage,
    'floored', a.floored,
    'priority_rank', a.priority_rank,
    'version', a.version,
    'created_at', floor(extract(epoch from a.created_at))::bigint,
    'updated_at', floor(extract(epoch from a.updated_at))::bigint
  )
end::text
from (select null::uuid as dummy) d
left join lung.asks a on a.ask_id::text = :'id'`;
      const r = await runCachedPsql(JSON.stringify(["ask.v1", askId.trim()]), sql, [["id", askId.trim()]], refresh);
      if (!r.ok) return failClosed(res, headers, "ask.v1", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", view: "ask.v1", detail: "ask not found" });
      return sendJson(res, 200, headers, {
        view: "ask.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: r.json,
      });
    }

    if (url.pathname === "/v1/views/chat-sessions.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const sessions: Array<Record<string, unknown>> = [];
      const dbSeenIds = new Set<string>();
      const dbChatRes = await runPsql(
        `select case when to_regclass('lung.chat_sessions') is not null then public.lung_chat_sessions_list(nullif(:'project',''), 100)::text else '{"sessions":[]}' end;`,
        [["project", project ?? ""]],
        true,
      ).catch(() => ({ ok: false as const, code: 1, error: "optional" }));
      if (dbChatRes.ok && typeof dbChatRes.json === "object" && dbChatRes.json !== null && !Array.isArray(dbChatRes.json) && Array.isArray((dbChatRes.json as Record<string, unknown>).sessions)) {
        for (const row of (dbChatRes.json as { sessions: Array<Record<string, unknown>> }).sessions) {
          const sid = typeof row.session_id === "string" ? row.session_id : "";
          if (!sid) continue;
          dbSeenIds.add(sid);
          sessions.push({ ...row, in_flight: inFlightTurns.has(sid) });
        }
      }
      if (await fileExists(cfg.chatSessionsDir)) {
        const entries = await readdir(cfg.chatSessionsDir, { withFileTypes: true });
        const seenIds = new Set<string>();
        for (const entry of entries) {
          if (!entry.isFile()) continue;
          let sessionId = "";
          if (entry.name.endsWith(".events.jsonl")) sessionId = entry.name.slice(0, -".events.jsonl".length);
          else if (entry.name.endsWith(".journal")) sessionId = entry.name.slice(0, -".journal".length);
          else continue;
          if (!isSafeIdent(sessionId) || seenIds.has(sessionId) || dbSeenIds.has(sessionId)) continue;
          seenIds.add(sessionId);
          const jsonlPath = path.join(cfg.chatSessionsDir, `${sessionId}.events.jsonl`);
          const journalPath = path.join(cfg.chatSessionsDir, `${sessionId}.journal`);
          const metaPath = path.join(cfg.chatSessionsDir, `${sessionId}.meta.json`);
          const hasJsonl = await fileExists(jsonlPath);
          const [meta, st, events] = await Promise.all([
            readSessionMeta(metaPath),
            stat(hasJsonl ? jsonlPath : journalPath).catch(() => null),
            hasJsonl
              ? readChatJsonlEvents(jsonlPath, 0).then((evs) => evs ?? [])
              : readChatEvents(cfg.lungAgentBin, journalPath, 0).then((r) => (r.ok ? r.events : [])),
          ]);
          const summary = summarizeChatEvents(events);
          sessions.push({
            session_id: sessionId,
            steward: meta?.steward ?? null,
            project: meta?.project ?? null,
            title: meta?.title ?? null,
            created_at_ms: meta?.created_at_ms ?? (st ? Math.floor(st.birthtimeMs) : null),
            updated_at_ms: Math.max(meta?.updated_at_ms ?? 0, st ? Math.floor(st.mtimeMs) : 0),
            message_count: summary.message_count,
            last_seq: summary.last_seq,
            in_flight: inFlightTurns.has(sessionId),
            usage: summary.usage,
          });
        }
        sessions.sort((a, b) => Number(b.updated_at_ms ?? 0) - Number(a.updated_at_ms ?? 0));
      }
      return sendJson(res, 200, headers, {
        view: "chat-sessions.v1",
        tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: { sessions },
      });
    }

    if (url.pathname === "/v1/views/chat.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const sessionId = url.searchParams.get("session_id") ?? "";
      if (!isSafeIdent(sessionId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "chat.v1", detail: "invalid session_id" });
      }
      const rawAfter = url.searchParams.get("after_seq") ?? "0";
      if (!/^\d+$/.test(rawAfter)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "chat.v1", detail: "after_seq must be a non-negative integer" });
      }
      const afterSeq = Number(rawAfter);
      const dbEvRes = await runPsql(
        `select case when to_regclass('lung.chat_sessions') is not null and exists(select 1 from lung.chat_sessions where session_id = :'sid') then public.lung_chat_events_list(:'sid', :'after'::int)::text else 'null' end;`,
        [["sid", sessionId], ["after", String(afterSeq)]],
        true,
      ).catch(() => ({ ok: false as const, code: 1, error: "optional" }));
      if (dbEvRes.ok && typeof dbEvRes.json === "object" && dbEvRes.json !== null && !Array.isArray(dbEvRes.json)) {
        const dbObj = dbEvRes.json as Record<string, unknown>;
        const dbEvents = Array.isArray(dbObj.events) ? (dbObj.events as ChatTraceEvent[]) : [];
        const visibleEvents = dbEvents.filter((e) => isVisibleChatEvent(e, new Set<string>()));
        const summary = summarizeChatEvents(dbEvents);
        return sendJson(res, 200, headers, {
          view: "chat.v1",
          tenant,
          project: typeof dbObj.project === "string" ? dbObj.project : (project ?? null),
          as_of_ms: nowMs,
          freshness: "live",
          data: {
            session_id: sessionId,
            steward: typeof dbObj.steward === "string" ? dbObj.steward : null,
            project: typeof dbObj.project === "string" ? dbObj.project : null,
            title: typeof dbObj.title === "string" ? dbObj.title : null,
            status: inFlightTurns.has(sessionId) ? "in_flight" : "idle",
            after_seq: afterSeq,
            last_seq: typeof dbObj.last_seq === "number" ? dbObj.last_seq : summary.last_seq,
            events: visibleEvents,
            messages: visibleEvents.filter((e) => e.kind === "user" || e.kind === "assistant"),
            tool_calls: visibleEvents.filter((e) => e.kind === "toolCall" || e.kind === "toolResult"),
            reasoning: visibleEvents.filter((e) => e.kind === "thinking"),
            usage: summary.usage,
          },
        });
      }
      const journalPath = path.join(cfg.chatSessionsDir, `${sessionId}.journal`);
      const jsonlPath = path.join(cfg.chatSessionsDir, `${sessionId}.events.jsonl`);
      const hasJsonl = await fileExists(jsonlPath);
      if (!hasJsonl && !(await fileExists(journalPath))) {
        return sendJson(res, 404, headers, { error: "not_found", view: "chat.v1", detail: "session not found" });
      }
      const [meta, evRes, fullRes] = hasJsonl
        ? await Promise.all([
            readSessionMeta(path.join(cfg.chatSessionsDir, `${sessionId}.meta.json`)),
            readChatJsonlEvents(jsonlPath, afterSeq).then((events) =>
              events ? ({ ok: true as const, events }) : ({ ok: false as const, code: 1, error: "unreadable events" }),
            ),
            afterSeq === 0
              ? Promise.resolve(null)
              : readChatJsonlEvents(jsonlPath, 0).then((events) =>
                  events ? ({ ok: true as const, events }) : ({ ok: false as const, code: 1, error: "unreadable events" }),
                ),
          ])
        : await Promise.all([
            readSessionMeta(path.join(cfg.chatSessionsDir, `${sessionId}.meta.json`)),
            readChatEvents(cfg.lungAgentBin, journalPath, afterSeq),
            afterSeq === 0 ? Promise.resolve(null) : readChatEvents(cfg.lungAgentBin, journalPath, 0),
          ]);
      if (!evRes.ok) {
        return sendJson(res, 500, headers, { error: "chat_events_failed", view: "chat.v1", detail: evRes.error });
      }
      const allEvents = fullRes && fullRes.ok ? fullRes.events : evRes.events;
      const hiddenFinishIds = new Set<string>();
      for (const e of allEvents) {
        if (e.kind === "toolCall" && isInternalFinishTool(e.tool) && typeof e.id === "string" && e.id) {
          hiddenFinishIds.add(e.id);
        }
      }
      const visibleEvents = await Promise.all(
        evRes.events.filter((e) => isVisibleChatEvent(e, hiddenFinishIds)).map((e) => hydrateThinkingEvent(e, journalPath)),
      );
      const summary = summarizeChatEvents(allEvents);
      const messages = visibleEvents.filter((e) => e.kind === "user" || e.kind === "assistant");
      const toolCalls = visibleEvents.filter((e) => e.kind === "toolCall" || e.kind === "toolResult");
      const reasoning = visibleEvents.filter((e) => e.kind === "thinking");
      return sendJson(res, 200, headers, {
        view: "chat.v1",
        tenant,
        project: meta?.project ?? project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          session_id: sessionId,
          steward: meta?.steward ?? null,
          project: meta?.project ?? null,
          status: inFlightTurns.has(sessionId) ? "in_flight" : "idle",
          after_seq: afterSeq,
          last_seq: summary.last_seq,
          events: visibleEvents,
          messages,
          tool_calls: toolCalls,
          reasoning,
          usage: summary.usage,
        },
      });
    }

    if (url.pathname === "/v1/views/chat.v1/stream") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const sessionId = url.searchParams.get("session_id") ?? "";
      if (!isSafeIdent(sessionId)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "chat.v1", detail: "invalid session_id" });
      }
      const lastEventIdHeader = typeof req.headers["last-event-id"] === "string" ? req.headers["last-event-id"].trim() : "";
      const rawAfter = url.searchParams.get("after_seq") ?? (lastEventIdHeader || "0");
      if (!/^\d+$/.test(rawAfter)) {
        return sendJson(res, 400, headers, { error: "bad_request", view: "chat.v1", detail: "after_seq must be a non-negative integer" });
      }
      let cursor = Number(rawAfter);
      const journalPath = path.join(cfg.chatSessionsDir, `${sessionId}.journal`);
      if (!(await fileExists(journalPath))) {
        return sendJson(res, 404, headers, { error: "not_found", view: "chat.v1", detail: "session not found" });
      }

      res.writeHead(200, {
        ...headers,
        "Content-Type": "text/event-stream; charset=utf-8",
        "Cache-Control": "no-cache, no-transform",
        "Connection": "keep-alive",
        "x-vercel-ai-ui-message-stream": "v1",
      });

      let closed = false;
      let timer: NodeJS.Timeout | undefined;
      let polling = false;
      const hiddenFinishIds = new Set<string>();

      const writeEvent = (ev: ChatTraceEvent): void => {
        if (closed) return;
        const chunks = uiChunksOfEvent(ev);
        res.write(`id: ${ev.seq}
event: chat-event
data: ${JSON.stringify({ event: ev, chunks })}

`);
      };

      const poll = async (): Promise<void> => {
        if (closed || polling) return;
        polling = true;
        try {
          const evRes = await readChatEvents(cfg.lungAgentBin, journalPath, cursor);
          if (evRes.ok) {
            for (const ev of evRes.events) {
              if (ev.seq > cursor) {
                if (isVisibleChatEvent(ev, hiddenFinishIds)) {
                  const hydrated = await hydrateThinkingEvent(ev, journalPath);
                  writeEvent(hydrated);
                }
                cursor = ev.seq;
              }
            }
          }
          if (!inFlightTurns.has(sessionId)) {
            res.write(`event: idle
data: ${JSON.stringify({ session_id: sessionId, last_seq: cursor })}

`);
          }
        } finally {
          polling = false;
        }
      };

      await poll();
      if (!closed) {
        timer = setInterval(() => {
          void poll();
        }, 250);
      }

      req.on("close", () => {
        closed = true;
        if (timer) clearInterval(timer);
      });
      return;
    }

    if (url.pathname === "/v1/commands/send_chat") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      if (!isSafeIdent(b.session_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "invalid session_id" });
      }
      if (!isSafeStewardIdent(b.steward)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "unknownIdentity", detail: "invalid steward" });
      }
      const text = typeof b.text === "string" ? b.text.trim() : "";
      if (!text) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "text must be non-empty" });
      }
      const projectVal = b.project === undefined || b.project === null ? null : typeof b.project === "string" && isSafeIdent(b.project) ? b.project : undefined;
      if (projectVal === undefined) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "invalid project" });
      }
      const sessionId = b.session_id;
      const steward = b.steward;
      const images = chatImages(b.images);
      if (!images) return sendJson(res, 400, headers, { error: 'bad_request', detail: 'invalid inline images' });

      if (ik.key) {
        const dup = await checkIdempotency("send_chat", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "send_chat", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      if (inFlightTurns.has(sessionId)) {
        return sendJson(res, 409, headers, { error: "conflict", refusal: "turnInFlight", detail: "turn already in flight", session_id: sessionId });
      }

      await mkdir(cfg.chatSessionsDir, { recursive: true });
      const journalPath = path.join(cfg.chatSessionsDir, `${sessionId}.journal`);
      const metaPath = path.join(cfg.chatSessionsDir, `${sessionId}.meta.json`);
      const orientPath = path.join(cfg.chatSessionsDir, `${sessionId}.orient.md`);
      const logPath = path.join(cfg.chatSessionsDir, `${sessionId}.log`);
      const isContinue = await fileExists(journalPath);

      const existingMeta = await readSessionMeta(metaPath);
      const nextMeta: ChatSessionMeta = {
        session_id: sessionId,
        steward,
        project: projectVal ?? existingMeta?.project ?? null,
        title: existingMeta?.title ?? null,
        created_at_ms: existingMeta?.created_at_ms ?? nowMs,
        updated_at_ms: nowMs,
      };
      await writeFile(metaPath, JSON.stringify(nextMeta), "utf8");
      const openrouterKey = (process.env.OPENROUTER_API_KEY ?? "").trim();
      const useUnified = process.env.LUNG_UNIFIED_CHAT === "1" && openrouterKey.length > 0;
      if (useUnified) {
        // Persist session in Postgres (Decision 0080) and load prior events from Postgres
        const dbPriorRes = await runPsql(
          `select case when to_regclass('lung.chat_sessions') is not null then public.lung_chat_events_list(:'sid', 0)::text else 'null' end;`,
          [["sid", sessionId]],
          true,
        ).catch(() => ({ ok: false as const, code: 1, error: "optional" }));
        const dbPriorObj = dbPriorRes.ok && typeof dbPriorRes.json === "object" && dbPriorRes.json !== null && !Array.isArray(dbPriorRes.json) ? (dbPriorRes.json as Record<string, unknown>) : null;
        const priorAll: ChatTraceEvent[] = dbPriorObj && Array.isArray(dbPriorObj.events)
          ? (dbPriorObj.events as ChatTraceEvent[])
          : ((await readChatJsonlEvents(path.join(cfg.chatSessionsDir, `${sessionId}.events.jsonl`), 0)) ?? []);
        const existingTitle = typeof dbPriorObj?.title === "string" && dbPriorObj.title.trim() ? dbPriorObj.title.trim() : nextMeta.title;
        await runPsql(
          `select case when to_regclass('lung.chat_sessions') is not null then public.lung_chat_session_upsert(:'sid', :'stew', nullif(:'proj',''), nullif(:'title',''), null)::text else '{}' end;`,
          [["sid", sessionId], ["stew", steward], ["proj", nextMeta.project ?? ""], ["title", existingTitle ?? ""]],
          true,
        ).catch(() => {});

        const startSeq = priorAll.reduce((m, e) => Math.max(m, e.seq), 0);
        const turn = priorAll.reduce((m, e) => Math.max(m, e.turn), 0) + 1;
        const priorMessages = priorAll
          .filter((e) => (e.kind === "user" || e.kind === "assistant") && typeof e.text === "string" && e.text.trim())
          .map((e) => ({ role: e.kind as "user" | "assistant", content: e.text!.trim() }));
        const model = (process.env.LUNG_CHAT_MODEL ?? "deepseek/deepseek-v4.1-flash-1017").trim();
        const fastModel = (process.env.LUNG_FAST_STATUS_MODEL ?? "deepseek/deepseek-v4.1-flash-1017").trim();

        // Generate a human-friendly session title on the first turn using the configured fast model (persisted in Postgres)
        if (!existingTitle) {
          void generateChatTitle(openrouterKey, fastModel, text)
            .then(async (generated) => {
              if (!generated) return;
              await runPsql(
                `select case when to_regclass('lung.chat_sessions') is not null then public.lung_chat_session_upsert(:'sid', :'stew', nullif(:'proj',''), :'title', null)::text else '{}' end;`,
                [["sid", sessionId], ["stew", steward], ["proj", nextMeta.project ?? ""], ["title", generated]],
                true,
              ).catch(() => {});
            })
            .catch(() => {});
        }
        inFlightTurns.set(sessionId, { pid: undefined, started_at_ms: nowMs });
        const wantsStream = String(req.headers["accept"] ?? "").includes("text/event-stream");
        let streamClosed = false;
        if (wantsStream) {
          res.writeHead(200, {
            ...headers,
            "Content-Type": "text/event-stream; charset=utf-8",
            "Cache-Control": "no-cache, no-transform",
            "Connection": "keep-alive",
          });
          req.on("close", () => {
            streamClosed = true;
          });
        }
        const pushSse = (eventName: string, data: unknown) => {
          if (!wantsStream || streamClosed || res.writableEnded) return;
          try {
            res.write(`event: ${eventName}\ndata: ${JSON.stringify(data)}\n\n`);
          } catch {
            streamClosed = true;
          }
        };
        const persistEvent = async (ev: ChatRuntimeEvent) => {
          pushSse("chat-event", { event: ev });
          const payload: Record<string, unknown> = { ...ev };
          delete payload.seq;
          delete payload.turn;
          delete payload.kind;
          await runPsql(
            `select case when to_regclass('lung.chat_events') is not null then public.lung_chat_event_append(:'sid', :'seq'::int, :'turn'::int, :'kind', :'payload'::jsonb)::text else '{}' end;`,
            [["sid", sessionId], ["seq", String(ev.seq)], ["turn", String(ev.turn)], ["kind", ev.kind], ["payload", JSON.stringify(payload)]],
            true,
          ).catch(() => {});
        };
        const turnPromise = runChatTurn(
          { kind: "steward", steward, project: nextMeta.project },
          text,
          {
            apiKey: openrouterKey,
            model,
            fastModel,
            priorMessages,
            images,
            startSeq,
            turn,
            runReadOnlySql: (sql) => runReadOnlySqlForChat(cfg.lungQueueBin, sql),
            submitWork: async (w) => {
              const proj = w.project.trim();
              const slug = w.slug.trim().replace(/[^A-Za-z0-9._-]/g, "-");
              const files = w.files.map((f) => f.trim()).filter((f) => f.length > 0 && f.toLowerCase() !== "discover");
              if (files.length === 0) {
                return { ok: false, output: "Refused: concrete file paths are required (no 'discover'). Queue a task_kind='research' precursor under docs/studies/ first." };
              }
              const isResearch = w.task_kind === "research";
              const deps = (w.deps ?? []).map((d) => d.trim()).filter(Boolean);
              const bodyObj = {
                id: slug,
                project: proj,
                initiative: w.initiative || undefined,
                task_kind: isResearch ? "research" : "impl",
                title: w.title,
                intent: isResearch
                  ? `[RESEARCH / AUDIT ONLY — do NOT edit production code] ${w.intent} Write concise findings and exact target file paths to ${files.join(", ")}.`
                  : w.intent,
                done_when: isResearch
                  ? `Findings document written to ${files.join(", ")} with exact verified file paths and concrete next-step spec; zero production code edits`
                  : "implemented cleanly, zero warnings, Tier 1 green",
                files: files.join(","),
                keys: files.map((f) => `file:${f}`),
                deps,
                priority: w.priority ?? 1,
                reply_to: `steward:${proj}`,
                class: isResearch ? "research" : "impl",
                needs: ["lean"],
                retries: 1,
              };
              const qRes = await runLungQueue(cfg.lungQueueBin, ["send", "pool", slug, JSON.stringify(bodyObj), "0"], true);
              if (!qRes.ok) return { ok: false, output: `Failed to enqueue ${slug}: ${qRes.error ?? "queue error"}` };
              return { ok: true, output: `Queued work item '${slug}' for project '${proj}' into pgmq.q_pool (${JSON.stringify(qRes.json ?? {})}).` };
            },
            setInitiativeStatus: async (req) => {
              const r = await runPsql(
                `update lung.initiatives set status = :'st', next_step = case when :'st' = 'active' then 'plan_items' else 'none' end, next_step_note = coalesce(nullif(:'note', ''), next_step_note), updated_at = now(), version = version + 1 where slug = :'slug' returning jsonb_build_object('slug', slug, 'status', status)::text;`,
                [["st", req.status], ["note", req.note ?? ""], ["slug", req.slug]],
                true,
              );
              if (!r.ok || !r.json) return { ok: false, output: `Failed to update initiative '${req.slug}': ${r.error ?? "not found"}` };
              return { ok: true, output: `Updated initiative ${JSON.stringify(r.json)}.` };
            },
            presenceHeartbeat: async (req) => {
              const r = await runPsql(
                `select public.lung_presence_heartbeat(:'sid', :'akey', :'st', :'mode', :'chan', nullif(:'proj',''), :'sum', :'meta'::jsonb, :'ttl'::int, nullif(:'email',''))::text;`,
                [
                  ["sid", req.sessionId],
                  ["akey", req.actorKey ?? "companion"],
                  ["st", req.status ?? "active"],
                  ["mode", req.mode ?? "companion"],
                  ["chan", req.channel ?? "lan"],
                  ["proj", req.project ?? nextMeta.project ?? ""],
                  ["sum", req.summary ?? ""],
                  ["meta", JSON.stringify(req.metadata ?? {})],
                  ["ttl", String(req.ttlSeconds ?? 300)],
                  ["email", currentPrincipal?.email ?? ""],
                ],
                true,
              );
              return r.ok ? { ok: true, output: JSON.stringify(r.json) } : { ok: false, output: r.error ?? "presence_heartbeat failed" };
            },
            blackboardRead: async (req) => {
              const r = await runPsql(
                `select public.lung_blackboard_read(nullif(:'sk',''), nullif(:'ek',''), nullif(:'kind',''), nullif(:'proj',''), :'lim'::int)::text;`,
                [
                  ["sk", req.scopeKey ?? ""],
                  ["ek", req.entryKey ?? ""],
                  ["kind", req.kind ?? ""],
                  ["proj", req.project ?? nextMeta.project ?? ""],
                  ["lim", String(req.limit ?? 50)],
                ],
                true,
              );
              return r.ok ? { ok: true, output: JSON.stringify(r.json) } : { ok: false, output: r.error ?? "blackboard_read failed" };
            },
            blackboardWrite: async (req) => {
              const r = await runPsql(
                `select public.lung_blackboard_write(:'sk', :'ek', :'val'::jsonb, :'kind', :'sum', :'auth', nullif(:'sid',''), nullif(:'proj',''), nullif(:'exp','')::bigint, nullif(:'ttl','')::int)::text;`,
                [
                  ["sk", req.scopeKey],
                  ["ek", req.entryKey],
                  ["val", JSON.stringify(req.value ?? {})],
                  ["kind", req.kind ?? "note"],
                  ["sum", req.summary ?? ""],
                  ["auth", req.author ?? "companion"],
                  ["sid", req.sessionId ?? sessionId],
                  ["proj", req.project ?? nextMeta.project ?? ""],
                  ["exp", req.expectedVersion !== undefined && req.expectedVersion !== null ? String(req.expectedVersion) : ""],
                  ["ttl", req.ttlSeconds !== undefined && req.ttlSeconds !== null ? String(req.ttlSeconds) : ""],
                ],
                true,
              );
              return r.ok ? { ok: true, output: JSON.stringify(r.json) } : { ok: false, output: r.error ?? "blackboard_write failed" };
            },
            onEvent: persistEvent,
          },
        )
          .catch(async (err: unknown) => {
            const msg = err instanceof Error ? err.message : String(err);
            await persistEvent({ seq: startSeq + 999, turn, kind: "turnEnd", outcome: "failed", reason: msg });
          })
          .finally(() => {
            inFlightTurns.delete(sessionId);
          });

        if (wantsStream) {
          await turnPromise;
          pushSse("idle", { session_id: sessionId });
          if (!res.writableEnded) res.end();
          return;
        }

        const out: Record<string, unknown> = {
          accepted: true,
          status: priorAll.length > 0 ? "continued" : "started",
          mode: priorAll.length > 0 ? "continue" : "new",
          session_id: sessionId,
          steward,
          project: nextMeta.project,
        };
        if (ik.key) out.idempotency_key = ik.key;
        await recordIdempotency("send_chat", ik.key, 202, out);
        return sendJson(res, 202, headers, out);
      }

      if (!(await fileExists(orientPath))) {
        await writeFile(orientPath, buildStewardOrientMarkdown(steward, nextMeta.project), "utf8");
      }

      const args = isContinue ? ["chat", "--continue", journalPath, "--message", text] : ["chat", text];
      const mediaDir = images.length ? await mkdtemp(path.join(os.tmpdir(), 'lung-images-')) : null;
      if (mediaDir) {
        try {
          const flags: string[] = [];
          for (const [index, url] of images.entries()) {
            const file = path.join(mediaDir, `image-${index + 1}`);
            await writeFile(file, Buffer.from(url.slice(url.indexOf(',') + 1), 'base64'), {mode:0o600});
            flags.push('--image', file);
          }
          args.unshift(...flags);
        } catch (err) {
          await rm(mediaDir, {recursive:true, force:true});
          throw err;
        }
      }
      const existingOrient = process.env.LUNG_ORIENT_FILES?.trim();
      const childEnv: NodeJS.ProcessEnv = {
        ...process.env,
        LUNG_DB_QUERY: "1",
        LUNG_JOURNAL: journalPath,
        LUNG_IDENTITY: steward,
        LUNG_ORIENT_FILES: existingOrient ? `${orientPath}:${existingOrient}` : orientPath,
        LUNG_WORKDIR: cfg.chatWorkdir,
        LUNG_JAIL_WORK_RO: "1",
      };
      if (nextMeta.project) {
        childEnv.LUNG_PROJECT = nextMeta.project;
      }

      const logStream = createWriteStream(logPath, { flags: "a" });
      const child = spawn(cfg.lungAgentBin, args, {
        cwd: cfg.chatWorkdir,
        env: childEnv,
        stdio: ["ignore", "pipe", "pipe"],
      });
      inFlightTurns.set(sessionId, { pid: child.pid, started_at_ms: nowMs });
      child.stdout?.pipe(logStream, { end: false });
      child.stderr?.pipe(logStream, { end: false });

      const doneTurn = async (): Promise<void> => {
        inFlightTurns.delete(sessionId);
        if (mediaDir) await rm(mediaDir, {recursive:true, force:true}).catch(() => {});
        logStream.end();
        const curMeta = await readSessionMeta(metaPath);
        if (curMeta) {
          await writeFile(metaPath, JSON.stringify({ ...curMeta, updated_at_ms: Date.now() }), "utf8").catch(() => {});
        }
      };
      child.once("exit", () => { void doneTurn(); });
      child.once("error", () => { void doneTurn(); });

      const chatOut: Record<string, unknown> = {
        accepted: true,
        status: isContinue ? "continued" : "started",
        session_id: sessionId,
        steward,
        project: nextMeta.project,
        mode: isContinue ? "continue" : "new",
        view_hint: "chat.v1",
      };
      if (ik.key) chatOut.idempotency_key = ik.key;
      await recordIdempotency("send_chat", ik.key, 202, chatOut);
      return sendJson(res, 202, headers, chatOut);
    }

    if (url.pathname === "/v1/commands/cancel") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      const rawId = b.id !== undefined ? b.id : b.item_id;
      const id = typeof rawId === "string" ? rawId.trim() : "";
      const queue = typeof b.queue === "string" && b.queue.trim() ? b.queue.trim() : "pool";
      if (!id) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "id must be a non-empty string" });
      }
      if (ik.key) {
        const dup = await checkIdempotency("cancel", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "cancel", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const tokCheck = validateConfirmationToken(b.confirmation_token, "cancel");
      if (tokCheck.present && !tokCheck.ok) {
        return sendJson(res, tokCheck.status, headers, tokCheck.body);
      }
      if (!tokCheck.present) {
        const claimRes = await runPsql(
          `/* gateway_cancel_claimed_check */ select exists(
            select 1 from pgmq.q_pool q
            join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
            where (coalesce(q.message->>'id', '') = :'id' or q.msg_id::text = :'id')
              and q.vt > clock_timestamp()
          ) as is_claimed`,
          [["id", id]],
        );
        if (claimRes.ok && objOf(claimRes.json).is_claimed === true) {
          if (!principalMeetsRole(currentPrincipal, "admin")) {
            return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: "admin role required to cancel claimed run" });
          }
          const challenge = createConfirmationChallenge({
            commandKind: "cancel",
            summary: `Cancel running item ${id} on queue ${queue} (discards in-flight lease)`,
            requiredRole: "admin",
            idempotencyKey: ik.key,
            execute: async () => {
              const r = await runLungQueue(cfg.lungQueueBin, ["cancel", queue, id], false);
              if (!r.ok) {
                const status = r.code === 2 ? 400 : r.code === 10 ? 409 : 503;
                const error = r.code === 2 ? "bad_request" : r.code === 10 ? "not_applied" : "store_unreachable";
                return { status, body: { error, view: "cancel", exit_code: r.code, detail: r.error ?? "unavailable" } };
              }
              const out: Record<string, unknown> = { ok: true, id, queue };
              if (ik.key) out.idempotency_key = ik.key;
              await recordIdempotency("cancel", ik.key, 200, out);
              return { status: 200, body: out };
            },
          });
          return sendJson(res, challenge.status, headers, challenge.body);
        }
      }
      const r = await runLungQueue(cfg.lungQueueBin, ["cancel", queue, id], false);
      if (!r.ok) return failClosed(res, headers, "cancel", r);
      if (tokCheck.present && tokCheck.ok) {
        tokCheck.rec.status = "consumed";
      }
      const out: Record<string, unknown> = { ok: true, id, queue };
      if (ik.key) out.idempotency_key = ik.key;
      await recordIdempotency("cancel", ik.key, 200, out);
      return sendJson(res, 200, headers, out);
    }

    if (url.pathname === "/v1/commands/retry") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "operator")) {
        return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: "operator role required" });
      }
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      const rawId = b.id !== undefined ? b.id : b.item_id;
      if (!isNonEmptyParam(rawId)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "id must be a non-empty string" });
      }
      const id = rawId.trim();
      const rawQueue = b.queue;
      if (rawQueue !== undefined && rawQueue !== null && (typeof rawQueue !== "string" || !rawQueue.trim())) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "queue must be a non-empty string" });
      }
      const queue = typeof rawQueue === "string" ? rawQueue.trim() : "pool";
      if (queue !== "pool") {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "only pool queue is supported" });
      }
      if (id.endsWith("-retry") || id.endsWith("~retry")) {
        return sendJson(res, 409, headers, {
          error: "not_applied",
          refusal: "retryExhausted",
          view: "retry",
          detail: "retry item cannot be retried again",
          id,
          queue,
        });
      }
      if (!isSafeIdent(id)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "invalid id" });
      }
      if (ik.key) {
        const dup = await checkIdempotency("retry", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "retry", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const retryId = `${id}-retry`;
      const sql = `with target_item as (
  select
    it.item_id,
    it.slug,
    it.title,
    it.status,
    it.priority,
    it.files,
    (select h.payload->>'project' from lung.project_provider_history h where h.project_id = it.project_id order by h.recorded_at desc, h.version desc limit 1) as project_slug
  from lung.items it
  where it.item_id::text = :'id' or it.slug = :'id'
  limit 1
),
live_msg as (
  select q.msg_id, q.vt, h.host
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
  where coalesce(q.message->>'id', '') = :'id' or q.msg_id::text = :'id'
     or exists (select 1 from target_item ti where coalesce(q.message->>'id', '') in (ti.item_id::text, ti.slug))
  order by q.msg_id desc limit 1
),
latest_out as (
  select o.msg_id, o.body, a.message as archived_message
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool' and (o.msg_id::text = :'id' or coalesce(a.message->>'id', '') = :'id'
    or exists (select 1 from target_item ti where coalesce(a.message->>'id', '') in (ti.item_id::text, ti.slug)))
  order by o.at desc limit 1
),
item_state as (
  select
    (exists (select 1 from target_item) or exists (select 1 from live_msg) or exists (select 1 from latest_out)) as found,
    coalesce(
      (select case when lm.vt > clock_timestamp() and lm.host is not null then 'claimed' else 'pending' end from live_msg lm),
      (select ti.status from target_item ti),
      (select lo.body->>'outcome' from latest_out lo),
      'unknown'
    ) as current_status,
    (
      exists (select 1 from lung.sent s where s.q = :'queue' and s.id = :'retry_id')
      or exists (select 1 from pgmq.q_pool q where coalesce(q.message->>'id', '') = :'retry_id')
      or exists (select 1 from lung.items it2 where it2.slug = :'retry_id')
      or exists (
        select 1 from lung.item_lineage il
        join target_item ti on (il.supersedes_item_id = ti.item_id or il.item_id = ti.item_id)
        where il.resolved_by_item_id is not null or il.supersedes_item_id = ti.item_id
      )
    ) as retry_exists,
    coalesce(
      (
        select (lo.archived_message - 'about') || jsonb_build_object('retry_of', :'id', 'retryOf', :'id')
        from latest_out lo
        where lo.archived_message is not null and jsonb_typeof(lo.archived_message) = 'object'
      ),
      (
        select jsonb_strip_nulls(jsonb_build_object(
          'title', ti.title,
          'intent', ti.title,
          'priority', ti.priority,
          'files', coalesce(ti.files, '[]'::jsonb),
          'project', nullif(ti.project_slug, ''),
          'retry_of', :'id',
          'retryOf', :'id'
        ))
        from target_item ti
      )
    ) as retry_body
),
sent_msg as (
  select lung.send(:'queue', :'retry_id', st.retry_body, 0) as msg_id
  from item_state st
  where st.found
    and st.current_status in ('blocked', 'needsClarification')
    and not st.retry_exists
    and st.retry_body is not null
)
select jsonb_build_object(
  'found', st.found,
  'current_status', st.current_status,
  'retry_exists', st.retry_exists,
  'has_body', st.retry_body is not null,
  'message_id', (select msg_id from sent_msg limit 1),
  'ok', ((select msg_id from sent_msg limit 1) is not null)
)::text
from item_state st`;
      const r = await runPsql(sql, [["id", id], ["retry_id", retryId], ["queue", queue]]);
      if (!r.ok) return failClosed(res, headers, "retry", r);
      const ans = objOf(r.json);
      if (!ans.found) {
        return sendJson(res, 404, headers, { error: "not_found", view: "retry", detail: "item not found" });
      }
      if (ans.retry_exists) {
        return sendJson(res, 409, headers, {
          error: "not_applied",
          refusal: "retryExhausted",
          view: "retry",
          detail: "retry already exists for item",
          id,
          retry_id: retryId,
          queue,
        });
      }
      const curStatus = String(ans.current_status ?? "unknown");
      if (curStatus !== "blocked" && curStatus !== "needsClarification") {
        return sendJson(res, 409, headers, {
          error: "not_applied",
          refusal: "invalidTransition",
          view: "retry",
          detail: `item status is ${curStatus}, expected blocked`,
          id,
          queue,
        });
      }
      if (!ans.ok || ans.message_id === null || ans.message_id === undefined) {
        return sendJson(res, 409, headers, {
          error: "not_applied",
          refusal: "retryExhausted",
          view: "retry",
          detail: "retry could not be enqueued",
          id,
          retry_id: retryId,
          queue,
        });
      }
      const out: Record<string, unknown> = {
        ok: true,
        accepted: true,
        status: "queued",
        id,
        retry_id: retryId,
        queue,
        message_id: ans.message_id,
      };
      if (ik.key) out.idempotency_key = ik.key;
      await recordIdempotency("retry", ik.key, 200, out);
      return sendJson(res, 200, headers, out);
    }

    if (url.pathname === "/v1/commands/steer") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "operator")) {
        return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: "operator role required" });
      }
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      const rawId = b.id !== undefined ? b.id : b.item_id;
      if (!isSafeIdent(rawId)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "invalid id" });
      }
      const id = rawId.trim();
      if (typeof b.text !== "string" || b.text.trim().length === 0 || b.text.includes(" ")) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "text must be a non-empty string" });
      }
      const text = b.text.trim();
      const rawQueue = b.queue;
      if (rawQueue !== undefined && rawQueue !== null && (typeof rawQueue !== "string" || !rawQueue.trim())) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "queue must be a non-empty string" });
      }
      const queue = typeof rawQueue === "string" ? rawQueue.trim() : "pool";
      if (queue !== "pool") {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "only pool queue is supported" });
      }
      if (ik.key) {
        const dup = await checkIdempotency("steer", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "steer", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const steerId = `${id}-steer-${crypto.randomUUID().slice(0, 8)}`;
      const replyTo = currentPrincipal ? currentPrincipal.principal_id : "";
      const sql = `with target_item as (
  select
    it.item_id,
    it.slug,
    it.status,
    (select h.payload->>'project' from lung.project_provider_history h where h.project_id = it.project_id order by h.recorded_at desc, h.version desc limit 1) as project_slug
  from lung.items it
  where it.item_id::text = :'id' or it.slug = :'id'
  limit 1
),
live_msg as (
  select
    q.msg_id,
    coalesce(nullif(q.message->>'id', ''), q.msg_id::text) as msg_key,
    nullif(q.message->>'project', '') as msg_project,
    q.vt,
    h.host
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
  where coalesce(q.message->>'id', '') = :'id' or q.msg_id::text = :'id'
     or exists (select 1 from target_item ti where coalesce(q.message->>'id', '') in (ti.item_id::text, ti.slug))
  order by q.msg_id desc limit 1
),
latest_out as (
  select o.msg_id, o.body
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool' and (o.msg_id::text = :'id' or coalesce(a.message->>'id', '') = :'id'
    or exists (select 1 from target_item ti where coalesce(a.message->>'id', '') in (ti.item_id::text, ti.slug)))
  order by o.at desc limit 1
),
item_state as (
  select
    (exists (select 1 from target_item) or exists (select 1 from live_msg) or exists (select 1 from latest_out)) as found,
    coalesce(
      (select case when lm.vt > clock_timestamp() and lm.host is not null then 'claimed' else 'pending' end from live_msg lm),
      (select ti.status from target_item ti),
      (select lo.body->>'outcome' from latest_out lo),
      'unknown'
    ) as current_status,
    coalesce(
      (select lm.msg_key from live_msg lm),
      (select ti.slug from target_item ti),
      :'id'
    ) as about_id,
    coalesce(
      (select lm.msg_project from live_msg lm),
      (select nullif(ti.project_slug, '') from target_item ti)
    ) as project_slug
),
sent_msg as (
  select lung.send(
    :'queue',
    :'steer_id',
    jsonb_strip_nulls(jsonb_build_object(
      'about', st.about_id,
      'intent', :'text',
      'text', :'text',
      'reply_to', nullif(:'reply_to', ''),
      'project', st.project_slug
    )),
    0
  ) as msg_id
  from item_state st
  where st.found and st.current_status = 'claimed'
)
select jsonb_build_object(
  'found', st.found,
  'current_status', st.current_status,
  'message_id', (select msg_id from sent_msg limit 1),
  'ok', ((select msg_id from sent_msg limit 1) is not null)
)::text
from item_state st`;
      const r = await runPsql(sql, [["id", id], ["steer_id", steerId], ["text", text], ["reply_to", replyTo], ["queue", queue]]);
      if (!r.ok) return failClosed(res, headers, "steer", r);
      const ans = objOf(r.json);
      if (!ans.found) {
        return sendJson(res, 404, headers, { error: "not_found", view: "steer", detail: "item not found" });
      }
      const curStatus = String(ans.current_status ?? "unknown");
      if (curStatus !== "claimed") {
        return sendJson(res, 409, headers, {
          error: "not_applied",
          refusal: "invalidTransition",
          view: "steer",
          detail: `item status is ${curStatus}, expected claimed`,
          id,
          queue,
        });
      }
      if (!ans.ok || ans.message_id === null || ans.message_id === undefined) {
        return sendJson(res, 409, headers, {
          error: "not_applied",
          view: "steer",
          detail: "steer could not be enqueued",
          id,
          queue,
        });
      }
      const out: Record<string, unknown> = {
        ok: true,
        accepted: true,
        status: "queued",
        id,
        steer_id: steerId,
        queue,
        message_id: ans.message_id,
      };
      if (ik.key) out.idempotency_key = ik.key;
      await recordIdempotency("steer", ik.key, 200, out);
      return sendJson(res, 200, headers, out);
    }


    if (url.pathname === "/v1/commands/resubmit") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "operator")) {
        return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: "operator role required" });
      }
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      const rawId = b.id !== undefined ? b.id : b.item_id;
      if (!isSafeIdent(rawId)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "invalid id" });
      }
      const id = rawId.trim();
      const rawQueue = b.queue;
      if (rawQueue !== undefined && rawQueue !== null && (typeof rawQueue !== "string" || !rawQueue.trim())) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "queue must be a non-empty string" });
      }
      const queue = typeof rawQueue === "string" ? rawQueue.trim() : "pool";
      if (queue !== "pool") {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "only pool queue is supported" });
      }
      if (b.to !== undefined && b.to !== null && !isNonEmptyParam(b.to)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "to must be a non-empty string" });
      }
      const toVal = typeof b.to === "string" ? b.to.trim() : "";
      if (b.profile !== undefined && b.profile !== null && !isNonEmptyParam(b.profile)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "profile must be a non-empty string" });
      }
      const profileVal = typeof b.profile === "string" ? b.profile.trim() : "";
      if (profileVal && toVal) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "profileWithTo", detail: "profile and to cannot both be set" });
      }
      if (b.intent !== undefined && b.intent !== null && (typeof b.intent !== "string" || !b.intent.trim() || b.intent.includes("\0"))) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "intent must be a non-empty string" });
      }
      const intentVal = typeof b.intent === "string" ? b.intent.trim() : "";
      if (b.done_when !== undefined && b.done_when !== null && (typeof b.done_when !== "string" || !b.done_when.trim() || b.done_when.includes("\0"))) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "done_when must be a non-empty string" });
      }
      const doneWhenVal = typeof b.done_when === "string" ? b.done_when.trim() : "";
      let filesJson = "";
      if (b.files !== undefined && b.files !== null) {
        if (!Array.isArray(b.files) || !b.files.every((f) => isNonEmptyParam(f))) {
          return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "files must be an array of non-empty strings" });
        }
        filesJson = JSON.stringify(b.files.map((f) => (f as string).trim()));
      }
      if (ik.key) {
        const dup = await checkIdempotency("resubmit", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "resubmit", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const tokCheck = validateConfirmationToken(b.confirmation_token, "resubmit");
      if (tokCheck.present && !tokCheck.ok) {
        return sendJson(res, tokCheck.status, headers, tokCheck.body);
      }
      const execResubmit = async (): Promise<{ status: number; body: Record<string, unknown> }> => {
        const resubmitId = `${id}-resubmit-${crypto.randomUUID().slice(0, 8)}`;
        const sql = `with target_item as (
  select
    it.item_id,
    it.slug,
    it.title,
    it.status,
    it.priority,
    it.files,
    (select h.payload->>'project' from lung.project_provider_history h where h.project_id = it.project_id order by h.recorded_at desc, h.version desc limit 1) as project_slug
  from lung.items it
  where it.item_id::text = :'id' or it.slug = :'id'
  limit 1
),
live_msg as (
  select q.msg_id, q.vt, h.host, q.message
  from pgmq.q_pool q
  left join lung.hold h on h.q = 'pool' and h.msg_id = q.msg_id and h.gen = q.read_ct
  where coalesce(q.message->>'id', '') = :'id' or q.msg_id::text = :'id'
     or exists (select 1 from target_item ti where coalesce(q.message->>'id', '') in (ti.item_id::text, ti.slug))
  order by q.msg_id desc limit 1
),
latest_out as (
  select o.msg_id, o.body, a.message as archived_message
  from lung.outcome o
  left join pgmq.a_pool a on a.msg_id = o.msg_id
  where o.q = 'pool' and (o.msg_id::text = :'id' or coalesce(a.message->>'id', '') = :'id'
    or exists (select 1 from target_item ti where coalesce(a.message->>'id', '') in (ti.item_id::text, ti.slug)))
  order by o.at desc limit 1
),
item_state as (
  select
    (exists (select 1 from target_item) or exists (select 1 from live_msg) or exists (select 1 from latest_out)) as found,
    coalesce(
      (select case when lm.vt > clock_timestamp() and lm.host is not null then 'claimed' else 'pending' end from live_msg lm),
      (select ti.status from target_item ti),
      (select lo.body->>'outcome' from latest_out lo),
      'unknown'
    ) as current_status,
    coalesce(
      (select (lo.archived_message - 'about') from latest_out lo where lo.archived_message is not null and jsonb_typeof(lo.archived_message) = 'object'),
      (select (lm.message - 'about') from live_msg lm where lm.message is not null and jsonb_typeof(lm.message) = 'object'),
      (select jsonb_strip_nulls(jsonb_build_object(
        'title', ti.title,
        'intent', ti.title,
        'priority', ti.priority,
        'files', coalesce(ti.files, '[]'::jsonb),
        'project', nullif(ti.project_slug, '')
      )) from target_item ti),
      '{}'::jsonb
    ) as base_body
),
resubmit_payload as (
  select
    st.found,
    st.current_status,
    jsonb_strip_nulls(
      st.base_body || jsonb_build_object(
        'supersedes', :'id',
        'intent', nullif(:'intent', ''),
        'done_when', nullif(:'done_when', ''),
        'files', case when :'files_json' <> '' then (:'files_json')::jsonb else null end,
        'profile', nullif(:'profile', ''),
        'to', nullif(:'to', '')
      )
    ) as final_body
  from item_state st
),
sent_msg as (
  select lung.send(:'queue', :'resubmit_id', rp.final_body, 0) as msg_id
  from resubmit_payload rp
  where rp.found
    and rp.current_status in ('blocked', 'needsClarification', 'landed', 'cancelled', 'failed', 'exhausted')
)
select jsonb_build_object(
  'found', rp.found,
  'current_status', rp.current_status,
  'message_id', (select msg_id from sent_msg limit 1),
  'ok', ((select msg_id from sent_msg limit 1) is not null)
)::text
from resubmit_payload rp`;
        const r = await runPsql(sql, [
          ["id", id],
          ["resubmit_id", resubmitId],
          ["queue", queue],
          ["intent", intentVal],
          ["done_when", doneWhenVal],
          ["files_json", filesJson],
          ["profile", profileVal],
          ["to", toVal],
        ]);
        if (!r.ok) {
          const status = r.code === 2 ? 400 : r.code === 10 ? 409 : 503;
          const error = r.code === 2 ? "bad_request" : r.code === 10 ? "not_applied" : "store_unreachable";
          return { status, body: { error, view: "resubmit", exit_code: r.code, detail: r.error ?? "unavailable" } };
        }
        const ans = objOf(r.json);
        if (!ans.found) {
          return { status: 404, body: { error: "not_found", view: "resubmit", detail: "item not found" } };
        }
        const curStatus = String(ans.current_status ?? "unknown");
        const allowedStatuses = new Set(["blocked", "needsClarification", "landed", "cancelled", "failed", "exhausted"]);
        if (!allowedStatuses.has(curStatus)) {
          return {
            status: 409,
            body: {
              error: "not_applied",
              refusal: "invalidTransition",
              view: "resubmit",
              detail: `item status is ${curStatus}, expected blocked or terminal state`,
              id,
              queue,
            },
          };
        }
        if (!ans.ok || ans.message_id === null || ans.message_id === undefined) {
          return {
            status: 409,
            body: {
              error: "not_applied",
              view: "resubmit",
              detail: "resubmit could not be enqueued",
              id,
              resubmit_id: resubmitId,
              queue,
            },
          };
        }
        const out: Record<string, unknown> = {
          ok: true,
          accepted: true,
          status: "queued",
          id,
          resubmit_id: resubmitId,
          supersedes: id,
          queue,
          message_id: ans.message_id,
        };
        if (ik.key) out.idempotency_key = ik.key;
        await recordIdempotency("resubmit", ik.key, 200, out);
        return { status: 200, body: out };
      };
      if (!tokCheck.present && b.confirm !== true && b.require_confirmation === true) {
        const challenge = createConfirmationChallenge({
          commandKind: "resubmit",
          summary: `Resubmit item ${id} (creates new billable run on queue ${queue})`,
          requiredRole: "operator",
          idempotencyKey: ik.key,
          execute: execResubmit,
        });
        return sendJson(res, challenge.status, headers, challenge.body);
      }
      const resOut = await execResubmit();
      if (tokCheck.present && tokCheck.ok && resOut.status >= 200 && resOut.status < 300) {
        tokCheck.rec.status = "consumed";
      }
      return sendJson(res, resOut.status, headers, resOut.body);
    }

    if (url.pathname === "/v1/commands/submit") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "operator")) {
        return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: "operator role required" });
      }
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      const rawQueue = b.queue;
      if (rawQueue !== undefined && rawQueue !== null && (typeof rawQueue !== "string" || !rawQueue.trim())) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "queue must be a non-empty string" });
      }
      const queue = typeof rawQueue === "string" ? rawQueue.trim() : "pool";
      if (queue !== "pool") {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "only pool queue is supported" });
      }
      if (!isSafeIdent(b.project)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "project must be a valid non-empty identifier" });
      }
      const projectSlug = b.project.trim();
      if (typeof b.intent !== "string" || !b.intent.trim() || b.intent.includes("\0")) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "intent must be a non-empty string" });
      }
      const intentVal = b.intent.trim();
      if (typeof b.done_when !== "string" || !b.done_when.trim() || b.done_when.includes("\0")) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "done_when must be a non-empty string" });
      }
      const doneWhenVal = b.done_when.trim();
      if (b.to !== undefined && b.to !== null && (!isNonEmptyParam(b.to) || !isSafeStewardIdent(b.to.trim()))) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "to must be a valid non-empty identifier" });
      }
      const toVal = typeof b.to === "string" ? b.to.trim() : "";
      if (b.profile !== undefined && b.profile !== null && !isNonEmptyParam(b.profile)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "profile must be a non-empty string" });
      }
      const profileVal = typeof b.profile === "string" ? b.profile.trim() : "";
      if (toVal && profileVal) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "profileWithTo", detail: "profile and to cannot both be set" });
      }
      if (b.reply_to !== undefined && b.reply_to !== null && (!isNonEmptyParam(b.reply_to) || !isSafeStewardIdent(b.reply_to.trim()))) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "reply_to must be a valid non-empty identifier" });
      }
      const replyToVal = typeof b.reply_to === "string" ? b.reply_to.trim() : "";
      if (b.about !== undefined && b.about !== null && !isNonEmptyParam(b.about)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "about must be a non-empty string" });
      }
      const aboutVal = typeof b.about === "string" ? b.about.trim() : "";
      if (b.thread !== undefined && b.thread !== null && !isNonEmptyParam(b.thread)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "thread must be a non-empty string" });
      }
      const threadVal = typeof b.thread === "string" ? b.thread.trim() : "";
      let filesJson = "";
      if (b.files !== undefined && b.files !== null) {
        if (!Array.isArray(b.files) || !b.files.every((f) => isNonEmptyParam(f))) {
          return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "files must be an array of non-empty strings" });
        }
        filesJson = JSON.stringify(b.files.map((f) => (f as string).trim()));
      }
      let keysJson = "";
      if (b.keys !== undefined && b.keys !== null) {
        if (!Array.isArray(b.keys) || !b.keys.every((k) => isNonEmptyParam(k))) {
          return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "keys must be an array of non-empty strings" });
        }
        keysJson = JSON.stringify(b.keys.map((k) => (k as string).trim()));
      }
      let depsJson = "";
      if (b.depends_on !== undefined && b.depends_on !== null) {
        if (!Array.isArray(b.depends_on) || !b.depends_on.every((d) => isNonEmptyParam(d))) {
          return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "depends_on must be an array of non-empty strings" });
        }
        depsJson = JSON.stringify(b.depends_on.map((d) => (d as string).trim()));
      }
      let priorityVal = "";
      if (b.priority !== undefined && b.priority !== null) {
        if (typeof b.priority !== "number" || !Number.isInteger(b.priority) || b.priority < 0) {
          return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "priority must be a non-negative integer" });
        }
        priorityVal = String(b.priority);
      }
      if (ik.key) {
        const dup = await checkIdempotency("submit", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "submit", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const tokCheck = validateConfirmationToken(b.confirmation_token, "submit");
      if (tokCheck.present && !tokCheck.ok) {
        return sendJson(res, tokCheck.status, headers, tokCheck.body);
      }
      const execSubmit = async (): Promise<{ status: number; body: Record<string, unknown> }> => {
        const submitId = `${projectSlug}-submit-${crypto.randomUUID().slice(0, 8)}`;
        const sql = `with submit_state as (
  select
    (
      exists (select 1 from lung.projects p where p.slug = :'project' or p.project_id::text = :'project')
      or exists (select 1 from lung.project_providers pp where pp.project_id::text = :'project')
      or exists (select 1 from lung.scopes s where s.kind = 'project' and (s.slug = :'project' or s.scope_id::text = :'project'))
      or exists (select 1 from lung.project_stewards ps where ps.project = :'project')
    ) as project_found,
    case
      when nullif(:'to', '') is null then true
      else (
        exists (select 1 from lung.identities id where id.active = true and (id.slug = :'to' or id.identity_id::text = :'to'))
        or exists (select 1 from lung.project_stewards ps where ps.active = true and ps.steward = :'to')
      )
    end as to_known,
    jsonb_strip_nulls(jsonb_build_object(
      'project', :'project',
      'title', split_part(:'intent', E'\n', 1),
      'intent', :'intent',
      'done_when', :'done_when',
      'files', case when :'files_json' <> '' then (:'files_json')::jsonb else null end,
      'keys', case when :'keys_json' <> '' then (:'keys_json')::jsonb else null end,
      'deps', case when :'deps_json' <> '' then (:'deps_json')::jsonb else null end,
      'to', nullif(:'to', ''),
      'profile', nullif(:'profile', ''),
      'reply_to', nullif(:'reply_to', ''),
      'about', nullif(:'about', ''),
      'thread', nullif(:'thread', ''),
      'priority', case when :'priority' <> '' then (:'priority')::int else null end
    )) as payload
),
sent_msg as (
  select lung.send(:'queue', :'submit_id', st.payload, 0) as msg_id
  from submit_state st
  where st.project_found and st.to_known
)
select jsonb_build_object(
  'project_found', st.project_found,
  'to_known', st.to_known,
  'message_id', (select msg_id from sent_msg limit 1),
  'ok', ((select msg_id from sent_msg limit 1) is not null)
)::text
from submit_state st`;
        const r = await runPsql(sql, [
          ["submit_id", submitId],
          ["queue", queue],
          ["project", projectSlug],
          ["intent", intentVal],
          ["done_when", doneWhenVal],
          ["files_json", filesJson],
          ["keys_json", keysJson],
          ["deps_json", depsJson],
          ["to", toVal],
          ["profile", profileVal],
          ["reply_to", replyToVal],
          ["about", aboutVal],
          ["thread", threadVal],
          ["priority", priorityVal],
        ]);
        if (!r.ok) {
          const status = r.code === 2 ? 400 : r.code === 10 ? 409 : 503;
          const error = r.code === 2 ? "bad_request" : r.code === 10 ? "not_applied" : "store_unreachable";
          return { status, body: { error, view: "submit", exit_code: r.code, detail: r.error ?? "unavailable" } };
        }
        const ans = objOf(r.json);
        if (!ans.project_found) {
          return { status: 404, body: { error: "not_found", view: "submit", detail: `project ${projectSlug} not found` } };
        }
        if (!ans.to_known) {
          return { status: 400, body: { error: "bad_request", refusal: "unknownIdentity", view: "submit", detail: `unknown identity ${toVal}` } };
        }
        if (!ans.ok || ans.message_id === null || ans.message_id === undefined) {
          return {
            status: 409,
            body: {
              error: "not_applied",
              view: "submit",
              detail: "submit could not be enqueued",
              id: submitId,
              queue,
            },
          };
        }
        const out: Record<string, unknown> = {
          ok: true,
          accepted: true,
          status: "queued",
          id: submitId,
          queue,
          project: projectSlug,
          message_id: ans.message_id,
        };
        if (ik.key) out.idempotency_key = ik.key;
        await recordIdempotency("submit", ik.key, 200, out);
        return { status: 200, body: out };
      };
      if (!tokCheck.present && b.require_confirmation === true) {
        const challenge = createConfirmationChallenge({
          commandKind: "submit",
          summary: `Submit consequential work item for project ${projectSlug}`,
          requiredRole: "operator",
          idempotencyKey: ik.key,
          execute: execSubmit,
        });
        return sendJson(res, challenge.status, headers, challenge.body);
      }
      const subOut = await execSubmit();
      if (tokCheck.present && tokCheck.ok && subOut.status >= 200 && subOut.status < 300) {
        tokCheck.rec.status = "consumed";
      }
      return sendJson(res, subOut.status, headers, subOut.body);
    }

    if (url.pathname === "/v1/commands/hold") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      const scope = typeof b.scope === "string" ? b.scope.trim() : "";
      if (scope !== "fleet" && scope !== "project" && scope !== "item" && scope !== "away") {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "scope must be fleet, project, item, or away" });
      }
      const requiredRole = scope === "fleet" || scope === "away" ? "owner" : "admin";
      if (!principalMeetsRole(currentPrincipal, requiredRole)) {
        return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: `${requiredRole} role required for ${scope} hold` });
      }
      if (!isNonEmptyParam(b.target_id) || !isSafeStewardIdent(b.target_id.trim())) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "target_id must be a valid non-empty identifier" });
      }
      const targetId = b.target_id.trim();
      if (typeof b.active !== "boolean") {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "active must be a boolean" });
      }
      const active = b.active;
      if (typeof b.reason !== "string" || !b.reason.trim() || b.reason.includes("\0")) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "reason must be a non-empty string" });
      }
      const reason = b.reason.trim();
      let ttlSeconds: number | null = null;
      if (b.ttl_seconds !== undefined && b.ttl_seconds !== null) {
        if (typeof b.ttl_seconds !== "number" || !Number.isInteger(b.ttl_seconds) || b.ttl_seconds <= 0) {
          return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "ttl_seconds must be a positive integer" });
        }
        ttlSeconds = b.ttl_seconds;
      }
      if (ik.key) {
        const dup = await checkIdempotency("hold", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "hold", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const tokCheck = validateConfirmationToken(b.confirmation_token, "hold");
      if (tokCheck.present && !tokCheck.ok) {
        return sendJson(res, tokCheck.status, headers, tokCheck.body);
      }
      const actorId = currentPrincipal ? currentPrincipal.principal_id : "00000000-0000-0000-0000-000000000000";
      const tenantId = currentPrincipal ? currentPrincipal.tenant_id : "00000000-0000-0000-0000-000000000000";
      const sql = `with target_exists as (
  select case
    when :'scope' in ('fleet', 'away') then true
    when :'scope' = 'project' then (
      exists (select 1 from lung.projects p where p.slug = :'target_id' or p.project_id::text = :'target_id')
      or exists (select 1 from lung.project_providers pp where pp.project_id::text = :'target_id')
      or exists (select 1 from lung.scopes s where s.kind = 'project' and (s.slug = :'target_id' or s.scope_id::text = :'target_id'))
    )
    when :'scope' = 'item' then (
      exists (select 1 from lung.items it where it.item_id::text = :'target_id' or it.slug = :'target_id')
      or exists (select 1 from pgmq.q_pool q where coalesce(q.message->>'id', '') = :'target_id' or q.msg_id::text = :'target_id')
      or exists (select 1 from lung.outcome o left join pgmq.a_pool a on a.msg_id = o.msg_id where o.q = 'pool' and (o.msg_id::text = :'target_id' or coalesce(a.message->>'id', '') = :'target_id'))
    )
    else false
  end as found
),
existing_hold as (
  select hold_id
  from lung.holds
  where tenant_id = :'tenant_id'::uuid
    and scope_type = :'scope'
    and target_id = :'target_id'
    and active = true
    and (expires_at is null or expires_at > now())
  order by created_at desc
  limit 1
),
released as (
  update lung.holds h
  set active = false,
      released_by = :'actor_id'::uuid,
      released_at = now(),
      updated_at = now()
  from target_exists te
  where te.found
    and :'active' = 'false'
    and h.tenant_id = :'tenant_id'::uuid
    and h.scope_type = :'scope'
    and h.target_id = :'target_id'
    and h.active = true
  returning h.hold_id::text as hold_id
),
inserted as (
  insert into lung.holds (tenant_id, scope_type, target_id, active, reason, expires_at, created_by)
  select
    :'tenant_id'::uuid,
    :'scope',
    :'target_id',
    true,
    :'reason',
    case when nullif(:'ttl_seconds', '') is not null then now() + make_interval(secs => :'ttl_seconds'::int) else null end,
    :'actor_id'::uuid
  from target_exists te
  where te.found
    and :'active' = 'true'
    and not exists (select 1 from existing_hold)
  returning hold_id::text as hold_id
)
select jsonb_build_object(
  'found', (select found from target_exists),
  'had_active', exists(select 1 from existing_hold),
  'hold_id', coalesce((select hold_id from inserted limit 1), (select hold_id::text from existing_hold limit 1), (select hold_id from released limit 1))
)::text`;
      const execHold = async (): Promise<{ status: number; body: Record<string, unknown> }> => {
        const r = await runPsql(sql, [
          ["scope", scope],
          ["target_id", targetId],
          ["active", active ? "true" : "false"],
          ["reason", reason],
          ["ttl_seconds", ttlSeconds !== null ? String(ttlSeconds) : ""],
          ["actor_id", actorId],
          ["tenant_id", tenantId],
        ]);
        if (!r.ok) {
          const status = r.code === 2 ? 400 : r.code === 10 ? 409 : 503;
          const error = r.code === 2 ? "bad_request" : r.code === 10 ? "not_applied" : "store_unreachable";
          return { status, body: { error, view: "hold", exit_code: r.code, detail: r.error ?? "unavailable" } };
        }
        const ans = objOf(r.json);
        if (!ans.found) {
          return { status: 404, body: { error: "not_found", view: "hold", detail: `${scope} target ${targetId} not found` } };
        }
        const out: Record<string, unknown> = {
          ok: true,
          scope,
          target_id: targetId,
          active,
          reason,
          ttl_seconds: ttlSeconds,
          hold_id: typeof ans.hold_id === "string" ? ans.hold_id : null,
        };
        if (ik.key) out.idempotency_key = ik.key;
        await recordIdempotency("hold", ik.key, 200, out);
        return { status: 200, body: out };
      };
      if (!tokCheck.present && b.require_confirmation === true && (scope === "fleet" || scope === "project")) {
        const challenge = createConfirmationChallenge({
          commandKind: "hold",
          summary: `${active ? "Place" : "Release"} ${scope} hold on ${targetId}: ${reason}`,
          requiredRole,
          idempotencyKey: ik.key,
          execute: execHold,
        });
        return sendJson(res, challenge.status, headers, challenge.body);
      }
      const holdOut = await execHold();
      if (tokCheck.present && tokCheck.ok && holdOut.status >= 200 && holdOut.status < 300) {
        tokCheck.rec.status = "consumed";
      }
      return sendJson(res, holdOut.status, headers, holdOut.body);
    }

    if (url.pathname === "/v1/commands/answer_ask") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      if (!isNonEmptyParam(b.ask_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "ask_id must be a non-empty string" });
      }
      if (!isNonEmptyParam(b.choice)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "choice must be a non-empty string" });
      }
      if (b.note !== undefined && b.note !== null && typeof b.note !== "string") {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "note must be a string" });
      }
      const askId = b.ask_id.trim();
      const choice = b.choice.trim();
      const note = typeof b.note === "string" ? b.note : "";
      if (ik.key) {
        const dup = await checkIdempotency("answer_ask", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "answer_ask", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const tokCheck = validateConfirmationToken(b.confirmation_token, "answer_ask");
      if (tokCheck.present && !tokCheck.ok) {
        return sendJson(res, tokCheck.status, headers, tokCheck.body);
      }
      const sql = `with target as (
  select ask_id, status, floored, stage
  from lung.asks
  where ask_id::text = :'ask_id'
  for update
),
inserted as (
  insert into lung.ask_answers (answer_id, ask_id, responder_kind, choice, note)
  select gen_random_uuid(), t.ask_id, 'human', :'choice', :'note'
  from target t
  where t.status = 'open'
  returning answer_id, ask_id, choice, note, answered_at
),
updated as (
  update lung.asks a
  set status = 'answered',
      stage = 'authorized',
      current_answer_id = i.answer_id,
      version = a.version + 1,
      updated_at = now()
  from inserted i
  where a.ask_id = i.ask_id
  returning a.ask_id::text as ask_id, a.status, a.stage, a.current_answer_id::text as answer_id, a.version
)
select jsonb_build_object(
  'found', exists(select 1 from target),
  'prior_status', (select status from target limit 1),
  'ok', exists(select 1 from updated),
  'ask_id', coalesce((select ask_id from updated limit 1), :'ask_id'),
  'answer_id', (select answer_id from updated limit 1),
  'status', (select status from updated limit 1),
  'stage', (select stage from updated limit 1),
  'choice', (select choice from inserted limit 1),
  'note', (select note from inserted limit 1),
  'version', (select version from updated limit 1)
)::text`;
      const execAnswerAsk = async (): Promise<{ status: number; body: Record<string, unknown> }> => {
        const r = await runPsql(sql, [["ask_id", askId], ["choice", choice], ["note", note]]);
        if (!r.ok) {
          const status = r.code === 2 ? 400 : r.code === 10 ? 409 : 503;
          const error = r.code === 2 ? "bad_request" : r.code === 10 ? "not_applied" : "store_unreachable";
          return { status, body: { error, view: "answer_ask", exit_code: r.code, detail: r.error ?? "unavailable" } };
        }
        const ans = objOf(r.json);
        if (!ans.found) {
          return { status: 404, body: { error: "not_found", view: "answer_ask", detail: "ask not found" } };
        }
        if (!ans.ok) {
          return { status: 409, body: { error: "not_applied", view: "answer_ask", detail: `ask is ${String(ans.prior_status ?? "not open")}` } };
        }
        const out: Record<string, unknown> = {
          ok: true,
          ask_id: String(ans.ask_id ?? askId),
          answer_id: String(ans.answer_id ?? ""),
          status: String(ans.status ?? "answered"),
          stage: String(ans.stage ?? "authorized"),
          choice: String(ans.choice ?? choice),
          note: String(ans.note ?? note),
          version: typeof ans.version === "number" ? ans.version : 1,
        };
        if (ik.key) out.idempotency_key = ik.key;
        await recordIdempotency("answer_ask", ik.key, 200, out);
        return { status: 200, body: out };
      };
      if (!tokCheck.present) {
        const askInfoRes = await runPsql(
          "/* gateway_ask_charter_check */ select reason_code, status from lung.asks where ask_id::text = :'ask_id' limit 1",
          [["ask_id", askId]],
        );
        if (askInfoRes.ok && askInfoRes.json && typeof askInfoRes.json === "object") {
          const askInfo = objOf(askInfoRes.json);
          const rc = typeof askInfo.reason_code === "string" ? askInfo.reason_code.trim() : "";
          const st = typeof askInfo.status === "string" ? askInfo.status : "";
          if (st === "open" && CHARTER_ASK_REASON_CODES.has(rc)) {
            if (!principalMeetsRole(currentPrincipal, "owner")) {
              return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: "owner role required for charter/goal ask" });
            }
            const challenge = createConfirmationChallenge({
              commandKind: "answer_ask",
              summary: `Answer charter/goal ask ${askId} (${rc}) with choice '${choice}'`,
              requiredRole: "owner",
              idempotencyKey: ik.key,
              execute: execAnswerAsk,
            });
            return sendJson(res, challenge.status, headers, challenge.body);
          }
        }
      }
      const ansOut = await execAnswerAsk();
      if (tokCheck.present && tokCheck.ok && ansOut.status >= 200 && ansOut.status < 300) {
        tokCheck.rec.status = "consumed";
      }
      return sendJson(res, ansOut.status, headers, ansOut.body);
    }

    if (url.pathname === "/v1/commands/approve_confirmation") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "notObject", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      const ik = parseIdempotencyKey(b);
      if (!ik.ok) return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: ik.detail });
      if (!isNonEmptyParam(b.confirmation_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "confirmation_id must be a non-empty string" });
      }
      if (!isNonEmptyParam(b.nonce)) {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "nonce must be a non-empty string" });
      }
      if (typeof b.approved !== "boolean") {
        return sendJson(res, 400, headers, { error: "bad_request", refusal: "wrongType", detail: "approved must be a boolean" });
      }
      if (ik.key) {
        const dup = await checkIdempotency("approve_confirmation", ik.key);
        if ("failRes" in dup) return failClosed(res, headers, "approve_confirmation", dup.failRes);
        if (dup.hit) return sendJson(res, dup.status, headers, dup.body);
      }
      const confId = b.confirmation_id.trim();
      const nonce = b.nonce.trim();
      const approved = b.approved;
      const rec = pendingConfirmations.get(confId);
      if (!rec) {
        return sendJson(res, 404, headers, { error: "not_found", view: "approve_confirmation", detail: "confirmation_id not found" });
      }
      if (Date.now() > rec.expires_at_ms) {
        return sendJson(res, 409, headers, { error: "not_applied", refusal: "confirmationRequired", view: "approve_confirmation", detail: "confirmation expired" });
      }
      if (rec.status !== "pending") {
        return sendJson(res, 409, headers, { error: "not_applied", refusal: "alreadyResolved", view: "approve_confirmation", detail: `confirmation already ${rec.status}` });
      }
      if (rec.nonce !== nonce) {
        return sendJson(res, 409, headers, { error: "not_applied", refusal: "confirmationRequired", view: "approve_confirmation", detail: "confirmation nonce mismatch" });
      }
      if (!principalMeetsRole(currentPrincipal, rec.required_role)) {
        return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: `${rec.required_role} role required` });
      }
      if (rec.actor_id && currentPrincipal && rec.actor_id !== currentPrincipal.principal_id && !principalMeetsRole(currentPrincipal, "admin")) {
        return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", detail: "confirmation actor mismatch" });
      }
      if (!approved) {
        rec.status = "rejected";
        const out: Record<string, unknown> = {
          ok: true,
          confirmation_id: rec.confirmation_id,
          status: "rejected",
          command_kind: rec.command_kind,
        };
        if (ik.key) out.idempotency_key = ik.key;
        await recordIdempotency("approve_confirmation", ik.key, 200, out);
        return sendJson(res, 200, headers, out);
      }
      rec.status = "approved";
      const execOut = await rec.execute();
      if (execOut.status >= 200 && execOut.status < 300) {
        rec.status = "consumed";
      }
      const out: Record<string, unknown> = {
        ...execOut.body,
        confirmation_id: rec.confirmation_id,
        confirmation_status: rec.status,
        command_kind: rec.command_kind,
      };
      if (ik.key) out.idempotency_key = ik.key;
      await recordIdempotency("approve_confirmation", ik.key, execOut.status, out);
      return sendJson(res, execOut.status, headers, out);
    }

    if (url.pathname === "/v1/commands/goal-upsert") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.slug)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "slug must be a non-empty string" });
      }
      if (!isNonEmptyParam(b.title)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "title must be a non-empty string" });
      }
      if (typeof b.priority !== "number" || !Number.isInteger(b.priority) || b.priority < 0) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "priority must be a non-negative integer" });
      }
      if (b.metric !== undefined && b.metric !== null && typeof b.metric !== "string") {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "metric must be a string" });
      }
      if (b.horizon !== undefined && b.horizon !== null && typeof b.horizon !== "string") {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "horizon must be a string" });
      }
      if (b.project_id !== undefined && b.project_id !== null && !isNonEmptyParam(b.project_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "project_id must be a non-empty string" });
      }
      const slug = b.slug.trim();
      const title = b.title.trim();
      const metric = typeof b.metric === "string" ? b.metric : "";
      const horizon = typeof b.horizon === "string" ? b.horizon : "";
      const priority = String(b.priority);
      const projectId = typeof b.project_id === "string" ? b.project_id.trim() : "";
      const sql = `with resolved_project as (
  select coalesce(
    nullif(:'project_id', '')::uuid,
    (select project_id from lung.goals order by created_at asc limit 1),
    (select project_id from lung.project_stewards where active order by updated_at desc limit 1),
    (select project_id from lung.project_providers order by created_at asc limit 1),
    '00000000-0000-0000-0000-000000000000'::uuid
  ) as project_id
)
insert into lung.goals (goal_id, project_id, slug, title, metric, horizon, priority)
select gen_random_uuid(), rp.project_id, :'slug', :'title', :'metric', :'horizon', :'priority'::integer
from resolved_project rp
on conflict (project_id, slug) do update set
  title = excluded.title,
  metric = excluded.metric,
  horizon = excluded.horizon,
  priority = excluded.priority,
  updated_at = now()
returning jsonb_build_object(
  'ok', true,
  'goal_id', goal_id::text,
  'project_id', project_id::text,
  'slug', slug,
  'title', title,
  'metric', metric,
  'horizon', horizon,
  'priority', priority
)::text`;
      const r = await runPsql(sql, [
        ["slug", slug],
        ["title", title],
        ["metric", metric],
        ["horizon", horizon],
        ["priority", priority],
        ["project_id", projectId],
      ]);
      if (!r.ok) return failClosed(res, headers, "goal-upsert", r);
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/commands/goal-reorder") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.goal_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "goal_id must be a non-empty string" });
      }
      if (typeof b.priority !== "number" || !Number.isInteger(b.priority) || b.priority < 0) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "priority must be a non-negative integer" });
      }
      const goalId = b.goal_id.trim();
      const priority = String(b.priority);
      const sql = `with updated as (
  update lung.goals
  set priority = :'priority'::integer,
      updated_at = now()
  where goal_id::text = :'goal_id'
  returning goal_id::text as goal_id, project_id::text as project_id, slug, title, priority
)
select jsonb_build_object(
  'found', exists(select 1 from updated),
  'goal', (select to_jsonb(u) from updated u limit 1)
)::text`;
      const r = await runPsql(sql, [["goal_id", goalId], ["priority", priority]]);
      if (!r.ok) return failClosed(res, headers, "goal-reorder", r);
      const ans = objOf(r.json);
      if (!ans.found) {
        return sendJson(res, 404, headers, { error: "not_found", view: "goal-reorder", detail: "goal not found" });
      }
      const goal = objOf(ans.goal);
      return sendJson(res, 200, headers, { ok: true, ...goal });
    }

    if (url.pathname === "/v1/commands/initiative-upsert") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.slug) || !isNonEmptyParam(b.title) || !isNonEmptyParam(b.goal_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "slug, title, and goal_id are required" });
      }
      const status = typeof b.status === "string" && b.status.trim() ? b.status.trim() : "active";
      if (!["proposed", "active", "paused", "completed", "abandoned"].includes(status)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid initiative status" });
      }
      const prio = typeof b.priority === "number" && Number.isInteger(b.priority) && b.priority >= 0 ? String(b.priority) : "0";
      const summary = typeof b.summary === "string" ? b.summary : "";
      const sql = `with g as (
  select goal_id, project_id from lung.goals
  where goal_id::text = :'goal_id' or slug = :'goal_id'
  order by created_at asc limit 1
)
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, summary, status, next_step, priority)
select gen_random_uuid(), g.project_id, g.goal_id, :'slug', :'title', :'summary', :'status',
       case when :'status' in ('completed', 'abandoned') then 'none' else 'plan_items' end,
       :'priority'::integer
from g
on conflict (project_id, slug) do update set
  goal_id = excluded.goal_id,
  title = excluded.title,
  summary = excluded.summary,
  status = excluded.status,
  next_step = case when excluded.status in ('completed', 'abandoned') then 'none' when lung.initiatives.next_step = 'none' then 'plan_items' else lung.initiatives.next_step end,
  priority = excluded.priority,
  updated_at = now(),
  version = lung.initiatives.version + 1
returning jsonb_build_object(
  'ok', true,
  'initiative_id', initiative_id::text,
  'project_id', project_id::text,
  'goal_id', goal_id::text,
  'slug', slug,
  'title', title,
  'summary', summary,
  'status', status,
  'priority', priority,
  'version', version
)::text`;
      const r = await runPsql(sql, [
        ["slug", b.slug.trim()],
        ["title", b.title.trim()],
        ["goal_id", b.goal_id.trim()],
        ["summary", summary],
        ["status", status],
        ["priority", prio],
      ]);
      if (!r.ok) return failClosed(res, headers, "initiative-upsert", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", detail: "goal not found" });
      readCache.clear();
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/commands/initiative-set-status") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.slug) || !isNonEmptyParam(b.status)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "slug and status are required" });
      }
      const status = b.status.trim();
      if (!["proposed", "active", "paused", "completed", "abandoned"].includes(status)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid initiative status" });
      }
      const sql = `update lung.initiatives
set status = :'status',
    next_step = case
      when :'status' in ('completed', 'abandoned') then 'none'
      when next_step = 'none' then 'plan_items'
      else next_step
    end,
    waiting_on_kind = case when :'status' = 'active' and waiting_on_kind = 'hold' then 'none' else waiting_on_kind end,
    updated_at = now(),
    version = version + 1
where slug = :'slug' or initiative_id::text = :'slug'
returning jsonb_build_object(
  'ok', true,
  'initiative_id', initiative_id::text,
  'slug', slug,
  'status', status,
  'next_step', next_step,
  'version', version
)::text`;
      const r = await runPsql(sql, [["slug", b.slug.trim()], ["status", status]]);
      if (!r.ok) return failClosed(res, headers, "initiative-set-status", r);
      if (r.json === null) return sendJson(res, 404, headers, { error: "not_found", detail: "initiative not found" });
      readCache.clear();
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/commands/kr-upsert") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try { body = await readJsonBody(req); } catch { return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" }); }
      if (typeof body !== "object" || body === null || Array.isArray(body)) return sendJson(res, 400, headers, { error: "bad_request" });
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.goal_id) || !isNonEmptyParam(b.metric_key) || !isNonEmptyParam(b.label)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "goal_id, metric_key, and label are required" });
      }
      const comp = typeof b.comparator === "string" && ["<=", ">=", "=="].includes(b.comparator) ? b.comparator : "<=";
      const target = typeof b.target === "number" && Number.isFinite(b.target) && b.target >= 0 ? String(Math.round(b.target)) : "0";
      const unit = typeof b.unit === "string" ? b.unit : "";
      const prio = typeof b.priority === "number" && Number.isInteger(b.priority) && b.priority >= 0 ? String(b.priority) : "0";
      const sql = `with g as (
  select goal_id from lung.goals where goal_id::text = :'goal_id' or slug = :'goal_id' limit 1
),
md as (
  insert into lung.metric_definitions (metric_key, label, unit, source_kind)
  values (:'metric_key', :'label', :'unit', 'reading')
  on conflict (metric_key) do nothing
),
up as (
  insert into lung.key_results (goal_id, metric_key, label, comparator, target, unit, priority)
  select g.goal_id, :'metric_key', :'label', :'comp', :'target'::bigint, :'unit', :'prio'::integer from g
  on conflict (goal_id, metric_key) do update set
    label = excluded.label, comparator = excluded.comparator, target = excluded.target,
    unit = excluded.unit, priority = excluded.priority, updated_at = now()
  returning kr_id, goal_id, metric_key, label, comparator, target, unit
)
select jsonb_build_object(
  'ok', true,
  'kr_id', up.kr_id::text,
  'goal_id', up.goal_id::text,
  'metric_key', up.metric_key,
  'label', up.label,
  'comparator', up.comparator,
  'target', up.target,
  'unit', up.unit,
  'refreshed', case when to_regprocedure('lung.refresh_key_results(text)') is not null then lung.refresh_key_results('pool') else 0 end
)::text from up`;
      const r = await runPsql(sql, [
        ["goal_id", b.goal_id.trim()], ["metric_key", b.metric_key.trim()], ["label", b.label.trim()],
        ["comp", comp], ["target", target], ["unit", unit], ["prio", prio],
      ]);
      if (!r.ok) return failClosed(res, headers, "kr-upsert", r);
      readCache.clear();
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/commands/kr-delete") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try { body = await readJsonBody(req); } catch { return sendJson(res, 400, headers, { error: "bad_request" }); }
      const b = (typeof body === "object" && body !== null ? body : {}) as Record<string, unknown>;
      if (!isNonEmptyParam(b.kr_id)) return sendJson(res, 400, headers, { error: "bad_request", detail: "kr_id required" });
      const r = await runPsql(`with del as (delete from lung.key_results where kr_id = :'kr_id'::uuid returning 1) select jsonb_build_object('ok', true, 'deleted', (select count(*)::int from del))::text`, [["kr_id", b.kr_id.trim()]]);
      if (!r.ok) return failClosed(res, headers, "kr-delete", r);
      readCache.clear();
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/commands/metric-record") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try { body = await readJsonBody(req); } catch { return sendJson(res, 400, headers, { error: "bad_request" }); }
      const b = (typeof body === "object" && body !== null ? body : {}) as Record<string, unknown>;
      if (!isNonEmptyParam(b.metric_key) || typeof b.value !== "number" || !Number.isFinite(b.value) || b.value < 0) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "metric_key and non-negative numeric value required" });
      }
      const src = typeof b.source === "string" && b.source.trim() ? b.source.trim() : "manual";
      const sql = `with ins as (
  insert into lung.metric_readings (metric_key, value, source)
  values (:'metric_key', :'value'::bigint, :'source')
  returning metric_key, value
)
select jsonb_build_object(
  'ok', true, 'metric_key', ins.metric_key, 'value', ins.value,
  'krs_updated', case when to_regprocedure('lung.refresh_key_results(text)') is not null then lung.refresh_key_results('pool') else 0 end
)::text from ins`;
      const r = await runPsql(sql, [["metric_key", b.metric_key.trim()], ["value", String(Math.round(b.value))], ["source", src]]);
      if (!r.ok) return failClosed(res, headers, "metric-record", r);
      readCache.clear();
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/commands/goal-delete") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.goal_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "goal_id must be a non-empty string" });
      }
      const goalId = b.goal_id.trim();
      const sql = `with target as (
  select goal_id, slug
  from lung.goals
  where goal_id::text = :'goal_id'
  for update
),
active_ini as (
  select count(*)::bigint as cnt
  from lung.initiatives i
  join target t on t.goal_id = i.goal_id
  where i.status not in ('completed', 'abandoned')
),
any_ini as (
  select count(*)::bigint as cnt
  from lung.initiatives i
  join target t on t.goal_id = i.goal_id
),
deleted as (
  delete from lung.goals g
  using target t
  where g.goal_id = t.goal_id
    and (select cnt from active_ini) = 0
    and (select cnt from any_ini) = 0
  returning g.goal_id::text as goal_id, g.slug
)
select jsonb_build_object(
  'found', exists(select 1 from target),
  'active_initiatives', coalesce((select cnt from active_ini), 0),
  'total_initiatives', coalesce((select cnt from any_ini), 0),
  'ok', exists(select 1 from deleted),
  'goal_id', coalesce((select goal_id from deleted limit 1), :'goal_id'),
  'slug', (select slug from deleted limit 1)
)::text`;
      const r = await runPsql(sql, [["goal_id", goalId]]);
      if (!r.ok) return failClosed(res, headers, "goal-delete", r);
      const ans = objOf(r.json);
      if (!ans.found) {
        return sendJson(res, 404, headers, { error: "not_found", view: "goal-delete", detail: "goal not found" });
      }
      if (!ans.ok) {
        const detail = Number(ans.active_initiatives ?? 0) > 0
          ? "goal has active initiatives"
          : "goal still has linked initiatives";
        return sendJson(res, 409, headers, { error: "not_applied", view: "goal-delete", detail });
      }
      return sendJson(res, 200, headers, {
        ok: true,
        goal_id: String(ans.goal_id ?? goalId),
        slug: typeof ans.slug === "string" ? ans.slug : "",
      });
    }

    if (url.pathname === "/v1/commands/providers-import") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const tmpDir = await mkdtemp(path.join(os.tmpdir(), "lung-gw-prov-"));
      try {
        const tmpFile = path.join(tmpDir, "providers.json");
        await writeFile(tmpFile, JSON.stringify(body), "utf8");
        const r = await runLungQueue(cfg.lungQueueBin, ["providers", "import", tmpFile], true);
        if (!r.ok) return failClosed(res, headers, "providers-import", r);
        return sendJson(res, 200, headers, r.json);
      } finally {
        await rm(tmpDir, { recursive: true, force: true });
      }
    }

    if (url.pathname === "/v1/commands/project-init") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try {
        body = await readJsonBody(req);
      } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const tmpDir = await mkdtemp(path.join(os.tmpdir(), "lung-gw-proj-"));
      try {
        const tmpFile = path.join(tmpDir, "project.json");
        await writeFile(tmpFile, JSON.stringify(body), "utf8");
        const r = await runLungQueue(cfg.lungQueueBin, ["project-init", tmpFile], true);
        if (!r.ok) return failClosed(res, headers, "project-init", r);
        return sendJson(res, 200, headers, r.json);
      } finally {
        await rm(tmpDir, { recursive: true, force: true });
      }
    }

    if (url.pathname === "/v1/views/users.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "admin")) {
        return sendJson(res, 403, headers, { error: "forbidden", detail: "admin or owner role required" });
      }
      const sql = `select jsonb_build_object(
  'principals', coalesce((
    select jsonb_agg(jsonb_build_object(
      'principal_id', p.principal_id::text,
      'tenant_id', p.tenant_id::text,
      'kind', p.kind,
      'status', p.status,
      'display_name', p.display_name,
      'email', nullif(p.metadata->>'email', ''),
      'provider', nullif(p.metadata->>'provider', ''),
      'created_at', to_char(p.created_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
      'updated_at', to_char(p.updated_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
      'channel_links', case when to_regclass('lung.channel_links') is not null then coalesce((
        select jsonb_agg(jsonb_build_object(
          'link_id', cl.link_id::text,
          'channel_kind', cl.channel_kind,
          'external_user_id', cl.external_user_id,
          'display_handle', cl.display_handle,
          'status', cl.status
        ) order by cl.channel_kind asc, cl.created_at asc)
        from lung.channel_links cl
        where cl.principal_id = p.principal_id and cl.status = 'active'
      ), '[]'::jsonb) else '[]'::jsonb end,
      'memberships', coalesce((
        select jsonb_agg(jsonb_build_object(
          'membership_id', sm.membership_id::text,
          'scope_id', sm.scope_id::text,
          'scope_slug', coalesce(sc.slug, ''),
          'scope_title', coalesce(sc.title, ''),
          'role', sm.role
        ) order by sc.slug asc, sm.membership_id asc)
        from lung.scope_memberships sm
        left join lung.scopes sc on sc.scope_id = sm.scope_id
        where sm.principal_id = p.principal_id
      ), '[]'::jsonb)
    ) order by p.created_at asc, p.principal_id asc)
    from lung.principals p
  ), '[]'::jsonb),
  'scopes', coalesce((
    select jsonb_agg(jsonb_build_object(
      'scope_id', s.scope_id::text,
      'slug', s.slug,
      'title', s.title,
      'kind', s.kind
    ) order by s.kind asc, s.slug asc)
    from lung.scopes s
    where s.status = 'active'
  ), '[]'::jsonb),
  'audit', coalesce((
    select jsonb_agg(jsonb_build_object(
      'audit_id', a.audit_id::text,
      'tenant_id', a.tenant_id::text,
      'actor_id', a.actor_id::text,
      'actor_name', ap.display_name,
      'target_id', a.target_id::text,
      'target_name', tp.display_name,
      'scope_id', a.scope_id::text,
      'scope_slug', sc.slug,
      'action_kind', a.action_kind,
      'decision', a.decision,
      'reason', a.reason,
      'created_at', to_char(a.created_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"')
    ) order by a.created_at desc, a.audit_id asc)
    from (
      select * from lung.auth_audit order by created_at desc, audit_id asc limit 50
    ) a
    left join lung.principals ap on ap.principal_id = a.actor_id
    left join lung.principals tp on tp.principal_id = a.target_id
    left join lung.scopes sc on sc.scope_id = a.scope_id
  ), '[]'::jsonb)
)::text`;
      const r = await runCachedPsql(`users.v1:${tenant}`, sql, [], refresh);
      if (!r.ok) return failClosed(res, headers, "users.v1", r);
      const data = objOf(r.json);
      return sendJson(res, 200, headers, {
        view: "users.v1",
        tenant,
        project: null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          principals: arrOf(data.principals),
          scopes: arrOf(data.scopes),
          audit: arrOf(data.audit),
        },
      });
    }

    if (url.pathname === "/v1/commands/auth-invite") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "admin")) {
        return sendJson(res, 403, headers, { error: "forbidden", detail: "admin or owner role required" });
      }
      let body: unknown;
      try { body = await readJsonBody(req); } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.display_name)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "display_name must be a non-empty string" });
      }
      const kind = typeof b.kind === "string" && VALID_KINDS.has(b.kind) ? b.kind : "human";
      const email = typeof b.email === "string" ? b.email.trim().toLowerCase() : "";
      if (kind === "human" && !isNonEmptyParam(email)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "email is required for human principals" });
      }
      const scopeId = typeof b.scope_id === "string" ? b.scope_id.trim() : "";
      const role = typeof b.role === "string" ? b.role.trim() : "viewer";
      if (scopeId && !VALID_ROLES.has(role)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid role" });
      }
      if (currentPrincipal && scopeId) {
        const actorRank = ROLE_RANK[highestRoleOfPrincipal(currentPrincipal)] ?? -1;
        if ((ROLE_RANK[role] ?? 99) > actorRank) {
          return sendJson(res, 403, headers, { error: "privilege_escalation", detail: "cannot grant role above actor's own rank" });
        }
      }
      const actorId = currentPrincipal ? currentPrincipal.principal_id : "";
      const tenantId = currentPrincipal ? currentPrincipal.tenant_id : "00000000-0000-0000-0000-000000000000";
      const sql = `with ins_p as (
  insert into lung.principals (tenant_id, kind, status, display_name, metadata)
  values (
    :'tenant_id'::uuid,
    :'kind',
    'invited',
    :'display_name',
    case when :'email' <> '' then jsonb_build_object('email', :'email') else '{}'::jsonb end
  )
  returning principal_id, tenant_id, kind, status, display_name, metadata, created_at, updated_at
),
ins_m as (
  insert into lung.scope_memberships (tenant_id, principal_id, scope_id, role, granted_by)
  select
    p.tenant_id,
    p.principal_id,
    :'scope_id'::uuid,
    :'role',
    nullif(:'actor_id', '')::uuid
  from ins_p p
  where :'scope_id' <> ''
  returning membership_id, scope_id, role
),
ins_audit as (
  insert into lung.auth_audit (tenant_id, actor_id, target_id, scope_id, action_kind, decision, reason)
  select
    p.tenant_id,
    nullif(:'actor_id', '')::uuid,
    p.principal_id,
    nullif(:'scope_id', '')::uuid,
    'invite',
    'grant',
    'principal invited'
  from ins_p p
)
select jsonb_build_object(
  'principal', (
    select jsonb_build_object(
      'principal_id', p.principal_id::text,
      'tenant_id', p.tenant_id::text,
      'kind', p.kind,
      'status', p.status,
      'display_name', p.display_name,
      'email', nullif(p.metadata->>'email', ''),
      'provider', nullif(p.metadata->>'provider', ''),
      'created_at', to_char(p.created_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
      'updated_at', to_char(p.updated_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
      'memberships', coalesce((
        select jsonb_agg(jsonb_build_object(
          'membership_id', m.membership_id::text,
          'scope_id', m.scope_id::text,
          'scope_slug', coalesce(sc.slug, ''),
          'scope_title', coalesce(sc.title, ''),
          'role', m.role
        ))
        from ins_m m
        left join lung.scopes sc on sc.scope_id = m.scope_id
      ), '[]'::jsonb)
    )
    from ins_p p
  )
)::text`;
      const r = await runPsql(sql, [
        ["tenant_id", tenantId],
        ["kind", kind],
        ["display_name", b.display_name.trim()],
        ["email", email],
        ["scope_id", scopeId],
        ["role", role],
        ["actor_id", actorId],
      ]);
      if (!r.ok) return failClosed(res, headers, "auth-invite", r);
      return sendJson(res, 200, headers, objOf(r.json));
    }

    if (url.pathname === "/v1/commands/auth-set-role") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "admin")) {
        return sendJson(res, 403, headers, { error: "forbidden", detail: "admin or owner role required" });
      }
      let body: unknown;
      try { body = await readJsonBody(req); } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.principal_id) || !isNonEmptyParam(b.scope_id) || typeof b.role !== "string" || !VALID_ROLES.has(b.role)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "principal_id, scope_id, and valid role are required" });
      }
      if (currentPrincipal) {
        const actorRank = ROLE_RANK[highestRoleOfPrincipal(currentPrincipal)] ?? -1;
        if ((ROLE_RANK[b.role] ?? 99) > actorRank) {
          return sendJson(res, 403, headers, { error: "privilege_escalation", detail: "cannot grant role above actor's own rank" });
        }
      }
      const actorId = currentPrincipal ? currentPrincipal.principal_id : "";
      const sql = `with target as (
  select principal_id, tenant_id from lung.principals where principal_id::text = :'principal_id'
),
existing_owner as (
  select sm.role
  from lung.scope_memberships sm
  where sm.principal_id::text = :'principal_id'
    and sm.scope_id::text = :'scope_id'
),
other_owners as (
  select count(*)::bigint as cnt
  from lung.scope_memberships sm
  join lung.principals p on p.principal_id = sm.principal_id
  where sm.scope_id::text = :'scope_id'
    and sm.role = 'owner'
    and sm.principal_id::text <> :'principal_id'
    and p.status = 'active'
),
blocked as (
  select exists(select 1 from existing_owner where role = 'owner')
     and :'role' <> 'owner'
     and (select cnt from other_owners) = 0 as is_last_owner
),
upserted as (
  insert into lung.scope_memberships (tenant_id, principal_id, scope_id, role, granted_by)
  select t.tenant_id, t.principal_id, :'scope_id'::uuid, :'role', nullif(:'actor_id', '')::uuid
  from target t, blocked bl
  where not bl.is_last_owner
  on conflict (principal_id, scope_id) do update
    set role = excluded.role,
        granted_by = excluded.granted_by,
        updated_at = now()
  returning membership_id, scope_id, role
),
ins_audit as (
  insert into lung.auth_audit (tenant_id, actor_id, target_id, scope_id, action_kind, decision, reason)
  select
    t.tenant_id,
    nullif(:'actor_id', '')::uuid,
    t.principal_id,
    :'scope_id'::uuid,
    'set_role',
    case when bl.is_last_owner then 'deny' else 'grant' end,
    case when bl.is_last_owner then 'last_owner_protected' else 'role updated to ' || :'role' end
  from target t, blocked bl
)
select jsonb_build_object(
  'found', exists(select 1 from target),
  'last_owner_protected', coalesce((select is_last_owner from blocked), false),
  'membership', (
    select jsonb_build_object(
      'membership_id', u.membership_id::text,
      'scope_id', u.scope_id::text,
      'scope_slug', coalesce(sc.slug, ''),
      'scope_title', coalesce(sc.title, ''),
      'role', u.role
    )
    from upserted u
    left join lung.scopes sc on sc.scope_id = u.scope_id
  )
)::text`;
      const r = await runPsql(sql, [
        ["principal_id", b.principal_id.trim()],
        ["scope_id", b.scope_id.trim()],
        ["role", b.role],
        ["actor_id", actorId],
      ]);
      if (!r.ok) return failClosed(res, headers, "auth-set-role", r);
      const ans = objOf(r.json);
      if (!ans.found) return sendJson(res, 404, headers, { error: "not_found", detail: "principal not found" });
      if (ans.last_owner_protected) {
        return sendJson(res, 409, headers, { error: "last_owner_protected", detail: "cannot demote the sole active owner of a scope" });
      }
      return sendJson(res, 200, headers, { ok: true, membership: ans.membership });
    }

    if (url.pathname === "/v1/commands/channel-link") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      let body: unknown;
      try { body = await readJsonBody(req); } catch { return sendJson(res, 400, headers, { error: "bad_request" }); }
      const b = (typeof body === "object" && body !== null ? body : {}) as Record<string, unknown>;
      if (!isNonEmptyParam(b.principal_id) || !isNonEmptyParam(b.external_user_id)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "principal_id and external_user_id are required" });
      }
      const kind = typeof b.channel_kind === "string" && b.channel_kind.trim() ? b.channel_kind.trim().toLowerCase() : "telegram";
      const extId = b.external_user_id.trim();
      const chatId = typeof b.external_chat_id === "string" && b.external_chat_id.trim() ? b.external_chat_id.trim() : extId;
      const handle = typeof b.display_handle === "string" ? b.display_handle.trim() : "";
      const sql = `insert into lung.channel_links (tenant_id, principal_id, channel_kind, external_user_id, external_chat_id, display_handle, status)
select p.tenant_id, p.principal_id, :'kind', :'ext_id', :'chat_id', :'handle', 'active'
from lung.principals p where p.principal_id = :'pid'::uuid
on conflict (channel_kind, external_user_id) do update set
  principal_id = excluded.principal_id, external_chat_id = excluded.external_chat_id,
  display_handle = excluded.display_handle, status = 'active', updated_at = now()
returning jsonb_build_object('ok', true, 'link_id', link_id::text)::text`;
      const r = await runPsql(sql, [["pid", b.principal_id.trim()], ["kind", kind], ["ext_id", extId], ["chat_id", chatId], ["handle", handle]]);
      if (!r.ok) return failClosed(res, headers, "channel-link", r);
      readCache.clear();
      return sendJson(res, 200, headers, r.json);
    }

    if (url.pathname === "/v1/commands/auth-set-status") {
      if (req.method !== "POST") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      if (!principalMeetsRole(currentPrincipal, "admin")) {
        return sendJson(res, 403, headers, { error: "forbidden", detail: "admin or owner role required" });
      }
      let body: unknown;
      try { body = await readJsonBody(req); } catch {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "invalid JSON body" });
      }
      if (typeof body !== "object" || body === null || Array.isArray(body)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "body must be a JSON object" });
      }
      const b = body as Record<string, unknown>;
      if (!isNonEmptyParam(b.principal_id) || typeof b.status !== "string" || !VALID_STATUSES.has(b.status)) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "principal_id and valid status are required" });
      }
      const actorId = currentPrincipal ? currentPrincipal.principal_id : "";
      const reason = typeof b.reason === "string" ? b.reason.trim() : "";
      const sql = `with target as (
  select principal_id, tenant_id, status from lung.principals where principal_id::text = :'principal_id'
),
sole_owner_scopes as (
  select count(*)::bigint as cnt
  from lung.scope_memberships sm
  where sm.principal_id::text = :'principal_id'
    and sm.role = 'owner'
    and not exists (
      select 1
      from lung.scope_memberships other
      join lung.principals op on op.principal_id = other.principal_id
      where other.scope_id = sm.scope_id
        and other.role = 'owner'
        and other.principal_id <> sm.principal_id
        and op.status = 'active'
    )
),
blocked as (
  select :'status' <> 'active' and (select cnt from sole_owner_scopes) > 0 as is_last_owner
),
updated as (
  update lung.principals p
  set status = :'status',
      updated_at = now()
  from target t, blocked bl
  where p.principal_id = t.principal_id
    and not bl.is_last_owner
  returning p.principal_id, p.tenant_id, p.kind, p.status, p.display_name, p.metadata, p.created_at, p.updated_at
),
ins_audit as (
  insert into lung.auth_audit (tenant_id, actor_id, target_id, scope_id, action_kind, decision, reason)
  select
    t.tenant_id,
    nullif(:'actor_id', '')::uuid,
    t.principal_id,
    null,
    'set_status',
    case when bl.is_last_owner then 'deny' when :'status' = 'active' then 'allow' else 'revoke' end,
    case when bl.is_last_owner then 'last_owner_protected' when :'reason' <> '' then :'reason' else 'status set to ' || :'status' end
  from target t, blocked bl
)
select jsonb_build_object(
  'found', exists(select 1 from target),
  'last_owner_protected', coalesce((select is_last_owner from blocked), false),
  'principal', (
    select jsonb_build_object(
      'principal_id', p.principal_id::text,
      'tenant_id', p.tenant_id::text,
      'kind', p.kind,
      'status', p.status,
      'display_name', p.display_name,
      'email', nullif(p.metadata->>'email', ''),
      'provider', nullif(p.metadata->>'provider', ''),
      'created_at', to_char(p.created_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
      'updated_at', to_char(p.updated_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS"Z"'),
      'memberships', '[]'::jsonb
    )
    from updated p
  )
)::text`;
      const r = await runPsql(sql, [
        ["principal_id", b.principal_id.trim()],
        ["status", b.status],
        ["actor_id", actorId],
        ["reason", reason],
      ]);
      if (!r.ok) return failClosed(res, headers, "auth-set-status", r);
      const ans = objOf(r.json);
      if (!ans.found) return sendJson(res, 404, headers, { error: "not_found", detail: "principal not found" });
      if (ans.last_owner_protected) {
        return sendJson(res, 409, headers, { error: "last_owner_protected", detail: "cannot suspend or revoke the sole active owner of a scope" });
      }
      return sendJson(res, 200, headers, { ok: true, principal: ans.principal });
    }

    if (url.pathname.startsWith("/v1/views/domain.")) {
      if (req.method !== "GET") {
        return sendJson(res, 405, headers, { error: "method_not_allowed" });
      }
      const viewName = url.pathname.slice("/v1/views/".length);
      if (!DOMAIN_VIEW_NAME_RE.test(viewName)) {
        return sendJson(res, 400, headers, {
          error: "bad_request",
          refusal: "wrongType",
          view: viewName,
          detail: "domain view path must match domain.<ns>.<name>.v<N>",
        });
      }
      if (project !== null && (!isNonEmptyParam(project) || !isSafeIdent(project.trim()))) {
        return sendJson(res, 400, headers, {
          error: "bad_request",
          refusal: "wrongType",
          view: viewName,
          detail: "project must be a valid non-empty identifier",
        });
      }
      const projVal = project === null ? null : project.trim();
      if (currentPrincipal) {
        if (!projVal || url.searchParams.getAll("project").length !== 1 ||
            url.searchParams.getAll("tenant").some(t => t !== cfg.defaultTenant)) {
          return sendJson(res, 403, headers, { error: "forbidden", refusal: "unauthorized", view: viewName });
        }
        // Resolve the same read grant as the edge gateway, before the cache.
        const access = await runPsql(
          "select to_json(public.lung_gateway_project_read(:'actor'::uuid, :'project'))",
          [["actor", currentPrincipal.principal_id], ["project", projVal]],
        );
        if (!access.ok) return failClosed(res, headers, "domain-project-read", access);
        if (access.json !== true) {
          return sendJson(res, 403, headers, {
            error: "forbidden",
            refusal: "unauthorized",
            view: viewName,
            detail: `principal lacks scope membership for project ${projVal}`,
          });
        }
      }

      const providerBase = (cfg.domainViewProviders ?? {})[viewName];
      if (!providerBase) {
        return sendJson(res, 400, headers, {
          error: "bad_request",
          refusal: "unknownViewVersion",
          view: viewName,
          detail: `unregistered domain view: ${viewName}`,
        });
      }

      const targetUrl = new URL(providerBase);
      bindDomainQuery(targetUrl, url, tenant, projVal);

      const actorKey = currentPrincipal ? currentPrincipal.principal_id : "local";
      const cacheKey = JSON.stringify(["domain", actorKey, viewName, targetUrl.toString()]);
      const r = await runCachedWith(
        cacheKey,
        async (): Promise<CmdResult> => {
          const ac = new AbortController();
          const timer = setTimeout(() => ac.abort(), 15000);
          try {
            const upstream = await fetch(targetUrl.toString(), {
              method: "GET",
              headers: { Accept: "application/json" },
              signal: ac.signal,
            });
            if (!upstream.ok) {
              return {
                ok: false,
                code: upstream.status >= 400 && upstream.status < 500 ? 10 : 3,
                error: `domain view provider returned HTTP ${upstream.status}`,
              };
            }
            const raw: unknown = await upstream.json().catch(() => null);
            if (typeof raw !== "object" || raw === null || Array.isArray(raw)) {
              return { ok: false, code: 3, error: "domain view provider returned non-object JSON" };
            }
            const envObj = raw as Record<string, unknown>;
            if (envObj.view !== viewName) {
              return {
                ok: false,
                code: 3,
                error: `domain view envelope mismatch: expected ${viewName}, got ${String(envObj.view ?? "missing")}`,
              };
            }
            if (typeof envObj.tenant === "string" && envObj.tenant && envObj.tenant !== tenant) {
              return {
                ok: false,
                code: 3,
                error: `domain view tenant mismatch: expected ${tenant}, got ${envObj.tenant}`,
              };
            }
            if (
              projVal !== null &&
              typeof envObj.project === "string" &&
              envObj.project &&
              envObj.project !== projVal
            ) {
              return {
                ok: false,
                code: 3,
                error: `domain view project mismatch: expected ${projVal}, got ${envObj.project}`,
              };
            }
            if (
              envObj.freshness !== "live" &&
              envObj.freshness !== "snapshot"
            ) {
              return {
                ok: false,
                code: 3,
                error: `domain view invalid freshness: ${String(envObj.freshness ?? "missing")}`,
              };
            }
            if (
              typeof envObj.data !== "object" ||
              envObj.data === null ||
              Array.isArray(envObj.data)
            ) {
              return { ok: false, code: 3, error: "domain view provider missing object data field" };
            }
            return {
              ok: true,
              code: 0,
              json: {
                view: viewName,
                tenant: typeof envObj.tenant === "string" && envObj.tenant ? envObj.tenant : tenant,
                project:
                  envObj.project === null
                    ? null
                    : typeof envObj.project === "string" && envObj.project
                      ? envObj.project
                      : projVal,
                as_of_ms:
                  typeof envObj.as_of_ms === "number" && Number.isFinite(envObj.as_of_ms)
                    ? envObj.as_of_ms
                    : nowMs,
                freshness: envObj.freshness,
                data: envObj.data,
              },
            };
          } catch (err: unknown) {
            const msg = err instanceof Error ? err.message : "domain view provider unreachable";
            return { ok: false, code: 3, error: msg };
          } finally {
            clearTimeout(timer);
          }
        },
        refresh,
      );
      if (!r.ok) {
        return failClosed(res, headers, viewName, r);
      }
      return sendJson(res, 200, headers, r.json);
    }

    // Decision 0086: delegate any `/v1/*` route not handled by a LAN-specific override directly
    // to the single shared `@lung/ui/server` `handleLungGateway` core over injected `psql` + local-auth ports.
    // This gives LAN automatic parity with every Cloud RPC/view/command (`files.v1`, `attachments.v1`,
    // `goal-create`, `initiative-create`, `secret-deposit`, etc.) with zero duplicate SQL or JSON remapping.
    if (url.pathname.startsWith("/v1/")) {
      const rpcPort: NonNullable<EdgeGatewayConfig["rpc"]> = async (rpcName, payload) => {
        if (!/^[a-z0-9_]+$/.test(rpcName)) {
          return { ok: false, status: 400, detail: `invalid rpc name: ${rpcName}` };
        }
        const entries = Object.entries(payload).filter(([k]) => /^[a-z0-9_]+$/.test(k));
        const argExprs: string[] = [];
        const vars: Array<[string, string]> = [];
        for (let i = 0; i < entries.length; i++) {
          const [k, v] = entries[i];
          const vn = `a${i}`;
          if (v === null || v === undefined) {
            argExprs.push(`${k} => null`);
          } else if (typeof v === "boolean") {
            argExprs.push(`${k} => ${v ? "true" : "false"}`);
          } else if (typeof v === "number") {
            argExprs.push(`${k} => ${Number.isFinite(v) ? String(v) : "0"}`);
          } else if (typeof v === "object") {
            vars.push([vn, JSON.stringify(v)]);
            argExprs.push(`${k} => :'${vn}'::jsonb`);
          } else {
            vars.push([vn, String(v)]);
            argExprs.push(`${k} => :'${vn}'`);
          }
        }
        const sql = `select public.${rpcName}(${argExprs.join(", ")})::text;`;
        const r = await runPsql(sql, vars, true);
        if (!r.ok) {
          const msg = (r.error || "").trim();
          const st = msg.includes("forbidden") ? 403 : msg.includes("bad_request") ? 400 : 503;
          return { ok: false, status: st, detail: msg || "rpc_failed" };
        }
        return { ok: true, data: r.json };
      };

      const authPort: NonNullable<EdgeGatewayConfig["authenticate"]> = async () => {
        if (currentPrincipal) {
          return {
            auth_required: false,
            approved: true,
            supabase_url: null,
            supabase_anon_key: null,
            principal: {
              principal_id: currentPrincipal.principal_id,
              tenant_id: currentPrincipal.tenant_id,
              kind: currentPrincipal.kind,
              status: currentPrincipal.status,
              display_name: currentPrincipal.display_name,
              email: currentPrincipal.email ?? "local@lung",
              memberships: currentPrincipal.memberships,
            },
          };
        }
        // Local/tailnet operator mode when auth is not enforced
        const r = await runPsql(
          `select jsonb_build_object(
            'principal_id', p.principal_id::text, 'tenant_id', p.tenant_id::text,
            'kind', p.kind, 'status', p.status, 'display_name', p.display_name,
            'email', coalesce(p.metadata->>'email', 'local@lung'),
            'memberships', coalesce((
              select jsonb_agg(jsonb_build_object('scope_id', sm.scope_id::text, 'scope_slug', s.slug, 'role', sm.role))
              from lung.scope_memberships sm join lung.scopes s on s.scope_id = sm.scope_id
              where sm.principal_id = p.principal_id
            ), '[]'::jsonb)
          )::text from lung.principals p where p.status = 'active' order by p.created_at asc limit 1;`,
          [],
          true,
        );
        const pObj = r.ok && typeof r.json === "object" && r.json !== null ? (r.json as Record<string, unknown>) : {
          principal_id: "00000000-0000-0000-0000-000000000000",
          tenant_id: "00000000-0000-0000-0000-000000000000",
          kind: "human",
          status: "active",
          display_name: "Local Operator",
          email: "local@lung",
          memberships: [{ scope_id: "00000000-0000-7000-9000-000000000001", scope_slug: "portfolio", role: "owner" }],
        };
        return {
          auth_required: false,
          approved: true,
          supabase_url: null,
          supabase_anon_key: null,
          principal: pObj,
        };
      };

      const rawBody = req.method === "GET" || req.method === "HEAD" ? undefined : await readBody(req);
      const reqHeaders = new Headers();
      for (const [k, v] of Object.entries(req.headers)) {
        if (typeof v === "string") reqHeaders.set(k, v);
        else if (Array.isArray(v)) reqHeaders.set(k, v.join(", "));
      }
      const webReq = new Request(url.toString(), {
        method: req.method,
        headers: reqHeaders,
        body: rawBody && rawBody.length > 0 ? rawBody : undefined,
      });
      const edgeCfg: EdgeGatewayConfig = {
        tenant,
        supabaseUrl: "",
        supabaseAnonKey: "",
        supabaseSecretKey: "",
        livekitUrl: process.env.LIVEKIT_URL?.trim() || undefined,
        livekitApiKey: process.env.LIVEKIT_API_KEY?.trim() || undefined,
        livekitApiSecret: process.env.LIVEKIT_API_SECRET?.trim() || undefined,
        rpc: rpcPort,
        authenticate: authPort,
      };
      const webResp = await handleLungGateway(webReq, edgeCfg);
      const respText = await webResp.text();
      res.writeHead(webResp.status, {
        ...headers,
        "content-type": webResp.headers.get("content-type") ?? "application/json; charset=utf-8",
      });
      res.end(respText);
      return;
    }

    if (req.method !== "GET") {
      return sendJson(res, 405, headers, { error: "method_not_allowed" });
    }

    sendJson(res, 404, headers, { error: "not_found", path: url.pathname });
    };

    if (currentPrincipal) {
      await rlsActorStorage.run(buildActorContext(currentPrincipal), handleAuthed);
    } else {
      await handleAuthed();
    }
  });
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const cfg = configFromEnv();
  const srv = createGatewayServer(cfg);
  srv.listen(cfg.port, cfg.host, () => {
    const addr = srv.address();
    const boundPort = typeof addr === "object" && addr ? addr.port : cfg.port;
    console.log(`PORT ${boundPort}`);
  });
}
