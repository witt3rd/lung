import http from "node:http";
import { execFile } from "node:child_process";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { promisify } from "node:util";

const execFileAsync = promisify(execFile);

export interface GatewayConfig {
  host: string;
  port: number;
  lungQueueBin: string;
  defaultTenant: string;
  allowedOriginPrefix: string;
}

export function configFromEnv(argv: string[] = process.argv.slice(2)): GatewayConfig {
  let port = Number(process.env.LUNG_GATEWAY_PORT ?? "8787");
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--port" && argv[i + 1]) {
      port = Number(argv[i + 1]);
      i++;
    }
  }
  return {
    host: process.env.LUNG_GATEWAY_HOST ?? "127.0.0.1",
    port: Number.isFinite(port) && port >= 0 ? port : 8787,
    lungQueueBin: process.env.LUNG_QUEUE_BIN ?? ".lake/build/bin/lung-queue",
    defaultTenant: process.env.LUNG_GATEWAY_TENANT ?? "default",
    allowedOriginPrefix: process.env.LUNG_GATEWAY_CORS_ORIGIN ?? "http://localhost",
  };
}

interface CmdResult {
  ok: boolean;
  code: number;
  json?: unknown;
  error?: string;
}

const READ_CACHE_TTL_MS = 5000;

interface ReadCacheEntry {
  expiresAt: number;
  result: CmdResult;
}

async function runLungQueue(bin: string, args: string[], parseJson = true): Promise<CmdResult> {
  try {
    const { stdout } = await execFileAsync(bin, args, { maxBuffer: 16 * 1024 * 1024 });
    return { ok: true, code: 0, json: parseJson ? JSON.parse(stdout) : stdout };
  } catch (err: unknown) {
    const e = err as { code?: number | string; stderr?: string; message?: string };
    const exitCode = typeof e.code === "number" ? e.code : 1;
    const msg = (e.stderr && e.stderr.trim()) || e.message || "lung-queue failed";
    return { ok: false, code: exitCode, error: msg };
  }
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

function objOf(v: unknown): Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v) ? (v as Record<string, unknown>) : {};
}

function arrOf(v: unknown): unknown[] {
  return Array.isArray(v) ? v : [];
}

export function createGatewayServer(cfg: GatewayConfig): http.Server {
  const readCache = new Map<string, ReadCacheEntry>();

  async function runCachedView(args: string[], refresh: boolean): Promise<CmdResult> {
    const key = JSON.stringify(args);
    const now = Date.now();
    if (!refresh) {
      const hit = readCache.get(key);
      if (hit && hit.expiresAt > now) {
        return hit.result;
      }
      if (hit) readCache.delete(key);
    }
    const r = await runLungQueue(cfg.lungQueueBin, args, true);
    if (r.ok) {
      readCache.set(key, { expiresAt: Date.now() + READ_CACHE_TTL_MS, result: r });
    } else {
      readCache.delete(key);
    }
    return r;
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

    if (url.pathname === "/v1/views/fleet.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const pg = parsePagination(url.searchParams);
      if (!pg.ok) return sendJson(res, 400, headers, { error: "bad_request", view: "fleet.v1", detail: pg.detail });
      const r = await runCachedView(["fleet-view", tenant], refresh);
      if (!r.ok) return failClosed(res, headers, "fleet.v1", r);
      const raw = objOf(r.json);
      const sections = objOf(raw.sections);
      const portfolio = arrOf(sections.portfolio);
      const workers = arrOf(sections.workers);
      const alerts = arrOf(sections.alerts);
      const queue = arrOf(sections.queue);
      const filteredQueue = queue.filter((entry) => {
        const row = objOf(objOf(entry).row);
        if (project && String(row.project ?? "") !== project) return false;
        if (pg.value.status && String(row.state ?? "").toLowerCase() !== pg.value.status) return false;
        if (pg.value.q) {
          const hay = `${String(row.id ?? "")} ${String(row.title ?? "")} ${String(row.project ?? "")} ${String(row.class ?? "")}`.toLowerCase();
          if (!hay.includes(pg.value.q)) return false;
        }
        return true;
      });
      const total = filteredQueue.length;
      const items = filteredQueue.slice(pg.value.offset, pg.value.offset + pg.value.limit);
      return sendJson(res, 200, headers, {
        view: "fleet.v1",
        tenant: (raw.tenant as string) ?? tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          ...raw,
          summary: { portfolio, alerts, trend: arrOf(sections.trend), digest: arrOf(sections.digest) },
          workers,
          items,
          total,
          limit: pg.value.limit,
          offset: pg.value.offset,
        },
      });
    }

    if (url.pathname === "/v1/views/today.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const [fleetRes, regRes] = await Promise.all([
        runCachedView(["fleet-view", tenant], refresh),
        runCachedView(["register", "--json"], refresh),
      ]);
      if (!fleetRes.ok) return failClosed(res, headers, "today.v1", fleetRes);
      if (!regRes.ok) return failClosed(res, headers, "today.v1", regRes);

      const fleetRaw = objOf(fleetRes.json);
      const sections = objOf(fleetRaw.sections);
      const workers = arrOf(sections.workers);
      const alerts = arrOf(sections.alerts);
      const queue = arrOf(sections.queue);
      const regData = objOf(objOf(regRes.json).data);
      const openAsks = arrOf(regData.open_asks);

      const cutoff24h = Math.floor(nowMs / 1000) - 86400;
      let active = 0;
      let idlePaused = 0;
      const inFlight: Array<{ host: string; item: string; age_seconds: number }> = [];
      for (const entry of workers) {
        const w = objOf(entry).row ? objOf(objOf(entry).row) : objOf(entry);
        const phase = String(w.phase ?? "");
        if (phase === "idle" || phase === "paused") {
          idlePaused++;
        } else {
          active++;
          inFlight.push({
            host: String(w.host ?? ""),
            item: String(w.item ?? ""),
            age_seconds: typeof w.since_seconds === "number" ? w.since_seconds : 0,
          });
        }
      }

      let landed24h = 0;
      let blocked24h = 0;
      let spend24hPico = 0n;
      const recentBlocks: Array<{ kind: "block"; id: string; title: string; project: string; at: number; block_kind: string | null }> = [];
      for (const entry of queue) {
        const q = objOf(entry).row ? objOf(objOf(entry).row) : objOf(entry);
        const state = String(q.state ?? "");
        const at = typeof q.at === "number" ? q.at : 0;
        if (at >= cutoff24h) {
          if (state === "landed") landed24h++;
          else if (state === "blocked") blocked24h++;
          if (state === "landed" || state === "blocked" || state === "cancelled") {
            spend24hPico += asBigIntPico(q.spent_pico);
          }
        }
        if (state === "blocked") {
          recentBlocks.push({
            kind: "block",
            id: String(q.id ?? ""),
            title: String(q.title ?? ""),
            project: String(q.project ?? ""),
            at,
            block_kind: typeof q.block_kind === "string" ? q.block_kind : null,
          });
        }
      }

      const askAttention = openAsks
        .map((a) => {
          const ask = objOf(a);
          return {
            kind: "ask" as const,
            id: String(ask.ask_id ?? ""),
            title: String(ask.question ?? ""),
            reason_code: String(ask.reason_code ?? ""),
            priority_rank: typeof ask.priority_rank === "number" ? ask.priority_rank : 999,
          };
        })
        .sort((a, b) => a.priority_rank - b.priority_rank);
      const alertAttention = alerts.map((a) => {
        const al = objOf(a).row ? objOf(objOf(a).row) : objOf(a);
        return {
          kind: "alert" as const,
          id: String(al.subject ?? ""),
          title: String(al.title ?? ""),
          project: String(al.project ?? ""),
          alert_kind: String(al.kind ?? ""),
          since: typeof al.since === "number" ? al.since : 0,
        };
      });
      recentBlocks.sort((a, b) => b.at - a.at);
      alertAttention.sort((a, b) => b.since - a.since);

      const needsAttention = [...askAttention, ...alertAttention, ...recentBlocks].slice(0, 10);

      return sendJson(res, 200, headers, {
        view: "today.v1",
        tenant: (fleetRaw.tenant as string) ?? tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: {
          kpis: {
            fleet: { active, idle_paused: idlePaused },
            finished_24h: { landed: landed24h, blocked: blocked24h },
            needs_you: openAsks.length,
            spend_24h_usd: formatPicoUsd(spend24hPico),
            spend_24h_pico: spend24hPico.toString(),
          },
          needs_attention: needsAttention,
          in_flight: inFlight,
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
      return sendJson(res, 200, headers, {
        view: "decisions-log.v1",
        tenant: env.tenant ?? tenant,
        project: env.project ?? project ?? null,
        as_of_ms: env.as_of_ms ?? nowMs,
        freshness: env.freshness ?? "live",
        data: {
          decisions: items,
          items,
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

    if (url.pathname === "/v1/commands/cancel") {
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
      const id = typeof b.id === "string" ? b.id.trim() : "";
      const queue = typeof b.queue === "string" && b.queue.trim() ? b.queue.trim() : "pool";
      if (!id) {
        return sendJson(res, 400, headers, { error: "bad_request", detail: "id must be a non-empty string" });
      }
      const r = await runLungQueue(cfg.lungQueueBin, ["cancel", queue, id], false);
      if (!r.ok) return failClosed(res, headers, "cancel", r);
      return sendJson(res, 200, headers, { ok: true, id, queue });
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

    if (req.method !== "GET") {
      return sendJson(res, 405, headers, { error: "method_not_allowed" });
    }

    sendJson(res, 404, headers, { error: "not_found", path: url.pathname });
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
