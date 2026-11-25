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

export function createGatewayServer(cfg: GatewayConfig): http.Server {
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
    const nowMs = Date.now();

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
      const r = await runLungQueue(cfg.lungQueueBin, ["fleet-view", tenant]);
      if (!r.ok) return failClosed(res, headers, "fleet.v1", r);
      const raw = r.json as Record<string, unknown>;
      return sendJson(res, 200, headers, {
        view: "fleet.v1",
        tenant: (raw.tenant as string) ?? tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: raw,
      });
    }

    if (url.pathname === "/v1/views/register.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const r = await runLungQueue(cfg.lungQueueBin, ["register", "--json"]);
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
      const r = await runLungQueue(cfg.lungQueueBin, ["register", "--json"]);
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
      const args = project ? ["decisions", "--json", project] : ["decisions", "--json"];
      const r = await runLungQueue(cfg.lungQueueBin, args);
      if (!r.ok) return failClosed(res, headers, "decisions-log.v1", r);
      const env = r.json as { data?: { decisions?: unknown[] }; tenant?: string | null; project?: string | null; as_of_ms?: number | null; freshness?: string };
      return sendJson(res, 200, headers, {
        view: "decisions-log.v1",
        tenant: env.tenant ?? tenant,
        project: env.project ?? project ?? null,
        as_of_ms: env.as_of_ms ?? nowMs,
        freshness: env.freshness ?? "live",
        data: { decisions: env.data?.decisions ?? [] },
      });
    }

    if (url.pathname === "/v1/views/providers.v1") {
      if (req.method !== "GET") return sendJson(res, 405, headers, { error: "method_not_allowed" });
      const args = project ? ["providers", project] : ["providers"];
      const r = await runLungQueue(cfg.lungQueueBin, args);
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
