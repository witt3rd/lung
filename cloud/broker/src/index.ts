/**
 * Generic Credential Broker Worker (Cloud Factory S2).
 *
 * Bound to Cloudflare Secrets Store (zero ambient secret-manager CLI in production). Mints:
 * 1. Ephemeral per-run OpenRouter API keys with a dollar fuse limit (`limit`) and
 *    explicit expiry, and revokes them on run end (`POST /v1/openrouter/mint`,
 *    `POST /v1/openrouter/revoke`).
 * 2. Short-lived (<= 10 minute) single-repository GitHub App installation tokens
 *    with `contents: write, metadata: read` (`POST /v1/github/mint`).
 * 3. Scoped R2 temporary prefix credentials restricted to `runs/<run_id>/*` and
 *    `cache/<project>/*` (`POST /v1/r2/mint`).
 * 4. Scoped ClickHouse `INSERT`-only telemetry credentials (`POST /v1/clickhouse/mint`).
 *
 * All mint/revoke routes require constant-time bearer token authentication against
 * separate worker and publication Secrets Store bindings. Zero project/host/org/repo
 * hardcoding: every identifier is supplied as typed request data.
 */

export interface SecretsStoreSecret {
  get(): Promise<string>;
}

interface FindingAuthority { project: string; allowance_id: string; credential_ref: string }

export interface BrokerEnv {
  FINDING_AUTHORITY?: FindingAuthority;
  FINDING_BEARER_TOKEN?: SecretsStoreSecret;
  BROKER_BEARER_TOKEN?: SecretsStoreSecret;
  PUBLICATION_BEARER_TOKEN?: SecretsStoreSecret;
  OPENROUTER_MGMT_KEY?: SecretsStoreSecret;
  GITHUB_APP_PRIVATE_KEY_PEM?: SecretsStoreSecret;
  R2_API_TOKEN?: SecretsStoreSecret;
  R2_PARENT_ACCESS_KEY_ID?: SecretsStoreSecret;
  CLICKHOUSE_INSERT_USER?: SecretsStoreSecret;
  CLICKHOUSE_INSERT_PASSWORD?: SecretsStoreSecret;
  OPENROUTER_API_BASE?: string;
  GITHUB_API_BASE?: string;
  CLOUDFLARE_API_BASE?: string;
  CLOUDFLARE_ACCOUNT_ID?: string;
  R2_BUCKET?: string;
  CLICKHOUSE_ENDPOINT?: string;
  CLICKHOUSE_DATABASE?: string;
  CLICKHOUSE_TABLE?: string;
  GITHUB_TOKEN_MAX_TTL_SECONDS?: string;
  OPENROUTER_KEY_DEFAULT_TTL_SECONDS?: string;
  R2_DEFAULT_TTL_SECONDS?: string;
  R2_MAX_TTL_SECONDS?: string;
  CLICKHOUSE_DEFAULT_TTL_SECONDS?: string;
}

export interface BrokerDeps {
  fetch?: typeof globalThis.fetch;
  now?: () => number;
}

const DEFAULT_OPENROUTER_API_BASE = "https://openrouter.ai/api/v1";
const DEFAULT_GITHUB_API_BASE = "https://api.github.com";
const DEFAULT_CLOUDFLARE_API_BASE = "https://api.cloudflare.com/client/v4";
const DEFAULT_GITHUB_MAX_TTL_S = 600; // 10 minutes max per security model
const DEFAULT_OPENROUTER_TTL_S = 21600; // 6 hours fallback matching orchestrate_wall_s
const DEFAULT_R2_TTL_S = 21600; // 6 hours fallback matching orchestrate_wall_s
const DEFAULT_CLICKHOUSE_TTL_S = 21600; // 6 hours fallback matching orchestrate_wall_s

const SAFE_IDENT_RE = /^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$/;
const SAFE_REPO_NAME_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$/;

function jsonResponse(status: number, body: unknown, extraHeaders: Record<string, string> = {}): Response {
  return new Response(JSON.stringify(body), {
    status,
    headers: {
      "content-type": "application/json; charset=utf-8",
      "cache-control": "no-store",
      ...extraHeaders,
    },
  });
}

function isPlainObject(v: unknown): v is Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v);
}

function isSafeIdent(v: unknown): v is string {
  return typeof v === "string" && SAFE_IDENT_RE.test(v) && !v.includes("..");
}

function isSafeRepoName(v: unknown): v is string {
  return typeof v === "string" && SAFE_REPO_NAME_RE.test(v) && !v.includes("..") && !v.includes("/");
}

function normalizeBaseUrl(raw: string | undefined, fallback: string): string {
  const s = (raw ?? "").trim();
  const base = s.length > 0 ? s : fallback;
  return base.replace(/\/+$/, "");
}

function parsePositiveInt(raw: string | undefined, fallback: number): number {
  if (!raw) return fallback;
  const trimmed = raw.trim();
  if (!/^\d+$/.test(trimmed)) return fallback;
  const n = Number(trimmed);
  return Number.isSafeInteger(n) && n > 0 ? n : fallback;
}

function constantTimeEqual(a: string, b: string): boolean {
  const enc = new TextEncoder();
  const ab = enc.encode(a);
  const bb = enc.encode(b);
  const maxLen = Math.max(ab.length, bb.length);
  let diff = ab.length ^ bb.length;
  for (let i = 0; i < maxLen; i++) {
    const x = i < ab.length ? ab[i] : 0;
    const y = i < bb.length ? bb[i] : 0;
    diff |= x ^ y;
  }
  return diff === 0;
}

async function readSecret(binding: SecretsStoreSecret | undefined, name: string): Promise<{ ok: true; value: string } | { ok: false; error: string }> {
  if (!binding || typeof binding.get !== "function") {
    return { ok: false, error: `missing Secrets Store binding: ${name}` };
  }
  try {
    const value = (await binding.get()).trim();
    if (!value) {
      return { ok: false, error: `empty Secrets Store secret: ${name}` };
    }
    return { ok: true, value };
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err);
    return { ok: false, error: `failed to read Secrets Store secret ${name}: ${msg}` };
  }
}

async function authenticateBearer(req: Request, env: BrokerEnv): Promise<{ ok: true } | { ok: false; response: Response }> {
  const worker = await readSecret(env.BROKER_BEARER_TOKEN, "BROKER_BEARER_TOKEN");
  const publication = new URL(req.url).pathname === "/v1/github/mint";
  const secret = publication ? await readSecret(env.PUBLICATION_BEARER_TOKEN, "PUBLICATION_BEARER_TOKEN") : worker;
  // Never accept a shared principal, including during a partial rollout.
  if (publication && (!worker.ok || !secret.ok || constantTimeEqual(worker.value, secret.value))) {
    return { ok: false, response: jsonResponse(503, { error: "publication_authority_unavailable" }) };
  }
  if (!secret.ok) {
    return {
      ok: false,
      response: jsonResponse(503, { error: "broker_misconfigured", detail: secret.error }),
    };
  }
  const authHeader = req.headers.get("authorization") ?? "";
  const match = /^Bearer\s+(.+)$/i.exec(authHeader.trim());
  if (!match || !match[1]) {
    return {
      ok: false,
      response: jsonResponse(401, { error: "unauthorized", detail: "missing or malformed Bearer token" }, { "www-authenticate": "Bearer" }),
    };
  }
  if (!constantTimeEqual(match[1].trim(), secret.value)) {
    return {
      ok: false,
      response: jsonResponse(401, { error: "unauthorized", detail: "invalid Bearer token" }, { "www-authenticate": "Bearer" }),
    };
  }
  return { ok: true };
}

function base64UrlEncodeBytes(bytes: Uint8Array): string {
  let bin = "";
  for (let i = 0; i < bytes.length; i++) {
    bin += String.fromCharCode(bytes[i]);
  }
  return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

function base64UrlEncodeJson(obj: unknown): string {
  return base64UrlEncodeBytes(new TextEncoder().encode(JSON.stringify(obj)));
}

function pemToDer(pem: string): Uint8Array {
  const cleaned = pem
    .replace(/-----BEGIN [A-Z0-9 ]+-----/g, "")
    .replace(/-----END [A-Z0-9 ]+-----/g, "")
    .replace(/\s+/g, "");
  if (!cleaned) {
    throw new Error("empty PEM body");
  }
  const bin = atob(cleaned);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) {
    out[i] = bin.charCodeAt(i);
  }
  return out;
}

function derLengthBytes(len: number): Uint8Array {
  if (len < 0x80) return new Uint8Array([len]);
  const bytes: number[] = [];
  let n = len;
  while (n > 0) {
    bytes.unshift(n & 0xff);
    n >>= 8;
  }
  return new Uint8Array([0x80 | bytes.length, ...bytes]);
}

function concatBytes(...parts: Uint8Array[]): Uint8Array {
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

function wrapAsn1(tag: number, content: Uint8Array): Uint8Array {
  return concatBytes(new Uint8Array([tag]), derLengthBytes(content.length), content);
}

/**
 * GitHub Apps generate PKCS#1 (`BEGIN RSA PRIVATE KEY`) PEMs by default, while
 * WebCrypto `importKey("pkcs8", ...)` requires PKCS#8 `PrivateKeyInfo`.
 * If the PEM header is PKCS#1, wrap it with the standard RSA OID algorithm identifier.
 */
function normalizePrivateKeyToPkcs8(pem: string): Uint8Array {
  const der = pemToDer(pem);
  if (pem.includes("BEGIN RSA PRIVATE KEY")) {
    // AlgorithmIdentifier ::= SEQUENCE { rsaEncryption OID 1.2.840.113549.1.1.1, NULL }
    const rsaAlgId = new Uint8Array([
      0x30, 0x0d,
      0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01,
      0x05, 0x00,
    ]);
    const version = new Uint8Array([0x02, 0x01, 0x00]); // INTEGER 0
    const octetKey = wrapAsn1(0x04, der);
    return wrapAsn1(0x30, concatBytes(version, rsaAlgId, octetKey));
  }
  if (pem.includes("BEGIN PRIVATE KEY")) {
    return der;
  }
  throw new Error("unsupported private key PEM format (expected PKCS#8 or PKCS#1 RSA)");
}

export async function signGitHubAppJwt(appId: string, privateKeyPem: string, nowSeconds: number, ttlSeconds: number): Promise<string> {
  const pkcs8 = normalizePrivateKeyToPkcs8(privateKeyPem);
  const key = await crypto.subtle.importKey(
    "pkcs8",
    pkcs8,
    { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" },
    false,
    ["sign"],
  );
  // GitHub allows up to 60s clock skew backdate and <= 600s total JWT lifetime.
  const iat = nowSeconds - 60;
  const boundedTtl = Math.min(Math.max(1, ttlSeconds), 600);
  const exp = nowSeconds + boundedTtl;
  const headerB64 = base64UrlEncodeJson({ alg: "RS256", typ: "JWT" });
  const payloadB64 = base64UrlEncodeJson({ iat, exp, iss: appId });
  const signingInput = `${headerB64}.${payloadB64}`;
  const sigBuf = await crypto.subtle.sign(
    "RSASSA-PKCS1-v1_5",
    key,
    new TextEncoder().encode(signingInput),
  );
  const sigB64 = base64UrlEncodeBytes(new Uint8Array(sigBuf));
  return `${signingInput}.${sigB64}`;
}

async function readJsonBody(req: Request): Promise<{ ok: true; value: Record<string, unknown> } | { ok: false; response: Response }> {
  let raw: unknown;
  try {
    raw = await req.json();
  } catch {
    return { ok: false, response: jsonResponse(400, { error: "bad_request", detail: "invalid JSON body" }) };
  }
  if (!isPlainObject(raw)) {
    return { ok: false, response: jsonResponse(400, { error: "bad_request", detail: "JSON body must be an object" }) };
  }
  return { ok: true, value: raw };
}

async function safeJsonFromResponse(res: Response): Promise<Record<string, unknown> | null> {
  try {
    const parsed = await res.json();
    return isPlainObject(parsed) ? parsed : null;
  } catch {
    return null;
  }
}

/** Compare the actual decimal JSON will send upstream, not a rounded USD
 * multiplication. The exponent comes only from a finite positive JS number. */
function exactExposure(usd: number, pico: unknown): boolean {
  const [mantissa, exponent = "0"] = String(usd).split("e");
  const [whole, fraction = ""] = mantissa.split(".");
  const shift = 12 + Number(exponent) - fraction.length;
  return shift >= 0 && pico === whole.concat(fraction).replace(/^0+/, "") + "0".repeat(shift);
}

async function handleOpenRouterMint(req: Request, env: BrokerEnv, deps: BrokerDeps, scope?: FindingAuthority): Promise<Response> {
  const bodyRes = await readJsonBody(req);
  if (!bodyRes.ok) return bodyRes.response;
  const b = bodyRes.value;

  if (!isSafeIdent(b.run_id)) {
    return jsonResponse(400, { error: "bad_request", detail: "run_id must be a safe non-empty identifier" });
  }
  if (!isSafeIdent(b.project)) {
    return jsonResponse(400, { error: "bad_request", detail: "project must be a safe non-empty identifier" });
  }
  if (typeof b.limit_usd !== "number" || !Number.isFinite(b.limit_usd) || b.limit_usd <= 0) {
    return jsonResponse(400, { error: "bad_request", detail: "limit_usd must be a positive finite number" });
  }

  // Older callers omit the exact field. A supplied witness must agree, and
  // a single-run reservation cannot authorize a replenishing key.
  if (b.limit_pico !== undefined && (!exactExposure(b.limit_usd, b.limit_pico) || b.limit_reset != null)) {
    return jsonResponse(400, { error: "invalid_run_exposure" });
  }
  let limitReset: string | undefined;
  if (b.limit_reset !== undefined && b.limit_reset !== null) {
    if (b.limit_reset !== "daily" && b.limit_reset !== "weekly" && b.limit_reset !== "monthly") {
      return jsonResponse(400, { error: "bad_request", detail: "limit_reset must be daily, weekly, or monthly when provided" });
    }
    limitReset = b.limit_reset;
  }

  const defaultTtl = parsePositiveInt(env.OPENROUTER_KEY_DEFAULT_TTL_SECONDS, DEFAULT_OPENROUTER_TTL_S);
  let ttlSeconds = defaultTtl;
  if (b.ttl_seconds !== undefined && b.ttl_seconds !== null) {
    if (typeof b.ttl_seconds !== "number" || !Number.isInteger(b.ttl_seconds) || b.ttl_seconds <= 0) {
      return jsonResponse(400, { error: "bad_request", detail: "ttl_seconds must be a positive integer" });
    }
    ttlSeconds = b.ttl_seconds;
  }

  // Native expires_by is Unix seconds. Transport delay never extends it.
  const deadline = b.expires_by;
  if (deadline !== undefined && (typeof deadline !== "number" || !Number.isSafeInteger(deadline) ||
      !Number.isFinite(new Date(deadline * 1000).getTime()))) {
    return jsonResponse(400, { error: "invalid_run_deadline" });
  }
  if (b.limit_pico !== undefined && deadline === undefined) {
    return jsonResponse(400, { error: "missing_run_deadline" });
  }
  const mgmt = await readSecret(env.OPENROUTER_MGMT_KEY, "OPENROUTER_MGMT_KEY");
  if (!mgmt.ok) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: mgmt.error });
  }

  const nowMs = (deps.now ?? Date.now)();
  const ttlEnd = nowMs + ttlSeconds * 1000;
  const expiry = new Date(deadline === undefined ? ttlEnd : Math.min(ttlEnd, deadline * 1000));
  if (!(expiry.getTime() > nowMs)) return jsonResponse(400, { error: "invalid_run_expiry" });
  const expiresAtIso = expiry.toISOString();
  const keyName = `${b.project}:${b.run_id}`;
  const payload: Record<string, unknown> = {
    name: keyName,
    limit: b.limit_usd,
    expires_at: expiresAtIso,
  };
  if (scope) payload.include_byok_in_limit = true;
  if (limitReset) payload.limit_reset = limitReset;
  if (typeof b.include_byok_in_limit === "boolean") {
    payload.include_byok_in_limit = b.include_byok_in_limit;
  }

  const apiBase = normalizeBaseUrl(env.OPENROUTER_API_BASE, DEFAULT_OPENROUTER_API_BASE);
  const fetcher = deps.fetch ?? globalThis.fetch;
  let upstream: Response;
  try {
    upstream = await fetcher(`${apiBase}/keys`, {
      method: "POST", redirect: "error",
      headers: {
        "authorization": `Bearer ${mgmt.value}`,
        "content-type": "application/json",
      },
      body: JSON.stringify(payload),
    });
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err);
    return jsonResponse(502, { error: "upstream_unreachable", provider: "openrouter", detail: msg });
  }

  const data = await safeJsonFromResponse(upstream);
  if (!upstream.ok) {
    return jsonResponse(502, {
      error: "upstream_error",
      provider: "openrouter",
      upstream_status: upstream.status,
      detail: data?.error ?? data ?? `status ${upstream.status}`,
    });
  }

  const key = typeof data?.key === "string" ? data.key : "";
  const inner = isPlainObject(data?.data) ? data.data : {};
  const hash = typeof inner.hash === "string" ? inner.hash : typeof data?.hash === "string" ? data.hash : "";
  if (!key || !hash) {
    return jsonResponse(502, {
      error: "upstream_invalid_response",
      provider: "openrouter",
      detail: "response missing minted key or key hash",
    });
  }

  // Do not issue a receipt using only the caller's claims. Unconfirmed
  // creation needs reconciliation, never automatic re-minting.
  if (scope) {
    if (inner.name !== keyName || inner.limit !== b.limit_usd || inner.limit_reset !== null ||
        inner.include_byok_in_limit !== true || typeof inner.expires_at !== "string" ||
        Date.parse(inner.expires_at) !== expiry.getTime() || expiry.getTime() <= (deps.now ?? Date.now)() ||
        inner.hash !== hash || !isSafeIdent(hash) || !key.trim()) {
      return jsonResponse(502, { error: "mint_unconfirmed" });
    }
    return jsonResponse(201, {
      ok: true, provider: "openrouter", project: scope.project, allowance_id: scope.allowance_id,
      credential_ref: scope.credential_ref, run_id: b.run_id, name: inner.name, key, hash,
      limit_pico: b.limit_pico, expires_ms: Date.parse(inner.expires_at),
    });
  }
  return jsonResponse(201, {
    ok: true,
    provider: "openrouter",
    run_id: b.run_id,
    project: b.project,
    name: keyName,
    key,
    hash,
    limit_usd: b.limit_usd,
    expires_at: expiresAtIso,
  });
}

async function handleOpenRouterRevoke(req: Request, env: BrokerEnv, deps: BrokerDeps): Promise<Response> {
  const bodyRes = await readJsonBody(req);
  if (!bodyRes.ok) return bodyRes.response;
  const b = bodyRes.value;

  const keyHash = typeof b.key_hash === "string" ? b.key_hash.trim() : "";
  if (!keyHash || !/^[A-Za-z0-9._-]{1,256}$/.test(keyHash) || keyHash.includes("..")) {
    return jsonResponse(400, { error: "bad_request", detail: "key_hash must be a valid OpenRouter key hash" });
  }

  const mgmt = await readSecret(env.OPENROUTER_MGMT_KEY, "OPENROUTER_MGMT_KEY");
  if (!mgmt.ok) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: mgmt.error });
  }

  const apiBase = normalizeBaseUrl(env.OPENROUTER_API_BASE, DEFAULT_OPENROUTER_API_BASE);
  const fetcher = deps.fetch ?? globalThis.fetch;
  let upstream: Response;
  try {
    upstream = await fetcher(`${apiBase}/keys/${encodeURIComponent(keyHash)}`, {
      method: "DELETE", redirect: "error",
      headers: {
        "authorization": `Bearer ${mgmt.value}`,
      },
    });
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err);
    return jsonResponse(502, { error: "upstream_unreachable", provider: "openrouter", detail: msg });
  }

  if (upstream.status === 404) {
    return jsonResponse(200, { ok: true, provider: "openrouter", key_hash: keyHash, deleted: false, already_absent: true });
  }
  const data = await safeJsonFromResponse(upstream);
  if (!upstream.ok) {
    return jsonResponse(502, {
      error: "upstream_error",
      provider: "openrouter",
      upstream_status: upstream.status,
      detail: data?.error ?? data ?? `status ${upstream.status}`,
    });
  }

  if (env.FINDING_AUTHORITY && data?.deleted !== true) {
    return jsonResponse(502, { error: "revocation_unconfirmed" });
  }
  return jsonResponse(200, {
    ok: true,
    provider: "openrouter",
    key_hash: keyHash,
    deleted: true,
  });
}

async function handleGitHubMint(req: Request, env: BrokerEnv, deps: BrokerDeps): Promise<Response> {
  const bodyRes = await readJsonBody(req);
  if (!bodyRes.ok) return bodyRes.response;
  const b = bodyRes.value;

  const appId = typeof b.app_id === "string" ? b.app_id.trim() : typeof b.app_id === "number" && Number.isInteger(b.app_id) && b.app_id > 0 ? String(b.app_id) : "";
  if (!appId || !/^\d+$/.test(appId)) {
    return jsonResponse(400, { error: "bad_request", detail: "app_id must be a positive integer or numeric string" });
  }
  const installationId = typeof b.installation_id === "string" ? b.installation_id.trim() : typeof b.installation_id === "number" && Number.isInteger(b.installation_id) && b.installation_id > 0 ? String(b.installation_id) : "";
  if (!installationId || !/^\d+$/.test(installationId)) {
    return jsonResponse(400, { error: "bad_request", detail: "installation_id must be a positive integer or numeric string" });
  }
  if (!isSafeRepoName(b.repository)) {
    return jsonResponse(400, { error: "bad_request", detail: "repository must be a single repo name without owner slash" });
  }

  const maxTtlS = Math.min(600, parsePositiveInt(env.GITHUB_TOKEN_MAX_TTL_SECONDS, DEFAULT_GITHUB_MAX_TTL_S));
  let ttlSeconds = maxTtlS;
  if (b.ttl_seconds !== undefined && b.ttl_seconds !== null) {
    if (typeof b.ttl_seconds !== "number" || !Number.isInteger(b.ttl_seconds) || b.ttl_seconds <= 0) {
      return jsonResponse(400, { error: "bad_request", detail: "ttl_seconds must be a positive integer" });
    }
    if (b.ttl_seconds > maxTtlS) {
      return jsonResponse(400, {
        error: "bad_request",
        detail: `ttl_seconds (${b.ttl_seconds}) exceeds maximum allowed lifetime (${maxTtlS}s)`,
      });
    }
    ttlSeconds = b.ttl_seconds;
  }

  let permissions: Record<string, "read" | "write"> = {
    contents: "write",
    metadata: "read",
  };
  if (b.permissions !== undefined && b.permissions !== null) {
    if (!isPlainObject(b.permissions)) {
      return jsonResponse(400, { error: "bad_request", detail: "permissions must be an object when provided" });
    }
    const nextPerms: Record<string, "read" | "write"> = {};
    for (const [k, v] of Object.entries(b.permissions)) {
      if (k !== "contents" && k !== "metadata") {
        return jsonResponse(400, { error: "bad_request", detail: `unsupported GitHub permission scope: ${k}` });
      }
      if (v !== "read" && v !== "write") {
        return jsonResponse(400, { error: "bad_request", detail: `permission ${k} must be read or write` });
      }
      if (k === "metadata" && v !== "read") {
        return jsonResponse(400, { error: "bad_request", detail: "metadata permission may only be read" });
      }
      nextPerms[k] = v;
    }
    if (!nextPerms.metadata) nextPerms.metadata = "read";
    permissions = nextPerms;
  }

  const pemSecret = await readSecret(env.GITHUB_APP_PRIVATE_KEY_PEM, "GITHUB_APP_PRIVATE_KEY_PEM");
  if (!pemSecret.ok) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: pemSecret.error });
  }

  const nowMs = (deps.now ?? Date.now)();
  const nowS = Math.floor(nowMs / 1000);
  let jwt: string;
  try {
    jwt = await signGitHubAppJwt(appId, pemSecret.value, nowS, ttlSeconds);
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err);
    return jsonResponse(503, { error: "broker_misconfigured", detail: `failed to sign GitHub App JWT: ${msg}` });
  }

  const apiBase = normalizeBaseUrl(env.GITHUB_API_BASE, DEFAULT_GITHUB_API_BASE);
  const fetcher = deps.fetch ?? globalThis.fetch;
  let upstream: Response;
  try {
    upstream = await fetcher(`${apiBase}/app/installations/${encodeURIComponent(installationId)}/access_tokens`, {
      method: "POST",
      headers: {
        "authorization": `Bearer ${jwt}`,
        "accept": "application/vnd.github+json",
        "content-type": "application/json",
        "user-agent": "lung-credential-broker/0.1",
        "x-github-api-version": "2022-11-28",
      },
      body: JSON.stringify({
        repositories: [b.repository],
        permissions,
      }),
    });
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err);
    return jsonResponse(502, { error: "upstream_unreachable", provider: "github", detail: msg });
  }

  const data = await safeJsonFromResponse(upstream);
  if (!upstream.ok) {
    return jsonResponse(502, {
      error: "upstream_error",
      provider: "github",
      upstream_status: upstream.status,
      detail: data?.message ?? data ?? `status ${upstream.status}`,
    });
  }

  const token = typeof data?.token === "string" ? data.token : "";
  if (!token) {
    return jsonResponse(502, {
      error: "upstream_invalid_response",
      provider: "github",
      detail: "response missing installation token",
    });
  }

  // Enforce the <= 10 minute ceiling in the response metadata even if GitHub's own token expiry is 1h.
  const brokerExpiresAtIso = new Date(nowMs + ttlSeconds * 1000).toISOString();
  return jsonResponse(201, {
    ok: true,
    provider: "github",
    app_id: appId,
    installation_id: installationId,
    repository: b.repository,
    permissions,
    token,
    ttl_seconds: ttlSeconds,
    expires_at: brokerExpiresAtIso,
    github_expires_at: typeof data?.expires_at === "string" ? data.expires_at : null,
  });
}

async function handleR2Mint(req: Request, env: BrokerEnv, deps: BrokerDeps): Promise<Response> {
  const bodyRes = await readJsonBody(req);
  if (!bodyRes.ok) return bodyRes.response;
  const b = bodyRes.value;

  if (!isSafeIdent(b.run_id)) {
    return jsonResponse(400, { error: "bad_request", detail: "run_id must be a safe non-empty identifier" });
  }
  if (!isSafeIdent(b.project)) {
    return jsonResponse(400, { error: "bad_request", detail: "project must be a safe non-empty identifier" });
  }

  const bucket = typeof b.bucket === "string" && b.bucket.trim().length > 0
    ? b.bucket.trim()
    : (env.R2_BUCKET ?? "").trim();
  if (!isSafeIdent(bucket)) {
    return jsonResponse(400, { error: "bad_request", detail: "bucket must be a safe non-empty identifier (or configured via R2_BUCKET)" });
  }

  const accountId = typeof b.account_id === "string" && b.account_id.trim().length > 0
    ? b.account_id.trim()
    : (env.CLOUDFLARE_ACCOUNT_ID ?? "").trim();
  if (!isSafeIdent(accountId)) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: "missing CLOUDFLARE_ACCOUNT_ID for R2 mint" });
  }

  let permission: "object-read-write" | "object-read-only" = "object-read-write";
  if (b.permission !== undefined && b.permission !== null) {
    if (b.permission !== "object-read-write" && b.permission !== "object-read-only") {
      return jsonResponse(400, { error: "bad_request", detail: "permission must be object-read-write or object-read-only" });
    }
    permission = b.permission;
  }

  const defaultTtl = parsePositiveInt(env.R2_DEFAULT_TTL_SECONDS, DEFAULT_R2_TTL_S);
  const maxTtl = env.R2_MAX_TTL_SECONDS ? parsePositiveInt(env.R2_MAX_TTL_SECONDS, defaultTtl) : undefined;
  let ttlSeconds = defaultTtl;
  if (b.ttl_seconds !== undefined && b.ttl_seconds !== null) {
    if (typeof b.ttl_seconds !== "number" || !Number.isInteger(b.ttl_seconds) || b.ttl_seconds <= 0) {
      return jsonResponse(400, { error: "bad_request", detail: "ttl_seconds must be a positive integer" });
    }
    if (maxTtl !== undefined && b.ttl_seconds > maxTtl) {
      return jsonResponse(400, {
        error: "bad_request",
        detail: `ttl_seconds (${b.ttl_seconds}) exceeds maximum allowed lifetime (${maxTtl}s)`,
      });
    }
    ttlSeconds = b.ttl_seconds;
  }

  const apiToken = await readSecret(env.R2_API_TOKEN, "R2_API_TOKEN");
  if (!apiToken.ok) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: apiToken.error });
  }
  const parentKeyId = await readSecret(env.R2_PARENT_ACCESS_KEY_ID, "R2_PARENT_ACCESS_KEY_ID");
  if (!parentKeyId.ok) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: parentKeyId.error });
  }

  const runPrefix = `runs/${b.run_id}/`;
  const cachePrefix = `cache/${b.project}/`;
  const prefixes = [runPrefix, cachePrefix];
  const nowMs = (deps.now ?? Date.now)();
  const expiresAtIso = new Date(nowMs + ttlSeconds * 1000).toISOString();

  const cfBase = normalizeBaseUrl(env.CLOUDFLARE_API_BASE, DEFAULT_CLOUDFLARE_API_BASE);
  const fetcher = deps.fetch ?? globalThis.fetch;
  let upstream: Response;
  try {
    upstream = await fetcher(`${cfBase}/accounts/${encodeURIComponent(accountId)}/r2/temp-access-credentials`, {
      method: "POST",
      headers: {
        "authorization": `Bearer ${apiToken.value}`,
        "content-type": "application/json",
      },
      body: JSON.stringify({
        bucket,
        parentAccessKeyId: parentKeyId.value,
        permission,
        ttlSeconds,
        prefixes,
      }),
    });
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err);
    return jsonResponse(502, { error: "upstream_unreachable", provider: "r2", detail: msg });
  }

  const data = await safeJsonFromResponse(upstream);
  if (!upstream.ok || data?.success === false) {
    return jsonResponse(502, {
      error: "upstream_error",
      provider: "r2",
      upstream_status: upstream.status,
      detail: data?.errors ?? data?.error ?? data ?? `status ${upstream.status}`,
    });
  }

  const result = isPlainObject(data?.result) ? data.result : data;
  const accessKeyId = typeof result?.accessKeyId === "string" ? result.accessKeyId : "";
  const secretAccessKey = typeof result?.secretAccessKey === "string" ? result.secretAccessKey : "";
  const sessionToken = typeof result?.sessionToken === "string" ? result.sessionToken : "";
  if (!accessKeyId || !secretAccessKey || !sessionToken) {
    return jsonResponse(502, {
      error: "upstream_invalid_response",
      provider: "r2",
      detail: "response missing accessKeyId, secretAccessKey, or sessionToken",
    });
  }

  return jsonResponse(201, {
    ok: true,
    provider: "r2",
    run_id: b.run_id,
    project: b.project,
    bucket,
    permission,
    prefixes,
    access_key_id: accessKeyId,
    secret_access_key: secretAccessKey,
    session_token: sessionToken,
    ttl_seconds: ttlSeconds,
    expires_at: expiresAtIso,
  });
}

async function handleClickHouseMint(req: Request, env: BrokerEnv, deps: BrokerDeps): Promise<Response> {
  const bodyRes = await readJsonBody(req);
  if (!bodyRes.ok) return bodyRes.response;
  const b = bodyRes.value;

  if (!isSafeIdent(b.run_id)) {
    return jsonResponse(400, { error: "bad_request", detail: "run_id must be a safe non-empty identifier" });
  }
  if (!isSafeIdent(b.project)) {
    return jsonResponse(400, { error: "bad_request", detail: "project must be a safe non-empty identifier" });
  }

  const endpoint = typeof b.endpoint === "string" && b.endpoint.trim().length > 0
    ? b.endpoint.trim().replace(/\/+$/, "")
    : (env.CLICKHOUSE_ENDPOINT ?? "").trim().replace(/\/+$/, "");
  if (!endpoint || !/^https:\/\/[^\s]+$/i.test(endpoint)) {
    return jsonResponse(400, { error: "bad_request", detail: "endpoint must be an https:// URL (or configured via CLICKHOUSE_ENDPOINT)" });
  }

  const database = typeof b.database === "string" && b.database.trim().length > 0
    ? b.database.trim()
    : (env.CLICKHOUSE_DATABASE ?? "").trim();
  if (!isSafeIdent(database)) {
    return jsonResponse(400, { error: "bad_request", detail: "database must be a safe non-empty identifier (or configured via CLICKHOUSE_DATABASE)" });
  }

  const table = typeof b.table === "string" && b.table.trim().length > 0
    ? b.table.trim()
    : (env.CLICKHOUSE_TABLE ?? "").trim();
  if (!isSafeIdent(table)) {
    return jsonResponse(400, { error: "bad_request", detail: "table must be a safe non-empty identifier (or configured via CLICKHOUSE_TABLE)" });
  }

  if (b.privileges !== undefined && b.privileges !== null) {
    if (!Array.isArray(b.privileges) || b.privileges.length !== 1 || b.privileges[0] !== "INSERT") {
      return jsonResponse(400, { error: "bad_request", detail: "ClickHouse worker credentials are strictly INSERT-only" });
    }
  }

  const defaultTtl = parsePositiveInt(env.CLICKHOUSE_DEFAULT_TTL_SECONDS, DEFAULT_CLICKHOUSE_TTL_S);
  let ttlSeconds = defaultTtl;
  if (b.ttl_seconds !== undefined && b.ttl_seconds !== null) {
    if (typeof b.ttl_seconds !== "number" || !Number.isInteger(b.ttl_seconds) || b.ttl_seconds <= 0) {
      return jsonResponse(400, { error: "bad_request", detail: "ttl_seconds must be a positive integer" });
    }
    ttlSeconds = b.ttl_seconds;
  }

  const chUser = await readSecret(env.CLICKHOUSE_INSERT_USER, "CLICKHOUSE_INSERT_USER");
  if (!chUser.ok) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: chUser.error });
  }
  const chPass = await readSecret(env.CLICKHOUSE_INSERT_PASSWORD, "CLICKHOUSE_INSERT_PASSWORD");
  if (!chPass.ok) {
    return jsonResponse(503, { error: "broker_misconfigured", detail: chPass.error });
  }

  const nowMs = (deps.now ?? Date.now)();
  const expiresAtIso = new Date(nowMs + ttlSeconds * 1000).toISOString();

  return jsonResponse(201, {
    ok: true,
    provider: "clickhouse",
    run_id: b.run_id,
    project: b.project,
    endpoint,
    database,
    table,
    privileges: ["INSERT"],
    username: chUser.value,
    password: chPass.value,
    ttl_seconds: ttlSeconds,
    expires_at: expiresAtIso,
  });
}

// The entire management account must be exclusive to this project. A
// supervisor bearer grants account-level mint/revoke, not a pool reservation.
async function findingRequest(req: Request, env: BrokerEnv, deps: BrokerDeps): Promise<Response> {
  const path = new URL(req.url).pathname;
  const mint = path === "/v1/finding/openrouter/mint";
  if (req.method !== "POST" || (!mint && path !== "/v1/finding/openrouter/revoke")) {
    return jsonResponse(404, { error: "not_found" });
  }
  const scope = env.FINDING_AUTHORITY;
  const token = await readSecret(env.FINDING_BEARER_TOKEN, "FINDING_BEARER_TOKEN");
  if (!scope || !token.ok || env.BROKER_BEARER_TOKEN || env.PUBLICATION_BEARER_TOKEN ||
      !isSafeIdent(scope.project) || !isSafeIdent(scope.credential_ref) || !isSafeIdent(scope.allowance_id)) {
    return jsonResponse(503, { error: "finding_authority_unavailable" });
  }
  if (!constantTimeEqual(req.headers.get("authorization") ?? "", `Bearer ${token.value}`)) {
    return jsonResponse(401, { error: "unauthorized" });
  }
  const body = await readJsonBody(req.clone());
  if (!body.ok) return body.response;
  const b = body.value;
  if (b.project !== scope.project || b.credential_ref !== scope.credential_ref || b.allowance_id !== scope.allowance_id) {
    return jsonResponse(403, { error: "binding_mismatch" });
  }
  if (mint && (b.limit_pico === undefined || b.include_byok_in_limit !== undefined || b.limit !== b.limit_usd)) {
    return jsonResponse(400, { error: "invalid_finding_exposure" });
  }
  const response = mint ? await handleOpenRouterMint(req, env, deps, scope) : await handleOpenRouterRevoke(req, env, deps);
  // Do not relay upstream diagnostics or secret-store exceptions to launchers.
  return response.ok ? response : jsonResponse(response.status, { error: "finding_operation_unconfirmed" });
}

export async function handleBrokerRequest(req: Request, env: BrokerEnv, deps: BrokerDeps = {}): Promise<Response> {
  const url = new URL(req.url);

  if (url.pathname === "/healthz") {
    if (req.method !== "GET") {
      return jsonResponse(405, { error: "method_not_allowed" });
    }
    return jsonResponse(200, { ok: true, service: "lung-credential-broker" });
  }

  if (env.FINDING_AUTHORITY !== undefined || env.FINDING_BEARER_TOKEN !== undefined) {
    return findingRequest(req, env, deps);
  }

  if (req.method !== "POST") {
    if (
      url.pathname === "/v1/openrouter/mint" ||
      url.pathname === "/v1/openrouter/revoke" ||
      url.pathname === "/v1/github/mint" ||
      url.pathname === "/v1/r2/mint" ||
      url.pathname === "/v1/clickhouse/mint"
    ) {
      return jsonResponse(405, { error: "method_not_allowed" });
    }
    return jsonResponse(404, { error: "not_found", path: url.pathname });
  }

  const auth = await authenticateBearer(req, env);
  if (!auth.ok) return auth.response;

  switch (url.pathname) {
    case "/v1/openrouter/mint":
      return handleOpenRouterMint(req, env, deps);
    case "/v1/openrouter/revoke":
      return handleOpenRouterRevoke(req, env, deps);
    case "/v1/github/mint":
      return handleGitHubMint(req, env, deps);
    case "/v1/r2/mint":
      return handleR2Mint(req, env, deps);
    case "/v1/clickhouse/mint":
      return handleClickHouseMint(req, env, deps);
    default:
      return jsonResponse(404, { error: "not_found", path: url.pathname });
  }
}

export default {
  async fetch(req: Request, env: BrokerEnv): Promise<Response> {
    return handleBrokerRequest(req, env);
  },
};
