import { mintLiveKitToken } from './livekit-token.ts';
import {
	chatImages,
	generateChatTitle,
	runChatTurn,
	type BlackboardKind,
	type ChatRuntimeEvent,
	type PresenceMode,
	type PresenceStatus
} from './chat-runtime.ts';
/**
 * Shared edge/cloud gateway handler for `@lung/ui/server`.
 *
 * Mounts all `/v1/auth/me`, `/v1/views/<view>`, `/v1/views/worker-tail.v1/stream`,
 * and `/v1/commands/<cmd>` routes over Supabase PostgREST RPCs (`0018_edge_gateway_rpcs`)
 * and ClickHouse Cloud telemetry. Zero project/host/org hardcoding: every tenant name,
 * Supabase endpoint, and ClickHouse endpoint is supplied by the caller as typed config.
 */

export interface EdgeGatewayConfig {
	/** Tenant slug returned in view envelopes (e.g. "default", "acme"). */
	tenant: string;
	/** Supabase project URL (https://<ref>.supabase.co). */
	supabaseUrl: string;
	/** Supabase anon/publishable key (used for `/auth/v1/user` JWT verification & OAuth UI). */
	supabaseAnonKey: string;
	/** Supabase service/secret key (used for PostgREST RPC execution). */
	supabaseSecretKey: string;
	/** Optional ClickHouse HTTP endpoint for live worker-tail SSE streaming. */
	clickhouseUrl?: string;
	/** Optional ClickHouse read user (default: "lung_read"). */
	clickhouseReadUser?: string;
	/** Optional ClickHouse read password. */
	clickhouseReadPassword?: string;
	/** Optional ClickHouse database (default: "lung_telemetry"). */
	clickhouseDatabase?: string;
	/** Optional ClickHouse table (default: "telemetry_events"). */
	clickhouseTable?: string;
	/** Optional worker host label shown while waiting for ClickHouse events. */
	defaultWorkerHost?: string;
	/** Optional private R2 bucket binding for operator/ask attachments (content-addressed under attachments/). */
	attachmentsBucket?: {
		put(key: string, value: ArrayBuffer | ReadableStream | string, opts?: Record<string, unknown>): Promise<unknown>;
		get(key: string): Promise<{ body: ReadableStream; size: number; httpMetadata?: { contentType?: string } } | null>;
		delete?(key: string): Promise<unknown>;
	};
	/** Optional upstream Lung gateway URL for forwarding `/v1/commands/*` (e.g. cancel, retry, steer, resubmit, submit, hold, approve_confirmation). */
	gatewayUrl?: string;
	/** Optional bearer token for authenticating to `gatewayUrl`. */
	gatewayToken?: string;
	/** Optional registered read-only domain view providers (`domain.<ns>.<name>.v<N>` -> provider URL). */
	domainViewProviders?: Record<string, string>;
	/** Optional self-hosted LiveKit WebRTC server URL (e.g. wss://lk.example.com or ws://127.0.0.1:7880). */
	livekitUrl?: string;
	/** LiveKit API key for minting short-lived room tokens. */
	livekitApiKey?: string;
	/** LiveKit API secret for HS256 signing of room tokens. */
	livekitApiSecret?: string;
	/** Internal per-request voice actor email resolved from X-Lung-Voice-Email when Bearer === livekitApiSecret. */
	voiceActorEmail?: string;
	/** Optional credential broker URL for minting short-lived OpenRouter keys in cloud Steward Chat. */
	brokerUrl?: string;
	/** Optional bearer token for authenticating to `brokerUrl`. */
	brokerBearerToken?: string;
	/** Optional direct OpenRouter API key (LAN fallback when `brokerUrl` is not set). */
	openrouterApiKey?: string;
	/** Optional custom fetch implementation (defaults to globalThis.fetch). */
	fetch?: typeof globalThis.fetch;
	/**
	 * Optional injected DB RPC port (decision 0086).
	 * When supplied (e.g. LAN `psql` transport), all `public.<rpcName>(payload)` calls execute
	 * through this port instead of Supabase PostgREST HTTP — unifying LAN and Cloud onto one gateway.
	 */
	rpc?: (
		rpcName: string,
		payload: Record<string, unknown>
	) => Promise<{ ok: true; data: unknown } | { ok: false; status: number; detail: string }>;
	/**
	 * Optional injected authentication port (decision 0086).
	 * When supplied (e.g. LAN local/tailnet identity), resolves `AuthMePayload` directly
	 * instead of verifying a Supabase OAuth JWT.
	 */
	authenticate?: (authHeader: string | null) => Promise<AuthMePayload>;
}

export interface VerifiedUser {
	sub: string;
	email: string;
}

export interface AuthMePayload {
	auth_required: boolean;
	approved: boolean;
	supabase_url: string | null;
	supabase_anon_key: string | null;
	principal: Record<string, unknown> | null;
}

const SAFE_ID_RE = /^[A-Za-z0-9._:/-]{1,160}$/;
const SAFE_PROJECT_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/;
const E164_RE = /^\+[1-9][0-9]{6,14}$/;
const VOICE_PIN_RE = /^[0-9]{4,12}$/;
const DOMAIN_VIEW_NAME_RE = /^domain\.([a-z0-9][a-z0-9_-]{0,62})\.([a-z0-9][a-z0-9_-]{0,62})\.v([1-9][0-9]*)$/;

const INITIATIVE_UPSERT_STATUSES = new Set(['proposed', 'active', 'paused', 'completed', 'abandoned']);
const INITIATIVE_ALL_STATUSES = new Set([
	'proposed',
	'active',
	'waiting_decision',
	'blocked',
	'paused',
	'completed',
	'abandoned'
]);
const KR_COMPARATORS = new Set(['<=', '>=', '==']);
const PRINCIPAL_KINDS = new Set(['human', 'agent', 'service']);
const PRINCIPAL_STATUSES = new Set(['invited', 'active', 'suspended', 'revoked']);
const SCOPED_ROLES = new Set(['viewer', 'operator', 'admin', 'owner']);
const CHANNEL_KINDS = new Set(['telegram', 'slack', 'sms', 'email', 'phone', 'webrtc']);
const JSON_HEADERS = {
	'content-type': 'application/json; charset=utf-8',
	'cache-control': 'no-store'
};

function jsonResp(status: number, body: unknown): Response {
	return new Response(JSON.stringify(body), { status, headers: JSON_HEADERS });
}

function envelope(view: string, tenant: string, data: unknown): Record<string, unknown> {
	return {
		view,
		tenant,
		project: null,
		as_of_ms: Date.now(),
		freshness: 'live',
		data
	};
}

/** Canonical scope_id === project_id resolution for project-scoped payloads/queries (I-22). */
function resolveCanonicalScopeOrProjectId(
	...candidates: Array<unknown>
): string | null {
	for (const raw of candidates) {
		if (typeof raw === 'string') {
			const trimmed = raw.trim();
			if (trimmed) return trimmed;
		}
	}
	return null;
}

/** Authz.scope_bounded: custom authenticators supply effective read scopes
 * (including inherited ones). DB principals use the scope graph, not role rank. */
async function domainReadAllowed(cfg: EdgeGatewayConfig, principal: Record<string, unknown>, project: string): Promise<boolean> {
	if (principal.status !== undefined && principal.status !== 'active') return false;
	if (cfg.authenticate) {
		return Array.isArray(principal.memberships) && principal.memberships.some((m) =>
			m && typeof m === 'object' && ['viewer', 'member', 'operator', 'admin', 'owner'].includes(m.role) &&
			(m.scope_slug === project || m.scope_id === project || m.project_id === project)
		);
	}
	if (typeof principal.principal_id !== 'string') return false;
	const result = await callRpc(cfg, 'lung_gateway_project_read', {
		p_principal_id: principal.principal_id, p_project: project
	});
	return result.ok && result.data === true;
}

/** Send exactly the checked scope, never a second copy from the request or provider URL. */
export function bindDomainQuery(target: URL, request: URL, tenant: string, project: string | null): void {
	for (const [key, value] of request.searchParams) {
		if (key !== 'refresh' && key !== 'token' && key !== 'tenant' && key !== 'project') {
			target.searchParams.append(key, value);
		}
	}
	target.searchParams.set('tenant', tenant);
	if (project !== null) target.searchParams.set('project', project);
}

/** Verify a Supabase Auth JWT by calling Supabase Auth `/auth/v1/user` (fails closed). */
export async function verifySupabaseBearer(
	cfg: EdgeGatewayConfig,
	authHeader: string | null
): Promise<VerifiedUser | null> {
	if (!authHeader || !authHeader.startsWith('Bearer ')) return null;
	const token = authHeader.slice(7).trim();
	if (!token) return null;
	const fx = cfg.fetch ?? globalThis.fetch;
	const baseUrl = cfg.supabaseUrl.trim().replace(/\/+$/, '');
	const res = await fx(`${baseUrl}/auth/v1/user`, {
		headers: {
			apikey: cfg.supabaseAnonKey || cfg.supabaseSecretKey,
			authorization: `Bearer ${token}`
		}
	});
	if (!res.ok) return null;
	const data = (await res.json().catch(() => null)) as Record<string, unknown> | null;
	if (!data) return null;
	const sub = typeof data.id === 'string' ? data.id : '';
	const email = typeof data.email === 'string' ? data.email.trim().toLowerCase() : '';
	if (!sub || !email) return null;
	return { sub, email };
}

/** Resolve the authenticated user against `lung.principals` (approved-only, fail-closed). */
export async function resolveAuthMe(
	cfg: EdgeGatewayConfig,
	authHeader: string | null
): Promise<AuthMePayload> {
	if (cfg.authenticate) return cfg.authenticate(authHeader);
	const baseUrl = cfg.supabaseUrl.trim().replace(/\/+$/, '');
	const token = authHeader?.startsWith('Bearer ') ? authHeader.slice(7).trim() : '';
	// Trusted voice-channel service auth: when the self-hosted LiveKit voice adapter authenticates
	// with the shared LIVEKIT_API_SECRET and passes the caller's verified email header
	// (originally minted into the LiveKit participant metadata by /v1/voice/token), resolve that
	// principal cleanly via lung_gateway_auth_me so voice turns run through the ONE shared gateway.
	if (cfg.livekitApiSecret && token && token === cfg.livekitApiSecret) {
		const voiceEmail = cfg.voiceActorEmail?.trim().toLowerCase() || '';
		if (voiceEmail) {
			const r = await callRpc(cfg, 'lung_gateway_auth_me', { p_email: voiceEmail, p_sub: null });
			if (r.ok && r.data && typeof r.data === 'object') {
				const d = r.data as Record<string, unknown>;
				return {
					auth_required: true,
					approved: Boolean(d.approved),
					supabase_url: baseUrl,
					supabase_anon_key: cfg.supabaseAnonKey || null,
					principal: (d.principal as Record<string, unknown> | null) ?? null
				};
			}
		}
	}
	const user = await verifySupabaseBearer(cfg, authHeader);
	if (!user) {
		return {
			auth_required: true,
			approved: false,
			supabase_url: baseUrl,
			supabase_anon_key: cfg.supabaseAnonKey || null,
			principal: null
		};
	}
	const fx = cfg.fetch ?? globalThis.fetch;
	const rpcRes = await fx(`${baseUrl}/rest/v1/rpc/lung_gateway_auth_me`, {
		method: 'POST',
		headers: {
			apikey: cfg.supabaseSecretKey,
			authorization: `Bearer ${cfg.supabaseSecretKey}`,
			'content-type': 'application/json'
		},
		body: JSON.stringify({ p_sub: user.sub, p_email: user.email })
	});
	if (!rpcRes.ok) {
		return {
			auth_required: true,
			approved: false,
			supabase_url: baseUrl,
			supabase_anon_key: cfg.supabaseAnonKey || null,
			principal: null
		};
	}
	const row = (await rpcRes.json().catch(() => null)) as {
		approved?: boolean;
		principal?: Record<string, unknown> | null;
	} | null;
	return {
		auth_required: true,
		approved: Boolean(row?.approved),
		supabase_url: baseUrl,
		supabase_anon_key: cfg.supabaseAnonKey || null,
		principal: row?.principal ?? null
	};
}

function parseIdempotencyKey(
	body: Record<string, unknown>
): { ok: true; key: string | null } | { ok: false; detail: string } {
	if (body.idempotency_key === undefined || body.idempotency_key === null) {
		return { ok: true, key: null };
	}
	if (typeof body.idempotency_key !== 'string' || !body.idempotency_key.trim()) {
		return { ok: false, detail: 'idempotency_key must be a non-empty string' };
	}
	return { ok: true, key: body.idempotency_key.trim() };
}

function parseOptionalStr(
	val: unknown,
	field: string
): { ok: true; value: string | undefined } | { ok: false; detail: string } {
	if (val === undefined || val === null) return { ok: true, value: undefined };
	if (typeof val !== 'string' || !val.trim() || val.includes('\0')) {
		return { ok: false, detail: `${field} must be a non-empty string` };
	}
	return { ok: true, value: val.trim() };
}

function parseOptionalStrArray(
	val: unknown,
	field: string
): { ok: true; value: string[] | undefined } | { ok: false; detail: string } {
	if (val === undefined || val === null) return { ok: true, value: undefined };
	if (!Array.isArray(val) || !val.every((x) => typeof x === 'string' && x.trim().length > 0 && !x.includes('\0'))) {
		return { ok: false, detail: `${field} must be an array of non-empty strings` };
	}
	return { ok: true, value: val.map((x) => (x as string).trim()) };
}

const FORWARDED_COMMANDS = new Set([
	'cancel',
	'retry',
	'steer',
	'resubmit',
	'submit',
	'hold',
	'approve_confirmation'
]);

function validateForwardedCommand(
	cmd: string,
	body: Record<string, unknown>,
	idempotencyKey: string | null
): { ok: true; payload: Record<string, unknown> } | { ok: false; detail: string } {
	const payload: Record<string, unknown> = {};
	if (idempotencyKey !== null) payload.idempotency_key = idempotencyKey;

	if (cmd === 'cancel' || cmd === 'retry') {
		const rawId = body.id !== undefined ? body.id : body.item_id;
		if (typeof rawId !== 'string' || !rawId.trim()) {
			return { ok: false, detail: 'id must be a non-empty string' };
		}
		payload.id = rawId.trim();
		const q = parseOptionalStr(body.queue, 'queue');
		if (!q.ok) return q;
		payload.queue = q.value ?? 'pool';
		if (cmd === 'cancel') {
			const tok = parseOptionalStr(body.confirmation_token, 'confirmation_token');
			if (!tok.ok) return tok;
			if (tok.value !== undefined) payload.confirmation_token = tok.value;
		}
		return { ok: true, payload };
	}

	if (cmd === 'steer') {
		const rawId = body.id !== undefined ? body.id : body.item_id;
		if (typeof rawId !== 'string' || !rawId.trim()) {
			return { ok: false, detail: 'id must be a non-empty string' };
		}
		if (typeof body.text !== 'string' || !body.text.trim() || body.text.includes('\0')) {
			return { ok: false, detail: 'text must be a non-empty string' };
		}
		const q = parseOptionalStr(body.queue, 'queue');
		if (!q.ok) return q;
		payload.id = rawId.trim();
		payload.text = body.text.trim();
		payload.queue = q.value ?? 'pool';
		return { ok: true, payload };
	}

	if (cmd === 'resubmit') {
		const rawId = body.id !== undefined ? body.id : body.item_id;
		if (typeof rawId !== 'string' || !rawId.trim()) {
			return { ok: false, detail: 'id must be a non-empty string' };
		}
		const q = parseOptionalStr(body.queue, 'queue');
		if (!q.ok) return q;
		const to = parseOptionalStr(body.to, 'to');
		if (!to.ok) return to;
		const profile = parseOptionalStr(body.profile, 'profile');
		if (!profile.ok) return profile;
		if (to.value && profile.value) {
			return { ok: false, detail: 'profile and to cannot both be set' };
		}
		const intent = parseOptionalStr(body.intent, 'intent');
		if (!intent.ok) return intent;
		const doneWhen = parseOptionalStr(body.done_when, 'done_when');
		if (!doneWhen.ok) return doneWhen;
		const files = parseOptionalStrArray(body.files, 'files');
		if (!files.ok) return files;
		const tok = parseOptionalStr(body.confirmation_token, 'confirmation_token');
		if (!tok.ok) return tok;

		payload.id = rawId.trim();
		payload.queue = q.value ?? 'pool';
		if (to.value !== undefined) payload.to = to.value;
		if (profile.value !== undefined) payload.profile = profile.value;
		if (intent.value !== undefined) payload.intent = intent.value;
		if (doneWhen.value !== undefined) payload.done_when = doneWhen.value;
		if (files.value !== undefined) payload.files = files.value;
		if (tok.value !== undefined) payload.confirmation_token = tok.value;
		return { ok: true, payload };
	}

	if (cmd === 'submit') {
		if (typeof body.project !== 'string' || !body.project.trim() || body.project.includes('\0')) {
			return { ok: false, detail: 'project must be a non-empty string' };
		}
		if (typeof body.intent !== 'string' || !body.intent.trim() || body.intent.includes('\0')) {
			return { ok: false, detail: 'intent must be a non-empty string' };
		}
		if (typeof body.done_when !== 'string' || !body.done_when.trim() || body.done_when.includes('\0')) {
			return { ok: false, detail: 'done_when must be a non-empty string' };
		}
		const q = parseOptionalStr(body.queue, 'queue');
		if (!q.ok) return q;
		const to = parseOptionalStr(body.to, 'to');
		if (!to.ok) return to;
		const profile = parseOptionalStr(body.profile, 'profile');
		if (!profile.ok) return profile;
		if (to.value && profile.value) {
			return { ok: false, detail: 'profile and to cannot both be set' };
		}
		const replyTo = parseOptionalStr(body.reply_to, 'reply_to');
		if (!replyTo.ok) return replyTo;
		const about = parseOptionalStr(body.about, 'about');
		if (!about.ok) return about;
		const thread = parseOptionalStr(body.thread, 'thread');
		if (!thread.ok) return thread;
		const files = parseOptionalStrArray(body.files, 'files');
		if (!files.ok) return files;
		const keys = parseOptionalStrArray(body.keys, 'keys');
		if (!keys.ok) return keys;
		const dependsOn = parseOptionalStrArray(body.depends_on, 'depends_on');
		if (!dependsOn.ok) return dependsOn;
		const tok = parseOptionalStr(body.confirmation_token, 'confirmation_token');
		if (!tok.ok) return tok;
		if (body.priority !== undefined && body.priority !== null && (typeof body.priority !== 'number' || !Number.isFinite(body.priority))) {
			return { ok: false, detail: 'priority must be a finite number' };
		}

		payload.project = body.project.trim();
		payload.intent = body.intent.trim();
		payload.done_when = body.done_when.trim();
		payload.queue = q.value ?? 'pool';
		if (to.value !== undefined) payload.to = to.value;
		if (profile.value !== undefined) payload.profile = profile.value;
		if (replyTo.value !== undefined) payload.reply_to = replyTo.value;
		if (about.value !== undefined) payload.about = about.value;
		if (thread.value !== undefined) payload.thread = thread.value;
		if (files.value !== undefined) payload.files = files.value;
		if (keys.value !== undefined) payload.keys = keys.value;
		if (dependsOn.value !== undefined) payload.depends_on = dependsOn.value;
		if (typeof body.priority === 'number') payload.priority = body.priority;
		if (tok.value !== undefined) payload.confirmation_token = tok.value;
		return { ok: true, payload };
	}

	if (cmd === 'hold') {
		const scope = typeof body.scope === 'string' ? body.scope.trim() : '';
		if (scope !== 'fleet' && scope !== 'project' && scope !== 'item' && scope !== 'away') {
			return { ok: false, detail: 'scope must be fleet, project, item, or away' };
		}
		if (typeof body.target_id !== 'string' || !body.target_id.trim()) {
			return { ok: false, detail: 'target_id must be a non-empty string' };
		}
		if (typeof body.active !== 'boolean') {
			return { ok: false, detail: 'active must be a boolean' };
		}
		if (typeof body.reason !== 'string' || !body.reason.trim() || body.reason.includes('\0')) {
			return { ok: false, detail: 'reason must be a non-empty string' };
		}
		if (
			body.ttl_seconds !== undefined &&
			body.ttl_seconds !== null &&
			(typeof body.ttl_seconds !== 'number' || !Number.isInteger(body.ttl_seconds) || body.ttl_seconds <= 0)
		) {
			return { ok: false, detail: 'ttl_seconds must be a positive integer' };
		}
		const tok = parseOptionalStr(body.confirmation_token, 'confirmation_token');
		if (!tok.ok) return tok;

		payload.scope = scope;
		payload.target_id = body.target_id.trim();
		payload.active = body.active;
		payload.reason = body.reason.trim();
		if (typeof body.ttl_seconds === 'number') payload.ttl_seconds = body.ttl_seconds;
		if (tok.value !== undefined) payload.confirmation_token = tok.value;
		return { ok: true, payload };
	}

	if (cmd === 'approve_confirmation') {
		if (typeof body.confirmation_id !== 'string' || !body.confirmation_id.trim()) {
			return { ok: false, detail: 'confirmation_id must be a non-empty string' };
		}
		if (typeof body.nonce !== 'string' || !body.nonce.trim()) {
			return { ok: false, detail: 'nonce must be a non-empty string' };
		}
		if (typeof body.approved !== 'boolean') {
			return { ok: false, detail: 'approved must be a boolean' };
		}
		payload.confirmation_id = body.confirmation_id.trim();
		payload.nonce = body.nonce.trim();
		payload.approved = body.approved;
		return { ok: true, payload };
	}

	return { ok: false, detail: `unsupported command: ${cmd}` };
}

async function forwardCommand(
	cfg: EdgeGatewayConfig,
	actorEmail: string,
	cmd: string,
	payload: Record<string, unknown>,
	idempotencyKey: string | null
): Promise<Response> {
	const fx = cfg.fetch ?? globalThis.fetch;
	const gwUrl = (cfg.gatewayUrl ?? '').trim().replace(/\/+$/, '');
	if (gwUrl) {
		const headers: Record<string, string> = {
			'content-type': 'application/json',
			accept: 'application/json',
			'x-lung-actor-email': actorEmail
		};
		if (cfg.gatewayToken && cfg.gatewayToken.trim()) {
			headers.authorization = `Bearer ${cfg.gatewayToken.trim()}`;
		}
		let res: Response;
		try {
			res = await fx(`${gwUrl}/v1/commands/${cmd}`, {
				method: 'POST',
				headers,
				body: JSON.stringify(payload)
			});
		} catch (err) {
			return jsonResp(503, {
				error: `${cmd}_upstream_unreachable`,
				detail: err instanceof Error ? err.message : 'upstream gateway unreachable'
			});
		}
		const data = await res.json().catch(() => null);
		if (data === null) {
			return jsonResp(502, { error: `${cmd}_bad_gateway`, detail: 'upstream returned non-JSON response' });
		}
		if (
			idempotencyKey !== null &&
			res.ok &&
			typeof data === 'object' &&
			!Array.isArray(data) &&
			(data as Record<string, unknown>).idempotency_key === undefined
		) {
			return jsonResp(res.status, { ...(data as Record<string, unknown>), idempotency_key: idempotencyKey });
		}
		return jsonResp(res.status, data);
	}

	if (cfg.rpc) {
		const r = await cfg.rpc('lung_gateway_command', {
			p_actor_email: actorEmail,
			p_command: cmd,
			p_payload: payload,
			p_idempotency_key: idempotencyKey
		});
		if (!r.ok) return jsonResp(r.status, { error: 'command_failed', detail: r.detail });
		return jsonResp(200, r.data);
	}
	const baseUrl = cfg.supabaseUrl.trim().replace(/\/+$/, '');
	const res = await fx(`${baseUrl}/rest/v1/rpc/lung_gateway_command`, {
		method: 'POST',
		headers: {
			apikey: cfg.supabaseSecretKey,
			authorization: `Bearer ${cfg.supabaseSecretKey}`,
			'content-type': 'application/json'
		},
		body: JSON.stringify({
			p_actor_email: actorEmail,
			p_command: cmd,
			p_payload: payload,
			p_idempotency_key: idempotencyKey
		})
	});
	if (!res.ok) {
		const txt = await res.text().catch(() => '');
		let parsed: unknown = null;
		try {
			parsed = JSON.parse(txt);
		} catch {
			parsed = null;
		}
		const status = res.status === 400 || res.status === 403 || res.status === 409 ? res.status : 503;
		if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
			const pObj = parsed as Record<string, unknown>;
			if (pObj.code === 'PGRST202') {
				return jsonResp(503, { error: `${cmd}_failed`, detail: txt });
			}
			if (status === 409) return jsonResp(409, pObj);
		}
		return jsonResp(status, { error: `${cmd}_failed`, detail: txt });
	}
	const data = await res.json().catch(() => null);
	if (data && typeof data === 'object' && !Array.isArray(data)) {
		const obj = data as Record<string, unknown>;
		if (obj.status === 'confirmation_required') {
			return jsonResp(409, obj);
		}
		if (idempotencyKey !== null && obj.idempotency_key === undefined) {
			return jsonResp(200, { ...obj, idempotency_key: idempotencyKey });
		}
	}
	return jsonResp(200, data);
}

async function callRpc(
	cfg: EdgeGatewayConfig,
	rpcName: string,
	payload: Record<string, unknown>
): Promise<{ ok: true; data: unknown } | { ok: false; status: number; detail: string }> {
	if (cfg.rpc) return cfg.rpc(rpcName, payload);
	const fx = cfg.fetch ?? globalThis.fetch;
	const baseUrl = cfg.supabaseUrl.trim().replace(/\/+$/, '');
	const res = await fx(`${baseUrl}/rest/v1/rpc/${rpcName}`, {
		method: 'POST',
		headers: {
			apikey: cfg.supabaseSecretKey,
			authorization: `Bearer ${cfg.supabaseSecretKey}`,
			'content-type': 'application/json'
		},
		body: JSON.stringify(payload)
	});
	if (!res.ok) {
		const txt = await res.text().catch(() => '');
		return { ok: false, status: res.status === 400 || res.status === 403 ? res.status : 503, detail: txt };
	}
	const data = await res.json().catch(() => null);
	return { ok: true, data };
}

function handleWorkerTailStream(
	request: Request,
	url: URL,
	cfg: EdgeGatewayConfig
): Response {
	const itemId = (url.searchParams.get('id') ?? '').trim();
	if (!itemId || !SAFE_ID_RE.test(itemId)) {
		return jsonResp(400, { error: 'bad_request', detail: 'valid id required' });
	}
	const chUrl = (cfg.clickhouseUrl ?? '').trim().replace(/\/+$/, '');
	const chUser = (cfg.clickhouseReadUser ?? 'lung_read').trim();
	const chPw = (cfg.clickhouseReadPassword ?? '').trim();
	if (!chUrl || !chPw) {
		return jsonResp(503, { error: 'clickhouse_unconfigured' });
	}
	const chDb = (cfg.clickhouseDatabase ?? 'lung_telemetry').trim();
	const chTable = (cfg.clickhouseTable ?? 'telemetry_events').trim();
	const workerHost = (cfg.defaultWorkerHost ?? 'worker').trim();
	const fx = cfg.fetch ?? globalThis.fetch;
	const auth = `Basic ${btoa(`${chUser}:${chPw}`)}`;
	const escapedId = itemId.replaceAll("'", "''");
	const encoder = new TextEncoder();

	const stream = new ReadableStream<Uint8Array>({
		async start(controller) {
			let lastSeq = Number(url.searchParams.get('after_seq') ?? '0') || 0;
			let sentAny = false;
			let closed = false;
			let promptTokens = 0;
			let cachedTokens = 0;
			let outputTokens = 0;
			let costPico = 0n;

			const send = (ev: string, data: unknown) => {
				if (closed) return;
				controller.enqueue(encoder.encode(`event: ${ev}\ndata: ${JSON.stringify(data)}\n\n`));
			};

			send('waiting', {
				host: workerHost,
				detail: 'Connected to ClickHouse telemetry; waiting for worker events…'
			});

			for (let poll = 0; poll < 24 && !closed; poll++) {
				if (request.signal.aborted) break;
				try {
					const query =
						`SELECT seq, at, kind, name, model, summary, text, outcome, sha, prompt_tokens, cached_tokens, output_tokens, toString(cost_pico) AS cost_pico ` +
						`FROM ${chDb}.${chTable} ` +
						`WHERE (item = '${escapedId}' OR run = '${escapedId}') AND seq > ${lastSeq} ` +
						`ORDER BY seq ASC LIMIT 100 FORMAT JSONEachRow`;
					const res = await fx(`${chUrl}/?query=${encodeURIComponent(query)}`, {
						headers: { authorization: auth }
					});
					if (res.ok) {
						const raw = (await res.text()).trim();
						if (raw) {
							for (const line of raw.split('\n')) {
								if (!line.trim()) continue;
								let row: Record<string, unknown>;
								try {
									row = JSON.parse(line) as Record<string, unknown>;
								} catch {
									continue;
								}
								const seq = Number(row.seq ?? 0);
								if (seq <= lastSeq) continue;
								lastSeq = seq;
								const kind = String(row.kind ?? '');
								const summary = String(row.summary ?? '');
								const text = String(row.text ?? '');

								if (summary === 'chat-event' && text) {
									let evObj: Record<string, unknown>;
									try {
										evObj = JSON.parse(text) as Record<string, unknown>;
									} catch {
										continue;
									}
									if (!sentAny) {
										sentAny = true;
										send('live', { host: workerHost });
									}
									const evKind = String(evObj.kind ?? '');
									if (evKind === 'usage') {
										const pt = Number(evObj.promptTokens ?? 0) || 0;
										const ct = Number(evObj.cachedTokens ?? 0) || 0;
										const ot = Number(evObj.outputTokens ?? 0) || 0;
										const sp = typeof evObj.spentPico === 'string' && /^\d+$/.test(evObj.spentPico) ? BigInt(evObj.spentPico) : 0n;
										promptTokens += pt;
										cachedTokens += ct;
										outputTokens += ot;
										costPico += sp;
										send('spend', {
											prompt_tokens: promptTokens,
											cached_tokens: cachedTokens,
											output_tokens: outputTokens,
											spent_pico: costPico > 0n ? costPico.toString() : null
										});
									}
									send('event', { ...evObj, seq });
								} else if (kind === 'modelCall') {
									const pt = Number(row.prompt_tokens ?? 0) || 0;
									const ct = Number(row.cached_tokens ?? 0) || 0;
									const ot = Number(row.output_tokens ?? 0) || 0;
									const sp = typeof row.cost_pico === 'string' && /^\d+$/.test(row.cost_pico) ? BigInt(row.cost_pico) : 0n;
									promptTokens += pt;
									cachedTokens += ct;
									outputTokens += ot;
									costPico += sp;
									send('spend', {
										prompt_tokens: promptTokens,
										cached_tokens: cachedTokens,
										output_tokens: outputTokens,
										spent_pico: costPico > 0n ? costPico.toString() : null
									});
								} else if (kind === 'finished' || kind === 'landed' || kind === 'blocked') {
									send('finished', {
										outcome: String(row.outcome || kind),
										sha: row.sha ? String(row.sha) : null
									});
									closed = true;
									break;
								}
							}
						}
					}
				} catch {
					// transient ClickHouse poll error; retry next tick
				}
				if (!closed) {
					await new Promise((r) => setTimeout(r, 2000));
				}
			}
			if (!closed) {
				closed = true;
				controller.close();
			} else {
				try {
					controller.close();
				} catch {
					// already closed
				}
			}
		}
	});

	return new Response(stream, {
		status: 200,
		headers: {
			'content-type': 'text/event-stream; charset=utf-8',
			'cache-control': 'no-cache, no-transform',
			connection: 'keep-alive'
		}
	});
}

/**
 * Unified `/v1/*` edge gateway handler for any SvelteKit / Cloudflare Worker / Fetch-API app.
 * Handles:
 * - `GET /v1/auth/me`
 * - `GET /v1/views/worker-tail.v1/stream`
 * - `GET /v1/views/domain.<ns>.<name>.v<N>`
 * - `GET /v1/views/<view>`
 * - `POST /v1/commands/cancel`
 * - `POST /v1/commands/retry`
 * - `POST /v1/commands/steer`
 * - `POST /v1/commands/resubmit`
 * - `POST /v1/commands/submit`
 * - `POST /v1/commands/hold`
 * - `POST /v1/commands/approve_confirmation`
 * - `POST /v1/commands/answer_ask`
 * - `POST /v1/commands/providers-import`
 * - `POST /v1/commands/auth-invite`
 * - `POST /v1/commands/auth-set-role`
 * - `POST /v1/commands/auth-set-status`
 */
export async function handleLungGateway(request: Request, cfg: EdgeGatewayConfig): Promise<Response> {
	const voiceEmailHdr = request.headers.get('x-lung-voice-email');
	if (voiceEmailHdr && !cfg.voiceActorEmail) {
		cfg = { ...cfg, voiceActorEmail: voiceEmailHdr.trim().toLowerCase() };
	}
	const url = new URL(request.url);
	const pathname = url.pathname;

	if (!cfg.rpc && (!cfg.supabaseUrl || !cfg.supabaseSecretKey)) {
		return jsonResp(503, { error: 'supabase_unconfigured' });
	}

	// 1. GET /v1/auth/me (returns auth status even when unauthenticated)
	if (pathname === '/v1/auth/me') {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const me = await resolveAuthMe(cfg, request.headers.get('authorization'));
		return jsonResp(200, me);
	}

	// Authenticate all other /v1/* routes (EventSource supports ?token= query param)
	const authHeader =
		request.headers.get('authorization') ||
		(url.searchParams.get('token') ? `Bearer ${url.searchParams.get('token')}` : null);
	const me = await resolveAuthMe(cfg, authHeader);
	if (!me.approved || !me.principal) {
		return jsonResp(me.principal ? 403 : 401, {
			error: me.principal ? 'not_approved' : 'unauthorized'
		});
	}
	const actorEmail = typeof me.principal.email === 'string' ? me.principal.email : '';

	// 2. GET /v1/views/worker-tail.v1/stream (ClickHouse SSE)
	if (pathname === '/v1/views/worker-tail.v1/stream') {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		return handleWorkerTailStream(request, url, cfg);
	}


	// 2b. Attachments: GET /v1/attachments?ask_id=..., POST /v1/attachments (multipart upload -> R2 + lung.attachments), GET /v1/attachments/<id>/download
	if (pathname === '/v1/attachments') {
		if (request.method === 'GET') {
			const askId = url.searchParams.get('ask_id') ?? null;
			const scopeId = resolveCanonicalScopeOrProjectId(
				url.searchParams.get('scope_id'),
				url.searchParams.get('project_id')
			);
			const r = await callRpc(cfg, 'lung_gateway_attachments_for_actor', {
				p_actor_email: actorEmail,
				p_ask_id: askId,
				p_scope_id: scopeId
			});
			if (!r.ok) return jsonResp(r.status, { error: 'attachments_list_failed', detail: r.detail });
			return jsonResp(200, envelope('attachments.v1', cfg.tenant, r.data));
		}
		if (request.method === 'POST') {
			if (!cfg.attachmentsBucket) {
				return jsonResp(503, { error: 'attachments_bucket_unconfigured' });
			}
			const form = await request.formData().catch(() => null);
			if (!form) return jsonResp(400, { error: 'bad_request', detail: 'multipart/form-data required' });
			const file = form.get('file');
			if (!(file instanceof File) || file.size === 0) {
				return jsonResp(400, { error: 'bad_request', detail: 'non-empty file required' });
			}
			const askIdRaw = form.get('ask_id');
			const askId = typeof askIdRaw === 'string' && askIdRaw.trim() ? askIdRaw.trim() : null;
			const scopeId = resolveCanonicalScopeOrProjectId(form.get('scope_id'), form.get('project_id'));
			const safeName = file.name.replace(/[^A-Za-z0-9._-]/g, '_').slice(0, 160) || 'attachment.bin';
			const buf = await file.arrayBuffer();
			const hashBuf = await crypto.subtle.digest('SHA-256', buf);
			const sha256 = Array.from(new Uint8Array(hashBuf))
				.map((b) => b.toString(16).padStart(2, '0'))
				.join('');
			const storageKey = `attachments/${cfg.tenant}/${askId ?? 'general'}/${sha256}/${safeName}`;
			const contentType = file.type || 'application/octet-stream';
			await cfg.attachmentsBucket.put(storageKey, buf, { httpMetadata: { contentType } });
			const r = await callRpc(cfg, 'lung_gateway_attachment_create', {
				p_actor_email: actorEmail,
				p_ask_id: askId,
				p_filename: safeName,
				p_content_type: contentType,
				p_byte_size: buf.byteLength,
				p_sha256: sha256,
				p_storage_key: storageKey,
				p_scope_id: scopeId
			});
			if (!r.ok) return jsonResp(r.status, { error: 'attachment_record_failed', detail: r.detail });
			return jsonResp(201, { ok: true, attachment: r.data });
		}
		return jsonResp(405, { error: 'method_not_allowed' });
	}

	if (pathname.startsWith('/v1/attachments/') && pathname.endsWith('/download')) {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		if (!cfg.attachmentsBucket) return jsonResp(503, { error: 'attachments_bucket_unconfigured' });
		const attId = pathname.slice('/v1/attachments/'.length, -'/download'.length);
		if (!attId) return jsonResp(400, { error: 'bad_request' });
		const r = await callRpc(cfg, 'lung_gateway_attachment_get', { p_attachment_id: attId });
		if (!r.ok || !r.data || typeof r.data !== 'object') {
			return jsonResp(404, { error: 'attachment_not_found' });
		}
		const meta = r.data as { storage_key?: string; filename?: string; content_type?: string };
		if (!meta.storage_key) return jsonResp(404, { error: 'attachment_not_found' });
		const obj = await cfg.attachmentsBucket.get(meta.storage_key);
		if (!obj) return jsonResp(404, { error: 'attachment_blob_missing' });
		return new Response(obj.body, {
			status: 200,
			headers: {
				'content-type': meta.content_type || obj.httpMetadata?.contentType || 'application/octet-stream',
				'content-disposition': `attachment; filename="${(meta.filename || 'file').replace(/"/g, '')}"`,
				'cache-control': 'no-store'
			}
		});
	}

	if (pathname.startsWith('/v1/attachments/') && !pathname.endsWith('/download')) {
		if (request.method !== 'DELETE') return jsonResp(405, { error: 'method_not_allowed' });
		const attId = pathname.slice('/v1/attachments/'.length).replace(/\/+$/, '');
		if (!attId || attId.includes('/')) return jsonResp(400, { error: 'bad_request' });
		const r = await callRpc(cfg, 'lung_gateway_attachment_delete', {
			p_actor_email: actorEmail,
			p_attachment_id: attId
		});
		if (!r.ok) {
			const status = r.detail.includes('not_found') ? 404 : r.detail.includes('forbidden') ? 403 : r.status;
			return jsonResp(status, { error: 'attachment_delete_failed', detail: r.detail });
		}
		const deleted = (r.data ?? {}) as {
			attachment_id?: string;
			filename?: string;
			storage_key?: string;
			remaining_refs?: number;
		};
		if (deleted.storage_key && (deleted.remaining_refs ?? 0) === 0 && cfg.attachmentsBucket?.delete) {
			await cfg.attachmentsBucket.delete(deleted.storage_key).catch(() => {});
		}
		return jsonResp(200, {
			ok: true,
			attachment_id: deleted.attachment_id ?? attId,
			filename: deleted.filename ?? ''
		});
	}

	// 2c. Operator Vault Secrets (write-only): GET /v1/secrets (metadata only, never values), DELETE /v1/secrets/<name>
	if (pathname === '/v1/secrets') {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const r = await callRpc(cfg, 'lung_gateway_list_secrets', { p_actor_email: actorEmail });
		if (!r.ok) {
			const status = r.detail.includes('forbidden') ? 403 : r.status;
			return jsonResp(status, { error: 'secrets_list_failed', detail: r.detail });
		}
		return jsonResp(200, envelope('secrets.v1', cfg.tenant, r.data));
	}

	if (pathname.startsWith('/v1/secrets/')) {
		if (request.method !== 'DELETE') return jsonResp(405, { error: 'method_not_allowed' });
		const secretName = decodeURIComponent(pathname.slice('/v1/secrets/'.length).replace(/\/+$/, ''));
		if (!secretName || secretName.includes('/')) return jsonResp(400, { error: 'bad_request' });
		const r = await callRpc(cfg, 'lung_gateway_delete_secret', {
			p_actor_email: actorEmail,
			p_secret_name: secretName
		});
		if (!r.ok) {
			const status = r.detail.includes('not_found') ? 404 : r.detail.includes('forbidden') ? 403 : r.status;
			return jsonResp(status, { error: 'secret_delete_failed', detail: r.detail });
		}
		return jsonResp(200, r.data);
	}

	// 2d. Goal / Initiative / Scope / Item Annotations: GET/POST /v1/annotations, DELETE /v1/annotations/<id>
	if (pathname === '/v1/annotations') {
		if (request.method === 'GET') {
			const targetKind = (url.searchParams.get('target_kind') ?? '').trim();
			const targetId = (url.searchParams.get('target_id') ?? '').trim();
			if (!targetKind || !targetId) {
				return jsonResp(400, { error: 'bad_request', detail: 'target_kind and target_id required' });
			}
			const r = await callRpc(cfg, 'lung_gateway_annotations_list', {
				p_target_kind: targetKind,
				p_target_id: targetId
			});
			if (!r.ok) return jsonResp(r.status, { error: 'annotations_list_failed', detail: r.detail });
			return jsonResp(200, envelope('annotations.v1', cfg.tenant, r.data));
		}
		if (request.method === 'POST') {
			const body = (await request.json().catch(() => null)) as Record<string, unknown> | null;
			if (!body) return jsonResp(400, { error: 'bad_request', detail: 'JSON body required' });
			const targetKind = typeof body.target_kind === 'string' ? body.target_kind.trim() : '';
			const targetId = typeof body.target_id === 'string' ? body.target_id.trim() : '';
			const text = typeof body.body === 'string' ? body.body.trim() : '';
			const kind = typeof body.kind === 'string' ? body.kind.trim() : 'note';
			const pinned = Boolean(body.pinned);
			if (!targetKind || !targetId || !text) {
				return jsonResp(400, { error: 'bad_request', detail: 'target_kind, target_id, and body required' });
			}
			const r = await callRpc(cfg, 'lung_gateway_annotation_create', {
				p_actor_email: actorEmail,
				p_target_kind: targetKind,
				p_target_id: targetId,
				p_body: text,
				p_kind: kind,
				p_pinned: pinned
			});
			if (!r.ok) return jsonResp(r.status, { error: 'annotation_create_failed', detail: r.detail });
			return jsonResp(201, { ok: true, annotation: r.data });
		}
		return jsonResp(405, { error: 'method_not_allowed' });
	}

	if (pathname.startsWith('/v1/annotations/')) {
		if (request.method !== 'DELETE') return jsonResp(405, { error: 'method_not_allowed' });
		const annId = pathname.slice('/v1/annotations/'.length).replace(/\/+$/, '');
		if (!annId || annId.includes('/')) return jsonResp(400, { error: 'bad_request' });
		const r = await callRpc(cfg, 'lung_gateway_annotation_delete', {
			p_actor_email: actorEmail,
			p_annotation_id: annId
		});
		if (!r.ok) {
			const status = r.detail.includes('not_found') ? 404 : r.status;
			return jsonResp(status, { error: 'annotation_delete_failed', detail: r.detail });
		}
		return jsonResp(200, r.data);
	}

	// 3a. GET /v1/views/domain.<ns>.<name>.v<N> (read-only namespaced domain views)
	if (pathname.startsWith('/v1/views/domain.')) {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const viewName = pathname.slice('/v1/views/'.length);
		if (!DOMAIN_VIEW_NAME_RE.test(viewName)) {
			return jsonResp(400, {
				error: 'bad_request',
				refusal: 'wrongType',
				view: viewName,
				detail: 'domain view path must match domain.<ns>.<name>.v<N>'
			});
		}
		const rawProject = url.searchParams.get('project');
		const projVal = rawProject === null ? null : rawProject.trim();
		if (rawProject !== null && (!projVal || !SAFE_PROJECT_RE.test(projVal) || projVal.includes('..'))) {
			return jsonResp(400, {
				error: 'bad_request',
				refusal: 'wrongType',
				view: viewName,
				detail: 'project must be a valid non-empty identifier'
			});
		}
		if (!projVal || url.searchParams.getAll('project').length !== 1 ||
			url.searchParams.getAll('tenant').some(t => t !== cfg.tenant) ||
			!(await domainReadAllowed(cfg, me.principal, projVal))) {
			return jsonResp(403, {
				error: 'forbidden',
				refusal: 'unauthorized',
				view: viewName,
				detail: `principal lacks scope membership for project ${projVal}`
			});
		}

		const rawProviderBase = cfg.domainViewProviders?.[viewName];
		if (typeof rawProviderBase !== 'string' || !rawProviderBase.trim()) {
			return jsonResp(400, {
				error: 'bad_request',
				refusal: 'unknownViewVersion',
				view: viewName,
				detail: `unregistered domain view: ${viewName}`
			});
		}
		let targetUrl: URL;
		try {
			targetUrl = new URL(rawProviderBase.trim().replace(/\/+$/, ''));
		} catch {
			return jsonResp(503, {
				error: 'store_unreachable',
				view: viewName,
				detail: `invalid domain view provider URL for ${viewName}`
			});
		}
		if (targetUrl.protocol !== 'http:' && targetUrl.protocol !== 'https:') {
			return jsonResp(503, {
				error: 'store_unreachable',
				view: viewName,
				detail: `unsupported domain view provider URL scheme for ${viewName}`
			});
		}

		bindDomainQuery(targetUrl, url, cfg.tenant, projVal);

		const fx = cfg.fetch ?? globalThis.fetch;
		const ac = new AbortController();
		const timer = setTimeout(() => ac.abort(), 15000);
		try {
			const upstream = await fx(targetUrl.toString(), {
				method: 'GET',
				headers: { accept: 'application/json' },
				signal: ac.signal
			});
			if (!upstream.ok) {
				const clientErr = upstream.status >= 400 && upstream.status < 500;
				return jsonResp(clientErr ? 409 : 503, {
					error: clientErr ? 'not_applied' : 'store_unreachable',
					view: viewName,
					detail: `domain view provider returned HTTP ${upstream.status}`
				});
			}
			const raw = (await upstream.json().catch(() => null)) as unknown;
			if (typeof raw !== 'object' || raw === null || Array.isArray(raw)) {
				return jsonResp(503, {
					error: 'store_unreachable',
					view: viewName,
					detail: 'domain view provider returned non-object JSON'
				});
			}
			const envObj = raw as Record<string, unknown>;
			if (envObj.view !== viewName) {
				return jsonResp(503, {
					error: 'store_unreachable',
					view: viewName,
					detail: `domain view envelope mismatch: expected ${viewName}, got ${String(envObj.view ?? 'missing')}`
				});
			}
			if (typeof envObj.tenant === 'string' && envObj.tenant && envObj.tenant !== cfg.tenant) {
				return jsonResp(503, {
					error: 'store_unreachable',
					view: viewName,
					detail: `domain view tenant mismatch: expected ${cfg.tenant}, got ${envObj.tenant}`
				});
			}
			if (
				projVal !== null &&
				typeof envObj.project === 'string' &&
				envObj.project &&
				envObj.project !== projVal
			) {
				return jsonResp(503, {
					error: 'store_unreachable',
					view: viewName,
					detail: `domain view project mismatch: expected ${projVal}, got ${envObj.project}`
				});
			}
			if (envObj.freshness !== 'live' && envObj.freshness !== 'snapshot') {
				return jsonResp(503, {
					error: 'store_unreachable',
					view: viewName,
					detail: `domain view invalid freshness: ${String(envObj.freshness ?? 'missing')}`
				});
			}
			if (typeof envObj.data !== 'object' || envObj.data === null || Array.isArray(envObj.data)) {
				return jsonResp(503, {
					error: 'store_unreachable',
					view: viewName,
					detail: 'domain view provider missing object data field'
				});
			}
			return jsonResp(200, {
				view: viewName,
				tenant: typeof envObj.tenant === 'string' && envObj.tenant ? envObj.tenant : cfg.tenant,
				project:
					envObj.project === null
						? null
						: typeof envObj.project === 'string' && envObj.project
							? envObj.project
							: projVal,
				as_of_ms:
					typeof envObj.as_of_ms === 'number' && Number.isFinite(envObj.as_of_ms)
						? envObj.as_of_ms
						: Date.now(),
				freshness: envObj.freshness,
				data: envObj.data
			});
		} catch (err: unknown) {
			return jsonResp(503, {
				error: 'store_unreachable',
				view: viewName,
				detail: err instanceof Error ? err.message : 'domain view provider unreachable'
			});
		} finally {
			clearTimeout(timer);
		}
	}

	// 3. GET /v1/views/<view>
	// Cloud Steward Chat views & commands (Decision 0080 + 0086, backed by 0027_chat_sessions in Postgres)
	if (pathname === '/v1/views/chat-sessions.v1') {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const me = await resolveAuthMe(cfg, request.headers.get('authorization'));
		if (!me.approved || !me.principal) return jsonResp(401, { error: 'unauthorized' });
		const proj = url.searchParams.get('project')?.trim() || null;
		const r = await callRpc(cfg, 'lung_chat_sessions_list', { p_project: proj, p_limit: 50 });
		if (!r.ok) return jsonResp(r.status, { error: 'chat_sessions_failed', detail: r.detail });
		return jsonResp(200, envelope('chat-sessions.v1', cfg.tenant, r.data ?? { sessions: [] }));
	}

	if (pathname === '/v1/views/chat.v1') {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const me = await resolveAuthMe(cfg, request.headers.get('authorization'));
		if (!me.approved || !me.principal) return jsonResp(401, { error: 'unauthorized' });
		const sessionId = url.searchParams.get('session_id')?.trim() ?? '';
		const afterSeq = Math.max(0, Number(url.searchParams.get('after_seq') ?? '0') || 0);
		if (!sessionId || !SAFE_ID_RE.test(sessionId)) {
			return jsonResp(400, { error: 'bad_request', detail: 'valid session_id is required' });
		}
		const r = await callRpc(cfg, 'lung_chat_events_list', { p_session_id: sessionId, p_after_seq: afterSeq });
		if (!r.ok) return jsonResp(r.status, { error: 'chat_events_failed', detail: r.detail });
		const raw = (r.data ?? {}) as Record<string, unknown>;
		const events = Array.isArray(raw.events) ? (raw.events as Array<Record<string, unknown>>) : [];
		return jsonResp(
			200,
			envelope('chat.v1', cfg.tenant, {
				session_id: sessionId,
				steward: typeof raw.steward === 'string' ? raw.steward : null,
				project: typeof raw.project === 'string' ? raw.project : null,
				title: typeof raw.title === 'string' ? raw.title : null,
				status: typeof raw.status === 'string' ? raw.status : 'idle',
				after_seq: afterSeq,
				last_seq: typeof raw.last_seq === 'number' ? raw.last_seq : 0,
				events,
				messages: events.filter((e) => e.kind === 'user' || e.kind === 'assistant'),
				tool_calls: events.filter((e) => e.kind === 'toolCall' || e.kind === 'toolResult'),
				reasoning: events.filter((e) => e.kind === 'thinking'),
				usage: { prompt_tokens: 0, cached_tokens: 0, output_tokens: 0, spent_pico: null, cache_share_millionths: null }
			})
		);
	}

	if (pathname === '/v1/views/chat.v1/stream') {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const sessionId = url.searchParams.get('session_id')?.trim() ?? '';
		const afterSeq = Math.max(0, Number(url.searchParams.get('after_seq') ?? '0') || 0);
		const authHdr = request.headers.get('authorization') ?? (url.searchParams.get('token') ? `Bearer ${url.searchParams.get('token')}` : null);
		const me = await resolveAuthMe(cfg, authHdr);
		if (!me.approved || !me.principal) return jsonResp(401, { error: 'unauthorized' });
		if (!sessionId || !SAFE_ID_RE.test(sessionId)) return jsonResp(400, { error: 'bad_request' });

		const r = await callRpc(cfg, 'lung_chat_events_list', { p_session_id: sessionId, p_after_seq: afterSeq });
		const raw = (r.ok && typeof r.data === 'object' && r.data !== null ? r.data : {}) as Record<string, unknown>;
		const events = Array.isArray(raw.events) ? raw.events : [];
		const chunks = events.map((ev) => `event: chat-event\ndata: ${JSON.stringify({ event: ev })}\n\n`);
		chunks.push(`event: idle\ndata: ${JSON.stringify({ session_id: sessionId, last_seq: raw.last_seq ?? afterSeq })}\n\n`);
		return new Response(chunks.join(''), {
			status: 200,
			headers: { 'content-type': 'text/event-stream; charset=utf-8', 'cache-control': 'no-cache' }
		});
	}

	if (pathname === '/v1/commands/send_chat') {
		if (request.method !== 'POST') return jsonResp(405, { error: 'method_not_allowed' });
		const me = await resolveAuthMe(cfg, request.headers.get('authorization'));
		if (!me.approved || !me.principal) return jsonResp(401, { error: 'unauthorized' });
		const actorEmail = typeof me.principal.email === 'string' ? me.principal.email : '';
		const memberships = Array.isArray(me.principal.memberships) ? (me.principal.memberships as Array<Record<string, unknown>>) : [];
		const isOp = memberships.some((m) => m.role === 'owner' || m.role === 'admin' || m.role === 'operator');
		if (!isOp) return jsonResp(403, { error: 'forbidden', detail: 'owner, admin, or operator role required for Steward Chat' });

		const body = (await request.json().catch(() => null)) as Record<string, unknown> | null;
		const sessionId = typeof body?.session_id === 'string' ? body.session_id.trim() : '';
		const steward = typeof body?.steward === 'string' && body.steward.trim() ? body.steward.trim() : 'steward:fleet';
		const project = typeof body?.project === 'string' && body.project.trim() ? body.project.trim() : null;
		const text = typeof body?.text === 'string' ? body.text.trim() : '';
		if (!sessionId || !SAFE_ID_RE.test(sessionId) || !text) {
			return jsonResp(400, { error: 'bad_request', detail: 'session_id and text are required' });
		}

		const images = chatImages(body?.images);
		if (!images) return jsonResp(400, {error:'bad_request', detail:'invalid inline images'});

		// Acquire OpenRouter API key (prefer ephemeral broker key; fallback to direct key)
		const fx = cfg.fetch ?? globalThis.fetch;
		let apiKey = (cfg.openrouterApiKey ?? '').trim();
		let mintedHash = '';
		const bUrl = (cfg.brokerUrl ?? '').trim().replace(/\/+$/, '');
		const bTok = (cfg.brokerBearerToken ?? '').trim();
		if (!apiKey && bUrl && bTok) {
			const mRes = await fx(`${bUrl}/v1/openrouter/mint`, {
				method: 'POST',
				headers: {
					authorization: `Bearer ${bTok}`,
					'content-type': 'application/json',
					'user-agent': 'lung-edge-gateway/0.1'
				},
				body: JSON.stringify({
					project: project ?? cfg.tenant ?? 'default',
					run_id: `steward-chat-${sessionId}-${Date.now().toString(36)}`,
					limit_usd: 0.5,
					ttl_seconds: 300
				})
			});
			if (mRes.ok) {
				const mj = (await mRes.json().catch(() => ({}))) as { key?: string; hash?: string };
				apiKey = (mj.key ?? '').trim();
				mintedHash = (mj.hash ?? '').trim();
			}
		}
		if (!apiKey) {
			return jsonResp(503, { error: 'steward_chat_unconfigured', detail: 'Broker/OpenRouter key not configured on edge gateway' });
		}

		// Preload prior session events, model routes, and live fleet snapshot (including fleet.v1 queue state)
		const [priorRes, modelRes, fastRes, todayRes, fleetRes, goalsRes, decRes] = await Promise.all([
			callRpc(cfg, 'lung_chat_events_list', { p_session_id: sessionId, p_after_seq: 0 }),
			callRpc(cfg, 'lung_resolve_model_route', { p_project: project ?? '_default', p_model_class: 'everyday' }),
			callRpc(cfg, 'lung_resolve_model_route', { p_project: project ?? '_default', p_model_class: 'fast' }),
			callRpc(cfg, 'lung_gateway_view', { p_view: 'today.v1', p_params: {} }),
			callRpc(cfg, 'lung_gateway_view', { p_view: 'fleet.v1', p_params: {} }),
			callRpc(cfg, 'lung_gateway_view', { p_view: 'goals.v1', p_params: {} }),
			callRpc(cfg, 'lung_gateway_view', { p_view: 'decisions.v1', p_params: {} })
		]);

		const priorObj = (priorRes.ok && typeof priorRes.data === 'object' && priorRes.data !== null ? priorRes.data : {}) as Record<string, unknown>;
		const priorEvents = Array.isArray(priorObj.events) ? (priorObj.events as Array<Record<string, unknown>>) : [];
		const existingTitle = typeof priorObj.title === 'string' && priorObj.title.trim() ? priorObj.title.trim() : null;
		const startSeq = priorEvents.reduce((m, e) => Math.max(m, Number(e.seq ?? 0)), 0);
		const turn = priorEvents.reduce((m, e) => Math.max(m, Number(e.turn ?? 0)), 0) + 1;
		const priorMessages = priorEvents
			.filter((e) => (e.kind === 'user' || e.kind === 'assistant') && typeof e.text === 'string' && String(e.text).trim())
			.map((e) => ({ role: e.kind as 'user' | 'assistant', content: String(e.text).trim() }));

		const mObj = (modelRes.ok && typeof modelRes.data === 'object' && modelRes.data !== null ? modelRes.data : {}) as Record<string, unknown>;
		const fObj = (fastRes.ok && typeof fastRes.data === 'object' && fastRes.data !== null ? fastRes.data : {}) as Record<string, unknown>;
		const model = (mObj.found && typeof mObj.model_id === 'string' ? mObj.model_id : null) ?? 'deepseek/deepseek-v4.1-flash-1017';
		const fastModel = (fObj.found && typeof fObj.model_id === 'string' ? fObj.model_id : null) ?? model;

		const liveSnapshot = {
			today: todayRes.ok ? todayRes.data : null,
			fleet: fleetRes.ok ? fleetRes.data : null,
			goals: goalsRes.ok ? goalsRes.data : null,
			decisions: decRes.ok ? decRes.data : null
		};

		const wantsStream = (request.headers.get('accept') ?? '').includes('text/event-stream');
		const runTurn = async (emitToClient?: (ev: ChatRuntimeEvent) => void) => {
			try {
				await callRpc(cfg, 'lung_chat_session_upsert', {
					p_session_id: sessionId,
					p_steward: steward,
					p_project: project,
					p_title: existingTitle,
					p_actor_email: actorEmail
				});

				if (!existingTitle) {
					const genTitle = await generateChatTitle(apiKey, fastModel, text, 'https://openrouter.ai/api/v1', fx);
					if (genTitle) {
						await callRpc(cfg, 'lung_chat_session_upsert', {
							p_session_id: sessionId,
							p_steward: steward,
							p_project: project,
							p_title: genTitle,
							p_actor_email: actorEmail
						});
					}
				}

				await runChatTurn(
					{ kind: 'steward', steward, project },
					`${text}\n\n[Live Fleet Snapshot (read-only context from Postgres): ${JSON.stringify(liveSnapshot).slice(0, 12000)}]`,
					{
						apiKey,
						model,
						fastModel,
						priorMessages,
						images,
						startSeq,
						turn,
						fetch: fx,
						runReadOnlySql: async (sql) => {
							const r = await callRpc(cfg, 'lung_steward_readonly_query', {
								p_actor_email: actorEmail,
								p_sql: sql
							});
							return r.ok ? { ok: true, output: JSON.stringify(r.data) } : { ok: false, output: r.detail };
						},
						setInitiativeStatus: async (req) => {
							const r = await callRpc(cfg, 'lung_steward_set_initiative_status', {
								p_actor_email: actorEmail,
								p_slug: req.slug,
								p_status: req.status,
								p_note: req.note ?? null
							});
							return r.ok ? { ok: true, output: JSON.stringify(r.data) } : { ok: false, output: r.detail };
						},
						presenceHeartbeat: async (req) => {
							const r = await callRpc(cfg, 'lung_presence_heartbeat', {
								p_session_id: req.sessionId,
								p_actor_key: req.actorKey ?? 'companion',
								p_status: req.status ?? 'active',
								p_mode: req.mode ?? 'companion',
								p_channel: req.channel ?? 'web',
								p_project: req.project ?? project,
								p_summary: req.summary ?? '',
								p_metadata: req.metadata ?? {},
								p_ttl_seconds: req.ttlSeconds ?? 300,
								p_actor_email: actorEmail || null
							});
							return r.ok ? { ok: true, output: JSON.stringify(r.data) } : { ok: false, output: r.detail };
						},
						blackboardRead: async (req) => {
							const r = await callRpc(cfg, 'lung_blackboard_read', {
								p_scope_key: req.scopeKey ?? null,
								p_entry_key: req.entryKey ?? null,
								p_kind: req.kind ?? null,
								p_project: req.project ?? project,
								p_limit: req.limit ?? 50
							});
							return r.ok ? { ok: true, output: JSON.stringify(r.data) } : { ok: false, output: r.detail };
						},
						blackboardWrite: async (req) => {
							const r = await callRpc(cfg, 'lung_blackboard_write', {
								p_scope_key: req.scopeKey,
								p_entry_key: req.entryKey,
								p_value: req.value ?? {},
								p_kind: req.kind ?? 'note',
								p_summary: req.summary ?? '',
								p_author: req.author ?? 'companion',
								p_session_id: req.sessionId ?? sessionId,
								p_project: req.project ?? project,
								p_expected_version: req.expectedVersion ?? null,
								p_ttl_seconds: req.ttlSeconds ?? null
							});
							return r.ok ? { ok: true, output: JSON.stringify(r.data) } : { ok: false, output: r.detail };
						},
						submitWork: async (w) => {
							const cleanFiles = (w.files ?? []).map((f) => String(f).trim()).filter(Boolean);
							const r = await callRpc(cfg, 'lung_gateway_command', {
								p_actor_email: actorEmail,
								p_command: 'submit',
								p_payload: {
									id: w.slug,
									project: w.project,
									initiative: w.initiative,
									task_kind: w.task_kind ?? 'impl',
									class: 'impl',
									title: w.title,
									intent: w.intent,
									files: cleanFiles.join(' '),
									keys: cleanFiles.map((f) => `file:${f}`),
									needs: ['lean'],
									deps: w.deps ?? [],
									retries: 1,
									priority: w.priority ?? 1,
									done_when: 'implemented cleanly, zero warnings, Tier 1 green'
								},
								p_idempotency_key: null
							});
							return r.ok ? { ok: true, output: JSON.stringify(r.data) } : { ok: false, output: r.detail };
						},
						onEvent: async (ev: ChatRuntimeEvent) => {
							const cleanEv: ChatRuntimeEvent = ev.kind === 'user' ? { ...ev, text } : ev;
							// Emit live to the SSE stream FIRST so the user sees fast-model status lines in real time
							emitToClient?.(cleanEv);
							const payload: Record<string, unknown> = { ...cleanEv };
							delete payload.seq;
							delete payload.turn;
							delete payload.kind;
							await callRpc(cfg, 'lung_chat_event_append', {
								p_session_id: sessionId,
								p_seq: cleanEv.seq,
								p_turn: cleanEv.turn,
								p_kind: cleanEv.kind,
								p_payload: payload
							});
						}
					}
				);
			} finally {
				if (mintedHash && bUrl && bTok) {
					await fx(`${bUrl}/v1/openrouter/revoke`, {
						method: 'POST',
						headers: {
							authorization: `Bearer ${bTok}`,
							'content-type': 'application/json',
							'user-agent': 'lung-edge-gateway/0.1'
						},
						body: JSON.stringify({ hash: mintedHash })
					}).catch(() => {});
				}
			}
		};

		if (wantsStream) {
			const enc = new TextEncoder();
			const stream = new ReadableStream<Uint8Array>({
				async start(controller) {
					const push = (eventName: string, data: unknown) => {
						try {
							controller.enqueue(enc.encode(`event: ${eventName}\ndata: ${JSON.stringify(data)}\n\n`));
						} catch {
							// client disconnected
						}
					};
					try {
						await runTurn((ev) => push('chat-event', { event: ev }));
					} catch (err) {
						push('chat-event', {
							event: {
								seq: startSeq + 1,
								turn,
								kind: 'turnEnd',
								outcome: 'failed',
								reason: err instanceof Error ? err.message : String(err)
							}
						});
					} finally {
						push('idle', { session_id: sessionId });
						try {
							controller.close();
						} catch {
							// already closed
						}
					}
				}
			});
			return new Response(stream, {
				status: 200,
				headers: { 'content-type': 'text/event-stream; charset=utf-8', 'cache-control': 'no-cache' }
			});
		}

		await runTurn();
		return jsonResp(200, {
			accepted: true,
			status: priorEvents.length > 0 ? 'continued' : 'started',
			mode: priorEvents.length > 0 ? 'continue' : 'new',
			session_id: sessionId,
			steward,
			project
		});
	}

	if (pathname === '/v1/views/presence.v1') {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const proj = url.searchParams.get('project')?.trim() || null;
		const scopeKey = url.searchParams.get('scope_key')?.trim() || null;
		const sessionId = url.searchParams.get('session_id')?.trim() || null;
		const rawLimit = url.searchParams.get('limit');
		const limit = rawLimit && /^[0-9]+$/.test(rawLimit) ? Math.min(200, Math.max(1, Number(rawLimit))) : 50;
		const r = await callRpc(cfg, 'lung_presence_v1', {
			p_project: proj,
			p_scope_key: scopeKey,
			p_session_id: sessionId,
			p_limit: limit
		});
		if (!r.ok) return jsonResp(r.status, { error: 'presence_view_failed', detail: r.detail });
		return jsonResp(200, envelope('presence.v1', cfg.tenant, r.data ?? { ok: true, sessions: [], blackboard: [] }));
	}

	if (pathname.startsWith('/v1/views/')) {
		if (request.method !== 'GET') return jsonResp(405, { error: 'method_not_allowed' });
		const view = pathname.slice('/v1/views/'.length);
		const params: Record<string, string> = {};
		for (const [k, v] of url.searchParams.entries()) {
			params[k] = v;
		}
		const r = await callRpc(cfg, 'lung_gateway_view', { p_view: view, p_params: params });
		if (!r.ok) return jsonResp(r.status, { error: 'gateway_view_error', detail: r.detail });
		return jsonResp(200, envelope(view, cfg.tenant, r.data));
	}

	// 4. POST /v1/commands/<cmd>
	if (pathname.startsWith('/v1/commands/')) {
		if (request.method !== 'POST') return jsonResp(405, { error: 'method_not_allowed' });
		const cmd = pathname.slice('/v1/commands/'.length);
		const body = (await request.json().catch(() => null)) as Record<string, unknown> | null;
		if (!body || typeof body !== 'object' || Array.isArray(body)) {
			return jsonResp(400, { error: 'bad_request' });
		}
		const ik = parseIdempotencyKey(body);
		if (!ik.ok) {
			return jsonResp(400, { error: 'bad_request', detail: ik.detail });
		}

		if (FORWARDED_COMMANDS.has(cmd)) {
			const check = validateForwardedCommand(cmd, body, ik.key);
			if (!check.ok) {
				return jsonResp(400, { error: 'bad_request', detail: check.detail });
			}
			return forwardCommand(cfg, actorEmail, cmd, check.payload, ik.key);
		}

		if (cmd === 'answer_ask') {
			const askId = typeof body.ask_id === 'string' ? body.ask_id : '';
			const choice =
				typeof body.choice === 'string' && body.choice.trim()
					? body.choice.trim()
					: typeof body.answer === 'string'
						? body.answer.trim()
						: '';
			const note =
				typeof body.note === 'string'
					? body.note
					: typeof body.answer === 'string' && typeof body.choice === 'string'
						? body.answer
						: '';
			if (!askId || !choice) return jsonResp(400, { error: 'bad_request', detail: 'ask_id and choice/answer required' });
			const r = await callRpc(cfg, 'lung_gateway_answer_ask', {
				p_actor_email: actorEmail,
				p_ask_id: askId,
				p_choice: choice,
				p_note: note
			});
			if (!r.ok) return jsonResp(r.status, { error: 'answer_ask_failed', detail: r.detail });
			if (
				ik.key !== null &&
				r.data &&
				typeof r.data === 'object' &&
				!Array.isArray(r.data) &&
				(r.data as Record<string, unknown>).idempotency_key === undefined
			) {
				return jsonResp(200, { ...(r.data as Record<string, unknown>), idempotency_key: ik.key });
			}
			return jsonResp(200, r.data);
		}

		if (cmd === 'providers-import') {
			const r = await callRpc(cfg, 'lung_gateway_import_providers', {
				p_actor_email: actorEmail,
				p_doc: body
			});
			if (!r.ok) return jsonResp(r.status, { error: 'providers_import_failed', detail: r.detail });
			return jsonResp(200, envelope('providers.v1', cfg.tenant, r.data));
		}

		if (cmd === 'auth-invite') {
			const rawKind = typeof body.kind === 'string' && body.kind.trim() ? body.kind.trim().toLowerCase() : 'human';
			if (!PRINCIPAL_KINDS.has(rawKind)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid principal kind: ${rawKind}` });
			}
			const rawRole = typeof body.role === 'string' && body.role.trim() ? body.role.trim().toLowerCase() : 'viewer';
			if (!SCOPED_ROLES.has(rawRole)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid role: ${rawRole}` });
			}
			const r = await callRpc(cfg, 'lung_gateway_auth_invite', {
				p_actor_email: actorEmail,
				p_display_name: typeof body.display_name === 'string' ? body.display_name : '',
				p_email: typeof body.email === 'string' ? body.email : '',
				p_kind: rawKind,
				p_scope_id: resolveCanonicalScopeOrProjectId(body.scope_id, body.project_id),
				p_role: rawRole
			});
			if (!r.ok) return jsonResp(r.status, { error: 'auth_invite_failed', detail: r.detail });
			return jsonResp(200, envelope('users.v1', cfg.tenant, r.data));
		}

		if (cmd === 'auth-set-role') {
			const rawRole = typeof body.role === 'string' && body.role.trim() ? body.role.trim().toLowerCase() : 'viewer';
			if (!SCOPED_ROLES.has(rawRole)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid role: ${rawRole}` });
			}
			const r = await callRpc(cfg, 'lung_gateway_auth_set_role', {
				p_actor_email: actorEmail,
				p_principal_id: typeof body.principal_id === 'string' ? body.principal_id : '',
				p_scope_id: resolveCanonicalScopeOrProjectId(body.scope_id, body.project_id) ?? '',
				p_role: rawRole
			});
			if (!r.ok) return jsonResp(r.status, { error: 'auth_set_role_failed', detail: r.detail });
			return jsonResp(200, envelope('users.v1', cfg.tenant, r.data));
		}

		if (cmd === 'auth-set-status') {
			const rawStatus = typeof body.status === 'string' && body.status.trim() ? body.status.trim().toLowerCase() : 'suspended';
			if (!PRINCIPAL_STATUSES.has(rawStatus)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid principal status: ${rawStatus}` });
			}
			const r = await callRpc(cfg, 'lung_gateway_auth_set_status', {
				p_actor_email: actorEmail,
				p_principal_id: typeof body.principal_id === 'string' ? body.principal_id : '',
				p_status: rawStatus,
				p_reason: typeof body.reason === 'string' ? body.reason : ''
			});
			if (!r.ok) return jsonResp(r.status, { error: 'auth_set_status_failed', detail: r.detail });
			return jsonResp(200, envelope('users.v1', cfg.tenant, r.data));
		}

		if (cmd === 'goal-upsert') {
			const r = await callRpc(cfg, 'lung_gateway_goal_upsert', {
				p_actor_email: actorEmail,
				p_slug: typeof body.slug === 'string' ? body.slug : '',
				p_title: typeof body.title === 'string' ? body.title : '',
				p_metric: typeof body.metric === 'string' ? body.metric : '',
				p_horizon: typeof body.horizon === 'string' ? body.horizon : '',
				p_priority: typeof body.priority === 'number' ? body.priority : 0,
				p_project_id: resolveCanonicalScopeOrProjectId(body.project_id, body.scope_id)
			});
			if (!r.ok) return jsonResp(r.status, { error: 'goal_upsert_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'initiative-upsert') {
			const slug = typeof body.slug === 'string' ? body.slug.trim() : '';
			const title = typeof body.title === 'string' ? body.title.trim() : '';
			const goalId = typeof body.goal_id === 'string' ? body.goal_id.trim() : '';
			if (!slug || !title || !goalId) {
				return jsonResp(400, { error: 'bad_request', detail: 'slug, title, and goal_id are required' });
			}
			const rawStatus = typeof body.status === 'string' && body.status.trim() ? body.status.trim() : 'active';
			if (!INITIATIVE_UPSERT_STATUSES.has(rawStatus)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid initiative status: ${rawStatus}` });
			}
			const r = await callRpc(cfg, 'lung_gateway_initiative_upsert', {
				p_actor_email: actorEmail,
				p_slug: slug,
				p_title: title,
				p_goal_id: goalId,
				p_summary: typeof body.summary === 'string' ? body.summary : '',
				p_status: rawStatus,
				p_priority: typeof body.priority === 'number' ? body.priority : 0,
				p_project_id: resolveCanonicalScopeOrProjectId(body.project_id, body.scope_id)
			});
			if (!r.ok) return jsonResp(r.status, { error: 'initiative_upsert_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'initiative-set-status') {
			const slug = typeof body.slug === 'string' ? body.slug.trim() : '';
			const rawStatus = typeof body.status === 'string' ? body.status.trim() : '';
			if (!slug || !rawStatus) {
				return jsonResp(400, { error: 'bad_request', detail: 'slug and status are required' });
			}
			if (!INITIATIVE_ALL_STATUSES.has(rawStatus)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid initiative status: ${rawStatus}` });
			}
			const r = await callRpc(cfg, 'lung_gateway_initiative_set_status', {
				p_actor_email: actorEmail,
				p_slug: slug,
				p_status: rawStatus
			});
			if (!r.ok) return jsonResp(r.status, { error: 'initiative_set_status_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'kr-upsert') {
			const comparator = typeof body.comparator === 'string' && body.comparator.trim() ? body.comparator.trim() : '<=';
			if (!KR_COMPARATORS.has(comparator)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid comparator: ${comparator}` });
			}
			const r = await callRpc(cfg, 'lung_gateway_kr_upsert', {
				p_actor_email: actorEmail,
				p_goal_id: typeof body.goal_id === 'string' ? body.goal_id : '',
				p_metric_key: typeof body.metric_key === 'string' ? body.metric_key : '',
				p_label: typeof body.label === 'string' ? body.label : '',
				p_comparator: comparator,
				p_target: typeof body.target === 'number' ? Math.round(body.target) : 0,
				p_unit: typeof body.unit === 'string' ? body.unit : '',
				p_priority: typeof body.priority === 'number' ? body.priority : 0
			});
			if (!r.ok) return jsonResp(r.status, { error: 'kr_upsert_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'kr-delete') {
			const r = await callRpc(cfg, 'lung_gateway_kr_delete', {
				p_actor_email: actorEmail,
				p_kr_id: typeof body.kr_id === 'string' ? body.kr_id : ''
			});
			if (!r.ok) return jsonResp(r.status, { error: 'kr_delete_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'metric-record') {
			const r = await callRpc(cfg, 'lung_gateway_record_metric', {
				p_actor_email: actorEmail,
				p_metric_key: typeof body.metric_key === 'string' ? body.metric_key : '',
				p_value: typeof body.value === 'number' ? Math.round(body.value) : 0,
				p_source: typeof body.source === 'string' ? body.source : 'manual',
				p_project_id: resolveCanonicalScopeOrProjectId(body.project_id, body.scope_id)
			});
			if (!r.ok) return jsonResp(r.status, { error: 'metric_record_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'deposit-secret') {
			const secretName = typeof body.secret_name === 'string' ? body.secret_name.trim() : '';
			const secretValue = typeof body.secret_value === 'string' ? body.secret_value : '';
			const askId = typeof body.ask_id === 'string' && body.ask_id.trim() ? body.ask_id.trim() : null;
			const desc = typeof body.description === 'string' ? body.description : '';
			if (!secretName || !secretValue) {
				return jsonResp(400, { error: 'bad_request', detail: 'secret_name and secret_value are required' });
			}
			const r = await callRpc(cfg, 'lung_gateway_deposit_secret', {
				p_actor_email: actorEmail,
				p_secret_name: secretName,
				p_secret_value: secretValue,
				p_ask_id: askId,
				p_description: desc
			});
			if (!r.ok) return jsonResp(r.status, { error: 'deposit_secret_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'presence_update') {
			const sessionId = typeof body.session_id === 'string' ? body.session_id.trim() : '';
			if (!sessionId || !SAFE_ID_RE.test(sessionId)) {
				return jsonResp(400, { error: 'bad_request', detail: 'valid session_id is required' });
			}
			const actorKey = typeof body.actor_key === 'string' && body.actor_key.trim() ? body.actor_key.trim() : 'companion';
			const rawStatus = typeof body.status === 'string' && body.status.trim() ? body.status.trim().toLowerCase() : 'active';
			if (rawStatus !== 'active' && rawStatus !== 'idle' && rawStatus !== 'paused' && rawStatus !== 'ended') {
				return jsonResp(400, { error: 'bad_request', detail: 'status must be active, idle, paused, or ended' });
			}
			const rawMode = typeof body.mode === 'string' && body.mode.trim() ? body.mode.trim().toLowerCase() : 'companion';
			if (rawMode !== 'companion' && rawMode !== 'steward' && rawMode !== 'worker' && rawMode !== 'observer') {
				return jsonResp(400, { error: 'bad_request', detail: 'mode must be companion, steward, worker, or observer' });
			}
			const channel = typeof body.channel === 'string' && body.channel.trim() ? body.channel.trim().toLowerCase() : 'web';
			const project = typeof body.project === 'string' && body.project.trim() ? body.project.trim() : null;
			const summary = typeof body.summary === 'string' ? body.summary : '';
			const metadata =
				body.metadata && typeof body.metadata === 'object' && !Array.isArray(body.metadata) ? body.metadata : {};
			const ttlSeconds =
				typeof body.ttl_seconds === 'number' && Number.isInteger(body.ttl_seconds) && body.ttl_seconds > 0
					? body.ttl_seconds
					: 300;
			const r = await callRpc(cfg, 'lung_presence_heartbeat', {
				p_session_id: sessionId,
				p_actor_key: actorKey,
				p_status: rawStatus as PresenceStatus,
				p_mode: rawMode as PresenceMode,
				p_channel: channel,
				p_project: project,
				p_summary: summary,
				p_metadata: metadata,
				p_ttl_seconds: ttlSeconds,
				p_actor_email: actorEmail || null
			});
			if (!r.ok) return jsonResp(r.status, { error: 'presence_update_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'blackboard_write') {
			const scopeKey = typeof body.scope_key === 'string' ? body.scope_key.trim() : '';
			const entryKey = typeof body.entry_key === 'string' ? body.entry_key.trim() : '';
			if (!scopeKey || !entryKey) {
				return jsonResp(400, { error: 'bad_request', detail: 'scope_key and entry_key are required' });
			}
			const rawKind = typeof body.kind === 'string' && body.kind.trim() ? body.kind.trim().toLowerCase() : 'note';
			if (
				rawKind !== 'note' &&
				rawKind !== 'focus' &&
				rawKind !== 'status' &&
				rawKind !== 'context' &&
				rawKind !== 'handoff' &&
				rawKind !== 'alert' &&
				rawKind !== 'artifact'
			) {
				return jsonResp(400, { error: 'bad_request', detail: 'invalid blackboard kind' });
			}
			const summary = typeof body.summary === 'string' ? body.summary : '';
			const author = typeof body.author === 'string' && body.author.trim() ? body.author.trim() : 'companion';
			const sessionId = typeof body.session_id === 'string' && body.session_id.trim() ? body.session_id.trim() : null;
			const project = typeof body.project === 'string' && body.project.trim() ? body.project.trim() : null;
			const expectedVersion =
				typeof body.expected_version === 'number' && Number.isInteger(body.expected_version) && body.expected_version >= 0
					? body.expected_version
					: null;
			const ttlSeconds =
				typeof body.ttl_seconds === 'number' && Number.isInteger(body.ttl_seconds) && body.ttl_seconds > 0
					? body.ttl_seconds
					: null;
			const r = await callRpc(cfg, 'lung_blackboard_write', {
				p_scope_key: scopeKey,
				p_entry_key: entryKey,
				p_value: body.value ?? {},
				p_kind: rawKind as BlackboardKind,
				p_summary: summary,
				p_author: author,
				p_session_id: sessionId,
				p_project: project,
				p_expected_version: expectedVersion,
				p_ttl_seconds: ttlSeconds
			});
			if (!r.ok) {
				const st = r.detail.includes('conflict:') ? 409 : r.status;
				return jsonResp(st, { error: 'blackboard_write_failed', detail: r.detail });
			}
			return jsonResp(200, r.data);
		}

		if (cmd === 'channel-link') {
			const principalId = typeof body.principal_id === 'string' ? body.principal_id.trim() : '';
			const channelKind = typeof body.channel_kind === 'string' && body.channel_kind.trim() ? body.channel_kind.trim().toLowerCase() : 'telegram';
			if (!CHANNEL_KINDS.has(channelKind)) {
				return jsonResp(400, { error: 'bad_request', detail: `invalid channel_kind: ${channelKind}` });
			}
			let externalUserId = typeof body.external_user_id === 'string' ? body.external_user_id.trim() : '';
			let externalChatId = typeof body.external_chat_id === 'string' && body.external_chat_id.trim() ? body.external_chat_id.trim() : '';
			const displayHandle = typeof body.display_handle === 'string' ? body.display_handle.trim() : '';
			if (!principalId || !externalUserId) {
				return jsonResp(400, { error: 'bad_request', detail: 'principal_id and external_user_id are required' });
			}
			if (channelKind === 'phone') {
				externalUserId = externalUserId.replace(/[\s\-().]+/g, '');
				if (!E164_RE.test(externalUserId)) {
					return jsonResp(400, {
						error: 'bad_request',
						detail: 'phone channel requires valid E.164 number (e.g. +14155550100)'
					});
				}
				externalChatId = externalChatId ? externalChatId.replace(/[\s\-().]+/g, '') : externalUserId;
				if (!E164_RE.test(externalChatId)) {
					return jsonResp(400, {
						error: 'bad_request',
						detail: 'phone external_chat_id must be valid E.164 number'
					});
				}
			} else if (!externalChatId) {
				externalChatId = externalUserId;
			}
			const r = await callRpc(cfg, 'lung_channel_link_principal', {
				p_actor_email: actorEmail,
				p_principal_id: principalId,
				p_channel_kind: channelKind,
				p_external_user_id: externalUserId,
				p_external_chat_id: externalChatId,
				p_display_handle: displayHandle
			});
			if (!r.ok) return jsonResp(r.status, { error: 'channel_link_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'voice-pin') {
			const principalId = typeof body.principal_id === 'string' ? body.principal_id.trim() : '';
			const pin = typeof body.pin === 'string' ? body.pin.trim() : '';
			if (!principalId || !pin) {
				return jsonResp(400, { error: 'bad_request', detail: 'principal_id and pin are required' });
			}
			if (!VOICE_PIN_RE.test(pin)) {
				return jsonResp(400, { error: 'bad_request', detail: 'voice PIN must be 4 to 12 digits' });
			}
			const r = await callRpc(cfg, 'lung_voice_set_pin', {
				p_actor_email: actorEmail,
				p_principal_id: principalId,
				p_pin: pin
			});
			if (!r.ok) {
				const st = r.detail.includes('forbidden')
					? 403
					: r.detail.includes('not_found')
						? 404
						: r.detail.includes('bad_request')
							? 400
							: r.status;
				return jsonResp(st, { error: 'voice_pin_failed', detail: r.detail });
			}
			return jsonResp(200, r.data);
		}

		return jsonResp(404, { error: 'unknown_command', command: cmd });
	}

	// POST /v1/voice/token — fail-closed WebRTC LiveKit room token minter (Decision 0087 / LungSpec.VoiceChannel)
	if (pathname === '/v1/voice/token') {
		if (request.method !== 'POST') return jsonResp(405, { error: 'method_not_allowed' });
		const me = await resolveAuthMe(cfg, request.headers.get('authorization'));
		if (!me.approved || !me.principal) {
			return jsonResp(403, { error: 'forbidden', reason: 'unlinked_or_inactive_principal' });
		}
		if (!cfg.livekitUrl || !cfg.livekitApiKey || !cfg.livekitApiSecret) {
			return jsonResp(503, { error: 'voice_unconfigured', detail: 'Self-hosted LiveKit URL/key/secret not configured on gateway.' });
		}
		const body = (await request.json().catch(() => ({}))) as Record<string, unknown>;
		const requestedProfile = body.profile === 'steward' ? 'steward' : 'product_user';
		const project = typeof body.project === 'string' && body.project.trim() ? body.project.trim() : null;
		const memberships = Array.isArray(me.principal.memberships)
			? (me.principal.memberships as Array<Record<string, unknown>>)
			: [];
		const isOperator = memberships.some((m) => m.role === 'owner' || m.role === 'admin' || m.role === 'operator');
		if (requestedProfile === 'steward' && !isOperator) {
			return jsonResp(403, { error: 'forbidden', reason: 'forbidden_steward_role' });
		}

		const principalId = String(me.principal.principal_id ?? '');
		const displayName = String(me.principal.display_name ?? me.principal.email ?? 'user');
		const rand = crypto.randomUUID().slice(0, 8);
		const profileSlug = requestedProfile.replace(/_/g, '-');
		const roomName = typeof body.room_name === 'string' && /^[A-Za-z0-9._-]{3,80}$/.test(body.room_name)
			? body.room_name
			: `voice-${profileSlug}-${rand}`;
		const sessionId = typeof body.session_id === 'string' && /^[A-Za-z0-9._-]{3,80}$/.test(body.session_id)
			? body.session_id
			: roomName;

		// Record call start & ensure lung.chat_sessions row exists (0027 + 0028)
		const startRes = await callRpc(cfg, 'lung_voice_call_start', {
			p_session_id: sessionId,
			p_transport: 'webrtc',
			p_room_name: roomName,
			p_profile_kind: requestedProfile,
			p_principal_id: principalId || null,
			p_project: project,
			p_caller_e164: null
		});
		const callId = startRes.ok && typeof startRes.data === 'object' && startRes.data !== null
			? String((startRes.data as Record<string, unknown>).call_id ?? '')
			: null;

		const token = await mintLiveKitToken({
			apiKey: cfg.livekitApiKey,
			apiSecret: cfg.livekitApiSecret,
			identity: principalId || `user-${rand}`,
			name: displayName,
			roomName,
			metadata: JSON.stringify({
				profile: requestedProfile,
				project,
				session_id: sessionId,
				call_id: callId,
				principal_id: principalId,
				email: String(me.principal.email ?? ''),
				display_name: displayName
			})
		});
		return jsonResp(200, {
			ok: true,
			url: cfg.livekitUrl,
			token,
			room_name: roomName,
			session_id: sessionId,
			call_id: callId,
			profile_kind: requestedProfile
		});
	}

	return jsonResp(404, { error: 'not_found', path: pathname });
}

export { runChatTurn, type ChatProfile, type ChatRuntimeEvent, type ChatRuntimePorts } from './chat-runtime.ts';
