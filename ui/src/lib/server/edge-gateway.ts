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
	};
	/** Optional custom fetch implementation (defaults to globalThis.fetch). */
	fetch?: typeof globalThis.fetch;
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
	const baseUrl = cfg.supabaseUrl.trim().replace(/\/+$/, '');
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

async function callRpc(
	cfg: EdgeGatewayConfig,
	rpcName: string,
	payload: Record<string, unknown>
): Promise<{ ok: true; data: unknown } | { ok: false; status: number; detail: string }> {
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
 * - `GET /v1/views/<view>`
 * - `POST /v1/commands/answer_ask`
 * - `POST /v1/commands/providers-import`
 * - `POST /v1/commands/auth-invite`
 * - `POST /v1/commands/auth-set-role`
 * - `POST /v1/commands/auth-set-status`
 */
export async function handleLungGateway(request: Request, cfg: EdgeGatewayConfig): Promise<Response> {
	const url = new URL(request.url);
	const pathname = url.pathname;

	if (!cfg.supabaseUrl || !cfg.supabaseSecretKey) {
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
			const scopeId = url.searchParams.get('scope_id') ?? null;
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
			const scopeIdRaw = form.get('scope_id');
			const scopeId = typeof scopeIdRaw === 'string' && scopeIdRaw.trim() ? scopeIdRaw.trim() : null;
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

	// 3. GET /v1/views/<view>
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
		if (!body || typeof body !== 'object') {
			return jsonResp(400, { error: 'bad_request' });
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
			const r = await callRpc(cfg, 'lung_gateway_auth_invite', {
				p_actor_email: actorEmail,
				p_display_name: typeof body.display_name === 'string' ? body.display_name : '',
				p_email: typeof body.email === 'string' ? body.email : '',
				p_kind: typeof body.kind === 'string' ? body.kind : 'human',
				p_scope_id: typeof body.scope_id === 'string' ? body.scope_id : null,
				p_role: typeof body.role === 'string' ? body.role : 'viewer'
			});
			if (!r.ok) return jsonResp(r.status, { error: 'auth_invite_failed', detail: r.detail });
			return jsonResp(200, envelope('users.v1', cfg.tenant, r.data));
		}

		if (cmd === 'auth-set-role') {
			const r = await callRpc(cfg, 'lung_gateway_auth_set_role', {
				p_actor_email: actorEmail,
				p_principal_id: typeof body.principal_id === 'string' ? body.principal_id : '',
				p_scope_id: typeof body.scope_id === 'string' ? body.scope_id : '',
				p_role: typeof body.role === 'string' ? body.role : 'viewer'
			});
			if (!r.ok) return jsonResp(r.status, { error: 'auth_set_role_failed', detail: r.detail });
			return jsonResp(200, envelope('users.v1', cfg.tenant, r.data));
		}

		if (cmd === 'auth-set-status') {
			const r = await callRpc(cfg, 'lung_gateway_auth_set_status', {
				p_actor_email: actorEmail,
				p_principal_id: typeof body.principal_id === 'string' ? body.principal_id : '',
				p_status: typeof body.status === 'string' ? body.status : 'suspended',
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
				p_project_id: typeof body.project_id === 'string' ? body.project_id : null
			});
			if (!r.ok) return jsonResp(r.status, { error: 'goal_upsert_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'initiative-upsert') {
			const r = await callRpc(cfg, 'lung_gateway_initiative_upsert', {
				p_actor_email: actorEmail,
				p_slug: typeof body.slug === 'string' ? body.slug : '',
				p_title: typeof body.title === 'string' ? body.title : '',
				p_goal_id: typeof body.goal_id === 'string' ? body.goal_id : '',
				p_summary: typeof body.summary === 'string' ? body.summary : '',
				p_status: typeof body.status === 'string' ? body.status : 'active',
				p_priority: typeof body.priority === 'number' ? body.priority : 0,
				p_project_id: typeof body.project_id === 'string' ? body.project_id : null
			});
			if (!r.ok) return jsonResp(r.status, { error: 'initiative_upsert_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'initiative-set-status') {
			const r = await callRpc(cfg, 'lung_gateway_initiative_set_status', {
				p_actor_email: actorEmail,
				p_slug: typeof body.slug === 'string' ? body.slug : '',
				p_status: typeof body.status === 'string' ? body.status : ''
			});
			if (!r.ok) return jsonResp(r.status, { error: 'initiative_set_status_failed', detail: r.detail });
			return jsonResp(200, r.data);
		}

		if (cmd === 'kr-upsert') {
			const r = await callRpc(cfg, 'lung_gateway_kr_upsert', {
				p_actor_email: actorEmail,
				p_goal_id: typeof body.goal_id === 'string' ? body.goal_id : '',
				p_metric_key: typeof body.metric_key === 'string' ? body.metric_key : '',
				p_label: typeof body.label === 'string' ? body.label : '',
				p_comparator: typeof body.comparator === 'string' ? body.comparator : '<=',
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
				p_project_id: typeof body.project_id === 'string' ? body.project_id : null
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

		if (cmd === 'channel-link') {
			const principalId = typeof body.principal_id === 'string' ? body.principal_id.trim() : '';
			const channelKind = typeof body.channel_kind === 'string' ? body.channel_kind.trim() : 'telegram';
			const externalUserId = typeof body.external_user_id === 'string' ? body.external_user_id.trim() : '';
			const externalChatId = typeof body.external_chat_id === 'string' && body.external_chat_id.trim() ? body.external_chat_id.trim() : externalUserId;
			const displayHandle = typeof body.display_handle === 'string' ? body.display_handle.trim() : '';
			if (!principalId || !externalUserId) {
				return jsonResp(400, { error: 'bad_request', detail: 'principal_id and external_user_id are required' });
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

		return jsonResp(404, { error: 'unknown_command', command: cmd });
	}

	return jsonResp(404, { error: 'not_found', path: pathname });
}

export { runChatTurn, type ChatProfile, type ChatRuntimeEvent, type ChatRuntimePorts } from './chat-runtime.js';
