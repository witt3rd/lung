/**
 * Generic Lung Telegram Channel Adapter (Cloudflare Worker, zero hardcoded tenant/org/repo).
 *
 * Capabilities:
 * 1. Webhook (`POST /webhook`, verified via `X-Telegram-Bot-Api-Secret-Token` in constant time):
 *    - Resolves `from.id` -> `lung.channel_links` -> active `lung.principals` (fails closed for unlinked users).
 *    - Inline keyboard button callbacks (`ask:<ask_id>:<option_id>`) answer asks durably via `lung_gateway_answer_ask`
 *      and edit the Telegram message in place to show the recorded choice.
 *    - Text messages stream a live response from the configured `ASK_API_URL` (with Telegram `sendChatAction(typing)`
 *      + in-place `editMessageText` status updates as each SSE thinking/status frame arrives, replacing with the
 *      final Markdown answer and respecting forum `message_thread_id`).
 * 2. Outbound Ask Notices (`scheduled()` cron + `POST /notify` behind bearer):
 *    - Polls `public.lung_channel_pending_ask_notices('telegram')` and sends rich Markdown ask cards with
 *      inline keyboard buttons + deep link to `${APP_BASE_URL}/asks/<id>` for file attachments or write-only secrets.
 */

import { accepts, imagesFor, scope, turns, type Part, type Turn } from './turn.ts';

export interface SecretsStoreSecret {
	get(): Promise<string>;
}

export interface TelegramAdapterEnv {
	TELEGRAM_TURNS: { getByName(key: string): { fetch(request: Request): Promise<Response> } };
	TELEGRAM_BOT_TOKEN?: string | SecretsStoreSecret;
	TELEGRAM_WEBHOOK_SECRET?: string | SecretsStoreSecret;
	SUPABASE_URL?: string;
	SUPABASE_SECRET_KEY?: string | SecretsStoreSecret;
	/** Base URL of the deployed Lung web app (e.g. https://app.example.com). */
	APP_BASE_URL?: string;
	/** Optional custom Telegram Bot API base (default https://api.telegram.org). */
	TELEGRAM_API_BASE?: string;
	/** Optional bearer token for manual POST /notify trigger. */
	NOTIFY_BEARER_TOKEN?: string | SecretsStoreSecret;
	/** Optional service secret (e.g. LIVEKIT_API_SECRET) for calling /v1/commands/send_chat on behalf of linked operators. */
	GATEWAY_SERVICE_SECRET?: string | SecretsStoreSecret;
	LIVEKIT_API_SECRET?: string | SecretsStoreSecret;
}

let commandsSynced = false;

async function ensureBotCommandsSynced(apiBase: string, botToken: string): Promise<void> {
	if (commandsSynced) return;
	commandsSynced = true;
	await tgApi(apiBase, botToken, 'setMyCommands', {
		commands: [
			{ command: 'steward', description: 'Live fleet status or ask the steward' },
			{ command: 'help', description: 'Show available commands' },
			{ command: 'whoami', description: 'Show your Telegram ID and link status' }
		]
	}).catch(() => {
		commandsSynced = false;
	});
}

async function readSecret(v: string | SecretsStoreSecret | undefined): Promise<string> {
	if (!v) return '';
	if (typeof v === 'string') return v.trim();
	return (await v.get()).trim();
}

function timingSafeEqual(a: string, b: string): boolean {
	if (a.length !== b.length) return false;
	let diff = 0;
	for (let i = 0; i < a.length; i++) diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
	return diff === 0;
}

async function callSupaRpc(
	supaUrl: string,
	supaKey: string,
	fn: string,
	body: Record<string, unknown>,
	fx: typeof fetch = fetch
): Promise<{ ok: boolean; data: unknown }> {
	const res = await fx(`${supaUrl.replace(/\/+$/, '')}/rest/v1/rpc/${fn}`, {
		method: 'POST',
		headers: {
			apikey: supaKey,
			authorization: `Bearer ${supaKey}`,
			'content-type': 'application/json'
		},
		body: JSON.stringify(body)
	});
	const data = await res.json().catch(() => null);
	return { ok: res.ok, data };
}

async function tgApi(
	apiBase: string,
	botToken: string,
	method: string,
	payload: Record<string, unknown>,
	fx: typeof fetch = fetch
): Promise<{ ok: boolean; result?: Record<string, unknown>; description?: string }> {
	const res = await fx(`${apiBase.replace(/\/+$/, '')}/bot${botToken}/${method}`, {
		method: 'POST',
		headers: { 'content-type': 'application/json' },
		body: JSON.stringify(payload)
	});
	const j = (await res.json().catch(() => ({ ok: false }))) as {
		ok?: boolean;
		result?: Record<string, unknown>;
		description?: string;
	};
	return { ok: Boolean(j.ok), result: j.result, description: j.description };
}


function escapeHtml(s: string): string {
  return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

/** Convert standard Markdown (headings, bold, italic, inline code, fenced code blocks, tables) into safe Telegram HTML. */
function markdownToTelegramHtml(md: string): string {
  const codeBlocks: string[] = [];
  let text = md.replace(/```[a-zA-Z0-9_-]*\n([\s\S]*?)```/g, (_m, code: string) => {
    const idx = codeBlocks.length;
    codeBlocks.push(`<pre>${escapeHtml(code.replace(/\n$/, ""))}</pre>`);
    return `\x00CB${idx}\x00`;
  });

  // Render markdown tables as aligned <pre> blocks so they stay readable on mobile
  text = text.replace(/(?:^\|.+\|\s*$\n?){2,}/gm, (tbl: string) => {
    const idx = codeBlocks.length;
    codeBlocks.push(`<pre>${escapeHtml(tbl.trim())}</pre>`);
    return `\x00CB${idx}\x00\n`;
  });

  text = escapeHtml(text);

  // Inline code
  const inlineCodes: string[] = [];
  text = text.replace(/`([^`\n]+)`/g, (_m, code: string) => {
    const idx = inlineCodes.length;
    inlineCodes.push(`<code>${code}</code>`);
    return `\x00IC${idx}\x00`;
  });

  // Headings (# .. ######) -> bold line
  text = text.replace(/^#{1,6}\s+(.+)$/gm, "<b>$1</b>");
  // Bold (**text**)
  text = text.replace(/\*\*(.+?)\*\*/g, "<b>$1</b>");
  // Italic (*text*)
  text = text.replace(/(^|[^\w*])\*([^\s*][^*]*?)\*(?!\w)/g, "$1<i>$2</i>");
  // Links [label](url)
  text = text.replace(/\[([^\]]+)\]\((https?:\/\/[^)\s]+)\)/g, '<a href="$2">$1</a>');

  text = text.replace(/\x00IC(\d+)\x00/g, (_m, i: string) => inlineCodes[Number(i)] ?? "");
  text = text.replace(/\x00CB(\d+)\x00/g, (_m, i: string) => codeBlocks[Number(i)] ?? "");
  return text;
}

function escMd(s: string): string {
	return s.replace(/[_*[\]()~`>#+\-=|{}.!]/g, '\\$&');
}


function extractRichText(rm: unknown): string {
  if (!rm || typeof rm !== "object") return "";
  const obj = rm as { markdown?: unknown; text?: unknown; blocks?: unknown[] };
  if (typeof obj.markdown === "string" && obj.markdown.trim()) return obj.markdown.trim();
  if (typeof obj.text === "string" && obj.text.trim()) return obj.text.trim();
  if (Array.isArray(obj.blocks)) {
    const parts: string[] = [];
    for (const b of obj.blocks) {
      if (!b || typeof b !== "object") continue;
      const blk = b as { text?: unknown; items?: unknown[]; cells?: unknown[][] };
      if (typeof blk.text === "string" && blk.text.trim()) parts.push(blk.text.trim());
      if (Array.isArray(blk.items)) {
        for (const it of blk.items) {
          if (it && typeof it === "object" && typeof (it as { text?: unknown }).text === "string") {
            parts.push(String((it as { text: string }).text));
          }
        }
      }
      if (Array.isArray(blk.cells)) {
        for (const row of blk.cells) {
          if (Array.isArray(row)) {
            parts.push(row.map((c) => (c && typeof c === "object" && typeof (c as { text?: unknown }).text === "string" ? (c as { text: string }).text : "")).filter(Boolean).join(" | "));
          }
        }
      }
    }
    return parts.join("\n").trim();
  }
  return "";
}

function messageTextOf(msg: { text?: string; caption?: string; rich_message?: unknown } | undefined): string {
  if (!msg) return "";
  if (typeof msg.text === "string" && msg.text.trim()) return msg.text.trim();
  if (typeof msg.caption === "string" && msg.caption.trim()) return msg.caption.trim();
  return extractRichText(msg.rich_message);
}

interface TelegramUpdate {
	message?: Part;
	callback_query?: {
		id: string;
		from: { id: number; username?: string };
		message?: { message_id: number; chat: { id: number }; text?: string };
		data?: string;
	};
}

interface LinkedPrincipal {
	linked: boolean;
	principal_id?: string;
	tenant_id?: string;
	display_name?: string;
	email?: string;
	external_chat_id?: string;
	roles?: Array<{ scope_id: string; scope_slug: string; role: string }>;
}

function isFleetOperator(p: LinkedPrincipal): boolean {
	return (p.roles ?? []).some((r) => r.role === 'owner' || r.role === 'admin' || r.role === 'operator');
}

async function handleStewardCommand(
	question: string,
	images: string[],
	msg: NonNullable<TelegramUpdate['message']>,
	p: LinkedPrincipal,
	env: TelegramAdapterEnv,
	supaUrl: string,
	supaKey: string,
	botToken: string,
	apiBase: string,
	appBase: string,
	threadOpt: Record<string, unknown>
): Promise<void> {
	if (!isFleetOperator(p)) {
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			text: '`/steward` requires an owner, admin, or operator role\.',
			parse_mode: 'MarkdownV2'
		});
		return;
	}

	await tgApi(apiBase, botToken, 'sendChatAction', {
		chat_id: msg.chat.id,
		...threadOpt,
		action: 'typing'
	});

	// Pull live fleet snapshot (today + goals + open asks) directly from Supabase RPCs
	const [todayRes, goalsRes, decRes] = await Promise.all([
		callSupaRpc(supaUrl, supaKey, 'lung_gateway_view', { p_view: 'today.v1', p_params: {} }),
		callSupaRpc(supaUrl, supaKey, 'lung_gateway_view', { p_view: 'goals.v1', p_params: {} }),
		callSupaRpc(supaUrl, supaKey, 'lung_gateway_view', { p_view: 'decisions.v1', p_params: {} })
	]);

	const today = (todayRes.data ?? {}) as Record<string, unknown>;
	const kpis = (today.kpis ?? {}) as Record<string, unknown>;
	const fleet = (kpis.fleet ?? {}) as Record<string, unknown>;
	const fin = (kpis.finished_24h ?? {}) as Record<string, unknown>;
	const inFlight = Array.isArray(today.in_flight) ? (today.in_flight as Array<Record<string, unknown>>) : [];
	const decData = (decRes.data ?? {}) as Record<string, unknown>;
	const openAsks = Array.isArray(decData.open_asks) ? (decData.open_asks as Array<Record<string, unknown>>) : [];

	const goalsData = (goalsRes.data ?? {}) as Record<string, unknown>;
	const goals = Array.isArray(goalsData.goals) ? (goalsData.goals as Array<Record<string, unknown>>) : [];

	// If no question was supplied (bare `/steward`), return a crisp live fleet summary immediately
	if (!question.trim()) {
		const lines: string[] = [
			`### Fleet Status (${String(fleet.status ?? 'unknown')})`,
			'',
			`| Metric | Value |`,
			`|---|---|`,
			`| Active workers | ${String(fleet.active ?? 0)} / ${String(fleet.total_slots ?? '?')} |`,
			`| Last 24h | ${String(fin.landed ?? 0)} landed · ${String(fin.blocked ?? 0)} blocked |`,
			`| 24h Spend | ${String(kpis.spend_24h_usd ?? '$0.00')} |`,
			`| Open Asks | ${openAsks.length} |`
		];
		if (inFlight.length > 0) {
			lines.push('', '**In Flight:**');
			for (const w of inFlight.slice(0, 8)) {
				lines.push(`- \`${String(w.host ?? '?')}\` · \`${String(w.item ?? '?')}\``);
			}
		}
		if (openAsks.length > 0) {
			lines.push('', '**Needs You:**');
			for (const a of openAsks.slice(0, 6)) {
				lines.push(`- ${String(a.question ?? a.ask_id ?? '')}`);
			}
		}
		lines.push('', `Tip: send \`/steward <question>\` to ask about goals, initiatives, asks, or fleet status.`);
		const md = lines.join('\n');
		const sr = await tgApi(apiBase, botToken, 'sendRichMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			reply_to_message_id: msg.message_id,
			rich_message: { markdown: md }
		});
		if (!sr.ok) {
			await tgApi(apiBase, botToken, 'sendMessage', {
				chat_id: msg.chat.id,
				...threadOpt,
				reply_to_message_id: msg.message_id,
				text: md.slice(0, 4000)
			});
		}
		return;
	}

	// Question supplied: route through the app's unified chat backend with grounded live fleet telemetry context
	if (!appBase) {
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			text: 'Chat backend (APP_BASE_URL) is not configured.'
		});
		return;
	}

	const summaryPayload = {
		fleet: { status: fleet.status, active: fleet.active, total_slots: fleet.total_slots, landed_24h: fin.landed, blocked_24h: fin.blocked, spend_24h_usd: kpis.spend_24h_usd },
		in_flight: inFlight.slice(0, 10),
		open_asks: openAsks.slice(0, 10).map((a) => ({ id: a.ask_id, rank: a.priority_rank, reason: a.reason_code, question: a.question })),
		goals: goals.slice(0, 10).map((g) => ({ slug: g.slug, title: g.title, initiatives: g.initiatives }))
	};
	const groundedPrompt =
		`[STEWARD FLEET QUERY from ${p.display_name || p.email || 'owner'}]\n` +
		`Live fleet snapshot (JSON):\n${JSON.stringify(summaryPayload)}\n\n` +
		`Question: ${question}\n` +
		`Answer concisely and accurately based strictly on the live fleet snapshot above.`;

	const isPrivate = msg.chat.type === 'private';
	const draftId = Math.max(1, (msg.message_id % 1_000_000) + 1);
	let editId: number | null = null;
	if (isPrivate) {
		const dr = await tgApi(apiBase, botToken, 'sendRichMessageDraft', {
			chat_id: msg.chat.id,
			...threadOpt,
			draft_id: draftId,
			rich_message: { markdown: '⏳ Checking live fleet state…' }
		});
		if (!dr.ok) {
			const ph = await tgApi(apiBase, botToken, 'sendMessage', {
				chat_id: msg.chat.id,
				...threadOpt,
				reply_to_message_id: msg.message_id,
				text: '⏳ Checking live fleet state…'
			});
			editId = typeof ph.result?.message_id === 'number' ? ph.result.message_id : null;
		}
	}

	const sessionId = `tg-steward-${Math.abs(msg.chat.id)}-${msg.message_thread_id ?? 0}`;
	const serviceSecret =
		(await readSecret(env.GATEWAY_SERVICE_SECRET)) || (await readSecret(env.LIVEKIT_API_SECRET));

	const useUnifiedSteward = Boolean(serviceSecret && p.email);
	const askRes = useUnifiedSteward
		? await fetch(`${appBase}/v1/commands/send_chat`, {
				method: 'POST',
				headers: {
					'content-type': 'application/json',
					accept: 'text/event-stream',
					authorization: `Bearer ${serviceSecret}`,
					'x-lung-voice-email': p.email ?? ''
				},
				body: JSON.stringify({
					session_id: sessionId,
					steward: 'steward:fleet',
					text: question, images
				})
			})
		: await fetch(`${appBase}/api/ask/sessions/${sessionId}/messages`, {
				method: 'POST',
				headers: { 'content-type': 'application/json' },
				body: JSON.stringify({ text: groundedPrompt, images })
			});
	if (!askRes.ok || !askRes.body) {
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			text: `Could not reach steward backend (HTTP ${askRes.status}).`
		});
		return;
	}

	const reader = askRes.body.getReader();
	const dec = new TextDecoder();
	let buf = '';
	let finalAnswer = '';
	let lastEditMs = 0;
	let lastStatus = '';

	const pushLiveStatus = async (statusText: string) => {
		const clean = statusText.trim().slice(0, 180);
		if (!clean || clean === lastStatus) return;
		const now = Date.now();
		if (now - lastEditMs < 1100) return;
		lastEditMs = now;
		lastStatus = clean;
		const line = `⏳ ${clean}`;
		if (isPrivate && !editId) {
			await tgApi(apiBase, botToken, 'sendRichMessageDraft', {
				chat_id: msg.chat.id,
				...threadOpt,
				draft_id: draftId,
				rich_message: { markdown: line }
			});
		} else if (editId) {
			await tgApi(apiBase, botToken, 'editMessageText', {
				chat_id: msg.chat.id,
				message_id: editId,
				text: line
			});
		}
	};

	while (true) {
		const { done, value } = await reader.read();
		if (done) break;
		buf += dec.decode(value, { stream: true });
		const frames = buf.split('\n\n');
		buf = frames.pop() ?? '';
		for (const frame of frames) {
			const dataLine = frame.split('\n').find((l) => l.startsWith('data:'));
			if (!dataLine) continue;
			try {
				const raw = JSON.parse(dataLine.slice(5).trim()) as Record<string, unknown>;
				const ev =
					raw.event && typeof raw.event === 'object'
						? (raw.event as Record<string, unknown>)
						: raw;
				const kind = typeof ev.kind === 'string' ? ev.kind : '';
				if ((kind === 'status' || kind === 'thinking') && typeof ev.text === 'string') {
					await pushLiveStatus(ev.text);
				} else if (kind === 'toolStart' && typeof ev.tool === 'string') {
					await pushLiveStatus(`Running ${ev.tool}…`);
				} else if (kind === 'assistant' && typeof ev.text === 'string') {
					finalAnswer = ev.text.trim();
				}
			} catch {
				// ignore malformed frame
			}
		}
	}

	const reply = finalAnswer || 'Done, but no reply text was returned.';
	if (editId) {
		await tgApi(apiBase, botToken, 'deleteMessage', { chat_id: msg.chat.id, message_id: editId });
	}
	const sr = await tgApi(apiBase, botToken, 'sendRichMessage', {
		chat_id: msg.chat.id,
		...threadOpt,
		reply_to_message_id: msg.message_id,
		rich_message: { markdown: reply }
	});
	if (!sr.ok) {
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			reply_to_message_id: msg.message_id,
			text: reply.slice(0, 4000)
		});
	}
}

async function handleCallbackQuery(
	cb: NonNullable<TelegramUpdate['callback_query']>,
	env: TelegramAdapterEnv,
	botToken: string,
	supaUrl: string,
	supaKey: string,
	apiBase: string
): Promise<void> {
	const resolved = await callSupaRpc(supaUrl, supaKey, 'lung_channel_resolve_principal', {
		p_channel_kind: 'telegram',
		p_external_user_id: String(cb.from.id)
	});
	const p = (resolved.data ?? { linked: false }) as LinkedPrincipal;
	if (!p.linked || !p.email) {
		await tgApi(apiBase, botToken, 'answerCallbackQuery', {
			callback_query_id: cb.id,
			text: 'Your Telegram account is not linked to an approved principal.',
			show_alert: true
		});
		return;
	}
	if (!isFleetOperator(p)) {
		await tgApi(apiBase, botToken, 'answerCallbackQuery', {
			callback_query_id: cb.id,
			text: 'Owner, admin, or operator role required.',
			show_alert: true
		});
		return;
	}

	const raw = cb.data ?? '';
	if (!raw.startsWith('ask:')) {
		await tgApi(apiBase, botToken, 'answerCallbackQuery', { callback_query_id: cb.id });
		return;
	}
	const parts = raw.split(':');
	const askId = parts[1] ?? '';
	const choice = parts.slice(2).join(':');
	if (!askId || !choice) {
		await tgApi(apiBase, botToken, 'answerCallbackQuery', {
			callback_query_id: cb.id,
			text: 'Invalid action payload.'
		});
		return;
	}

	const ans = await callSupaRpc(supaUrl, supaKey, 'lung_gateway_answer_ask', {
		p_actor_email: p.email,
		p_ask_id: askId,
		p_choice: choice,
		p_note: `Answered via Telegram by ${p.display_name || p.email}`
	});
	if (!ans.ok) {
		await tgApi(apiBase, botToken, 'answerCallbackQuery', {
			callback_query_id: cb.id,
			text: 'Could not record decision (may already be answered).',
			show_alert: true
		});
		return;
	}

	await tgApi(apiBase, botToken, 'answerCallbackQuery', {
		callback_query_id: cb.id,
		text: `Recorded: ${choice}`
	});
	if (cb.message) {
		await tgApi(apiBase, botToken, 'editMessageReplyMarkup', {
			chat_id: cb.message.chat.id,
			message_id: cb.message.message_id,
			reply_markup: { inline_keyboard: [] }
		});
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: cb.message.chat.id,
			reply_to_message_id: cb.message.message_id,
			text: `Recorded decision *${escMd(choice)}* by ${escMd(p.display_name || p.email)}\\.`,
			parse_mode: 'MarkdownV2'
		});
	}
}

async function handleTextMessage(
	{first: msg, text, files}: Turn,
	env: TelegramAdapterEnv,
	botToken: string,
	supaUrl: string,
	supaKey: string,
	apiBase: string
): Promise<void> {
	const fromId = msg.from?.id;
	if (!fromId || !text) return;
	const threadOpt = msg.message_thread_id ? { message_thread_id: msg.message_thread_id } : {};

	// `/whoami` always returns the numeric Telegram user ID so an owner can link it in Users & Roles
	if (text === '/whoami' || text === '/start') {
		const resolved = await callSupaRpc(supaUrl, supaKey, 'lung_channel_resolve_principal', {
			p_channel_kind: 'telegram',
			p_external_user_id: String(fromId)
		});
		const p = (resolved.data ?? { linked: false }) as LinkedPrincipal;
		const statusLine = p.linked
			? `Linked as *${escMd(p.display_name || p.email || 'principal')}*\\.`
			: `Not linked yet\\. Ask an owner to link Telegram ID \`${fromId}\` in Users & Roles\\.`;
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			text: `Your Telegram User ID: \`${fromId}\`\nChat ID: \`${msg.chat.id}\`\n${statusLine}`,
			parse_mode: 'MarkdownV2'
		});
		return;
	}

	const resolved = await callSupaRpc(supaUrl, supaKey, 'lung_channel_resolve_principal', {
		p_channel_kind: 'telegram',
		p_external_user_id: String(fromId)
	});
	const p = (resolved.data ?? { linked: false }) as LinkedPrincipal;
	if (!p.linked) {
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			text: `Your Telegram account (\`${fromId}\`) is not linked to an approved principal yet\\. Run /whoami and ask an owner to link your ID\\.`,
			parse_mode: 'MarkdownV2'
		});
		return;
	}

	const appBase = (env.APP_BASE_URL ?? '').trim().replace(/\/+$/, '');

	const images = await imagesFor(files, apiBase, botToken);
	// Role-gated `/steward [question]` for owner/admin/operator fleet oversight
	if (text === '/steward' || text.startsWith('/steward ') || text.startsWith('/steward@')) {
		const q = text.replace(/^\/steward(?:@\S+)?\s*/, '').trim();
		await handleStewardCommand(q, images, msg, p, env, supaUrl, supaKey, botToken, apiBase, appBase, threadOpt);
		return;
	}
	if (text === '/help') {
		await ensureBotCommandsSynced(apiBase, botToken);
		const helpMd = [
			'### Available Commands',
			'- Send any message directly to chat with the product assistant.',
			'- `/whoami` — show your Telegram ID and link status.',
			...(isFleetOperator(p)
				? ['- `/steward` — live fleet status, active workers, spend & open asks.', '- `/steward <question>` — ask the fleet steward about goals, initiatives, or asks.']
				: [])
		].join('\n');
		const sr = await tgApi(apiBase, botToken, 'sendRichMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			rich_message: { markdown: helpMd }
		});
		if (!sr.ok) {
			await tgApi(apiBase, botToken, 'sendMessage', { chat_id: msg.chat.id, ...threadOpt, text: helpMd });
		}
		return;
	}
	if (!appBase) {
		await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			text: 'Chat backend (APP_BASE_URL) is not configured.'
		});
		return;
	}

	// 1. Typing indicator + Bot API 10.1 animated sendRichMessageDraft (falls back to placeholder in group chats)
	const isPrivate = msg.chat.type === 'private';
	const draftId = Math.max(1, (msg.message_id % 1_000_000) + 1);
	let editId: number | null = null;
	await tgApi(apiBase, botToken, 'sendChatAction', {
		chat_id: msg.chat.id,
		...threadOpt,
		action: 'typing'
	});
	if (isPrivate) {
		const dr = await tgApi(apiBase, botToken, 'sendRichMessageDraft', {
			chat_id: msg.chat.id,
			...threadOpt,
			draft_id: draftId,
			rich_message: { markdown: '⏳ Checking live context…' }
		});
		if (!dr.ok) {
			const ph = await tgApi(apiBase, botToken, 'sendMessage', {
				chat_id: msg.chat.id,
				...threadOpt,
				reply_to_message_id: msg.message_id,
				text: '⏳ Checking live context…'
			});
			editId = typeof ph.result?.message_id === 'number' ? ph.result.message_id : null;
		}
	} else {
		const ph = await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			reply_to_message_id: msg.message_id,
			text: '⏳ Checking live context…'
		});
		editId = typeof ph.result?.message_id === 'number' ? ph.result.message_id : null;
	}

	// Session ID keyed by Telegram chat + thread so forum threads keep separate conversations
	const sessionId = `tg-${Math.abs(msg.chat.id)}-${msg.message_thread_id ?? 0}`;

	const askRes = await fetch(`${appBase}/api/ask/sessions/${sessionId}/messages`, {
		method: 'POST',
		headers: { 'content-type': 'application/json' },
		body: JSON.stringify({ text, ...(images.length ? {images} : {}) })
	});
	if (!askRes.ok || !askRes.body) {
		if (editId) {
			await tgApi(apiBase, botToken, 'editMessageText', {
				chat_id: msg.chat.id,
				message_id: editId,
				text: `Could not reach chat backend (HTTP ${askRes.status}).`
			});
		}
		return;
	}

	// 2. Consume SSE frames: edit placeholder in place on each `thinking` status line, then replace with final `assistant` answer
	const reader = askRes.body.getReader();
	const dec = new TextDecoder();
	let buf = '';
	let finalAnswer = '';
	let lastEditMs = 0;

	while (true) {
		const { done, value } = await reader.read();
		if (done) break;
		buf += dec.decode(value, { stream: true });
		const frames = buf.split('\n\n');
		buf = frames.pop() ?? '';
		for (const frame of frames) {
			const dataLine = frame
				.split('\n')
				.find((l) => l.startsWith('data:'));
			if (!dataLine) continue;
			let ev: Record<string, unknown>;
			try {
				ev = JSON.parse(dataLine.slice(5).trim()) as Record<string, unknown>;
			} catch {
				continue;
			}
			if ((ev.kind === 'status' || ev.kind === 'thinking') && typeof ev.text === 'string' && ev.text.trim()) {
				const now = Date.now();
				if (now - lastEditMs >= 900) {
					lastEditMs = now;
					if (editId) {
						await tgApi(apiBase, botToken, 'editMessageText', {
							chat_id: msg.chat.id,
							message_id: editId,
							text: `⏳ ${ev.text.trim()}`
						});
					} else if (isPrivate) {
						await tgApi(apiBase, botToken, 'sendRichMessageDraft', {
							chat_id: msg.chat.id,
							...threadOpt,
							draft_id: draftId,
							rich_message: { markdown: `⏳ ${ev.text.trim()}` }
						});
					}
				}
			} else if (ev.kind === 'assistant' && typeof ev.text === 'string') {
				finalAnswer = ev.text.trim();
			} else if (ev.kind === 'turnEnd' && ev.outcome === 'failed' && typeof ev.reason === 'string') {
				finalAnswer = `Sorry, I hit an error: ${ev.reason}`;
			}
		}
	}

	const reply = finalAnswer || 'Done, but no reply text was returned.';
	const richClipped = reply.length > 32000 ? reply.slice(0, 31990) + '\n…' : reply;
	if (editId) {
		await tgApi(apiBase, botToken, 'deleteMessage', { chat_id: msg.chat.id, message_id: editId });
	}
	const rich = await tgApi(apiBase, botToken, 'sendRichMessage', {
		chat_id: msg.chat.id,
		...threadOpt,
		reply_parameters: { message_id: msg.message_id },
		rich_message: { markdown: richClipped }
	});
	if (!rich.ok) {
		const clipped = reply.length > 3800 ? reply.slice(0, 3790) + '\n…' : reply;
		const html = markdownToTelegramHtml(clipped);
		const r = await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: msg.chat.id,
			...threadOpt,
			text: html,
			parse_mode: 'HTML'
		});
		if (!r.ok) {
			await tgApi(apiBase, botToken, 'sendMessage', {
				chat_id: msg.chat.id,
				...threadOpt,
				text: clipped
			});
		}
	}
}

export async function dispatchPendingAskNotices(env: TelegramAdapterEnv): Promise<{ sent: number; failed: number }> {
	const botToken = await readSecret(env.TELEGRAM_BOT_TOKEN);
	const supaUrl = (env.SUPABASE_URL ?? '').trim();
	const supaKey = await readSecret(env.SUPABASE_SECRET_KEY);
	const apiBase = (env.TELEGRAM_API_BASE ?? 'https://api.telegram.org').trim();
	const appBase = (env.APP_BASE_URL ?? '').trim().replace(/\/+$/, '');
	if (!botToken || !supaUrl || !supaKey) return { sent: 0, failed: 0 };

	const res = await callSupaRpc(supaUrl, supaKey, 'lung_channel_pending_ask_notices', {
		p_channel_kind: 'telegram'
	});
	const rows = Array.isArray(res.data)
		? (res.data as Array<{ notification_id: string; ask_id: string; payload: Record<string, unknown> }>)
		: [];

	let sent = 0;
	let failed = 0;
	for (const row of rows) {
		const p = row.payload ?? {};
		const chatId = String(p.external_chat_id ?? '');
		const question = String(p.question ?? 'Open decision');
		const why = String(p.why_yours ?? '');
		const opts = Array.isArray(p.options)
			? (p.options as Array<{ id?: string; label?: string }>)
			: [];
		const keyboard: Array<Array<{ text: string; callback_data?: string; url?: string }>> = [];
		for (const o of opts) {
			if (o.id && o.label) {
				keyboard.push([{ text: o.label.slice(0, 60), callback_data: `ask:${row.ask_id}:${o.id}` }]);
			}
		}
		if (appBase) {
			keyboard.push([{ text: 'Open in App (attach files / deposit secret)', url: `${appBase}/asks/${row.ask_id}` }]);
		}

		const text = [
			`Decision needed:`,
			question,
			why ? `\nWhy yours: ${why}` : ''
		]
			.filter(Boolean)
			.join('\n');

		const out = await tgApi(apiBase, botToken, 'sendMessage', {
			chat_id: chatId,
			text: text.slice(0, 4000),
			reply_markup: keyboard.length > 0 ? { inline_keyboard: keyboard } : undefined
		});
		if (out.ok) {
			sent++;
			await callSupaRpc(supaUrl, supaKey, 'lung_channel_mark_notified', {
				p_notification_id: row.notification_id,
				p_status: 'sent',
				p_external_message_id: out.result?.message_id ? String(out.result.message_id) : null
			});
		} else {
			failed++;
			await callSupaRpc(supaUrl, supaKey, 'lung_channel_mark_notified', {
				p_notification_id: row.notification_id,
				p_status: 'failed',
				p_error: out.description ?? 'telegram_send_failed'
			});
		}
	}
	return { sent, failed };
}

export async function deliverBatch(messages: Part[], env: TelegramAdapterEnv) {
	const token = await readSecret(env.TELEGRAM_BOT_TOKEN);
	const key = await readSecret(env.SUPABASE_SECRET_KEY);
	const base = (env.TELEGRAM_API_BASE ?? 'https://api.telegram.org').trim();
	const url = (env.SUPABASE_URL ?? '').trim();
	if (!token || !key || !url) throw new Error('channel_unconfigured');
	for (const turn of turns(messages, messageTextOf)) {
		try { await handleTextMessage(turn, env, token, url, key, base); }
		catch {
			await tgApi(base, token, 'sendMessage', {chat_id: turn.first.chat.id,
				message_thread_id: turn.first.message_thread_id,
				text: 'I could not process this message or its attachments.'}).catch(() => {});
		}
	}
}

export default {
	async fetch(request: Request, env: TelegramAdapterEnv): Promise<Response> {
		const url = new URL(request.url);
		if (url.pathname === '/healthz') {
			return Response.json({ ok: true, channel: 'telegram' });
		}

		if (url.pathname === '/notify' && request.method === 'POST') {
			const expected = await readSecret(env.NOTIFY_BEARER_TOKEN);
			const auth = request.headers.get('authorization') ?? '';
			const given = auth.startsWith('Bearer ') ? auth.slice(7).trim() : '';
			if (!expected || !timingSafeEqual(given, expected)) {
				return Response.json({ error: 'unauthorized' }, { status: 401 });
			}
			const stats = await dispatchPendingAskNotices(env);
			return Response.json({ ok: true, ...stats });
		}

		if (url.pathname === '/webhook' && request.method === 'POST') {
			const secret = await readSecret(env.TELEGRAM_WEBHOOK_SECRET);
			const headerSecret = request.headers.get('x-telegram-bot-api-secret-token') ?? '';
			if (!secret || !timingSafeEqual(headerSecret, secret)) {
				return Response.json({ error: 'unauthorized' }, { status: 401 });
			}
			const botToken = await readSecret(env.TELEGRAM_BOT_TOKEN);
			const supaUrl = (env.SUPABASE_URL ?? '').trim();
			const supaKey = await readSecret(env.SUPABASE_SECRET_KEY);
			const apiBase = (env.TELEGRAM_API_BASE ?? 'https://api.telegram.org').trim();
			if (!botToken || !supaUrl || !supaKey) {
				return Response.json({ error: 'channel_unconfigured' }, { status: 503 });
			}
			const update = (await request.json().catch(() => null)) as TelegramUpdate | null;
			if (!update) return Response.json({ ok: true });
			if (update.callback_query) {
				await handleCallbackQuery(update.callback_query, env, botToken, supaUrl, supaKey, apiBase);
			} else if (update.message && accepts(update.message)) {
				if (!env.TELEGRAM_TURNS) return Response.json({error:'batch_store_unconfigured'}, {status:503});
				return env.TELEGRAM_TURNS.getByName(scope(update.message)).fetch(new Request('https://turn.local/message', {
					method:'POST', body:JSON.stringify(update.message)
				}));
			}
			return Response.json({ ok: true });
		}

		return Response.json({ error: 'not_found' }, { status: 404 });
	},

	async scheduled(_event: unknown, env: TelegramAdapterEnv): Promise<void> {
		const botToken = await readSecret(env.TELEGRAM_BOT_TOKEN);
		const apiBase = (env.TELEGRAM_API_BASE ?? 'https://api.telegram.org').trim();
		if (botToken) await ensureBotCommandsSynced(apiBase, botToken);
		await dispatchPendingAskNotices(env);
	}
};
