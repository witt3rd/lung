/**
 * Generic Lung LAN Telegram Long-Polling Adapter (`cloud/channels/telegram/lan-poller.ts`).
 *
 * Runs locally on any operator host (zero inbound ports, zero webhook/tunnel needed):
 * 1. Long-polls Telegram `getUpdates` outbound.
 * 2. Resolves `from.id` -> `lung.channel_links` -> active `lung.principals` via local `psql` (fail-closed).
 * 3. Multi-project routing:
 *    - `/project <slug>` sets the active project for this chat/thread (`fleet`, or any slug from `LUNG_PROJECTS` / `lung.projects`).
 *    - `/steward <project> <question>` asks that project's steward directly (`steward:<project>`).
 *    - `/new` starts a fresh session for the current chat/thread.
 *    - Plain messages go to the active project's steward (default `steward:fleet` = portfolio-wide view across all projects).
 * 4. Calls the local Lung gateway (`LUNG_GATEWAY_URL`, default `http://127.0.0.1:8787`) `/v1/commands/send_chat`
 *    and streams live status updates via `/v1/views/chat-session.v1`, editing ONE Telegram message in place with
 *    typing indicator + clean status lines (`⏳ Querying the live fleet database…`) and replacing it with the final reply.
 * 5. Polls `public.lung_channel_pending_ask_notices('telegram')` every 30s to push new open asks with inline buttons
 *    and handles inline button callbacks via `POST /v1/commands/answer_ask`.
 */

import { spawn } from "node:child_process";
import { accepts, imagesFor, quietMs, scope, turns, type Part, type Turn } from './src/turn.ts';

const BOT_TOKEN = (process.env.TELEGRAM_BOT_TOKEN ?? "").trim();
const API_BASE = (process.env.TELEGRAM_API_BASE ?? "https://api.telegram.org").trim().replace(/\/+$/, "");
const GATEWAY_URL = (process.env.LUNG_GATEWAY_URL ?? "http://127.0.0.1:8787").trim().replace(/\/+$/, "");
const UI_BASE_URL = (process.env.LUNG_UI_BASE_URL ?? "").trim().replace(/\/+$/, "");
const DEFAULT_PROJECT = (process.env.LUNG_DEFAULT_PROJECT ?? "fleet").trim();
const OPENROUTER_API_KEY = (process.env.OPENROUTER_API_KEY ?? "").trim();
const FAST_STATUS_MODEL = (process.env.LUNG_FAST_STATUS_MODEL ?? "deepseek/deepseek-v4.1-flash-1017").trim();

if (!BOT_TOKEN) {
  console.error("telegram-lan-poller: TELEGRAM_BOT_TOKEN is required");
  process.exit(2);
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

interface TgResult {
  ok: boolean;
  result?: unknown;
  description?: string;
}

async function tg(method: string, payload: Record<string, unknown>, timeoutMs = 40_000): Promise<TgResult> {
  const ac = new AbortController();
  const t = setTimeout(() => ac.abort(), timeoutMs);
  try {
    const res = await fetch(`${API_BASE}/bot${BOT_TOKEN}/${method}`, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify(payload),
      signal: ac.signal,
    });
    const j = (await res.json().catch(() => ({ ok: false }))) as TgResult;
    return j;
  } catch (e) {
    return { ok: false, description: String(e) };
  } finally {
    clearTimeout(t);
  }
}

async function psqlJson(sql: string, vars: Array<[string, string]> = []): Promise<unknown> {
  // Pass SQL on stdin so psql interpolates `-v` variables (`:'uid'`, etc.); `-c` disables variable interpolation.
  const args = ["-X", "-qtA", "-v", "ON_ERROR_STOP=1"];
  for (const [k, v] of vars) args.push("-v", `${k}=${v}`);
  return new Promise((resolve, reject) => {
    const child = spawn("psql", args, { stdio: ["pipe", "pipe", "pipe"] });
    let out = "";
    let err = "";
    child.stdout.on("data", (d) => (out += String(d)));
    child.stderr.on("data", (d) => (err += String(d)));
    child.on("error", reject);
    child.on("close", (code) => {
      if (code !== 0) return reject(new Error(err.trim() || `psql exit ${code}`));
      const trimmed = out.trim();
      try {
        resolve(trimmed ? JSON.parse(trimmed) : null);
      } catch (e) {
        reject(e);
      }
    });
    child.stdin.end(sql.endsWith(";") ? `${sql}
` : `${sql};
`);
  });
}

interface LinkedPrincipal {
  linked: boolean;
  principal_id?: string;
  display_name?: string;
  email?: string;
}

async function resolvePrincipal(tgUserId: number): Promise<LinkedPrincipal> {
  try {
    const out = await psqlJson("select public.lung_channel_resolve_principal('telegram', :'uid')::text", [
      ["uid", String(tgUserId)],
    ]);
    return (out as LinkedPrincipal) ?? { linked: false };
  } catch {
    return { linked: false };
  }
}

async function activeProjects(): Promise<string[]> {
  try {
    const out = await psqlJson(
      "select coalesce(jsonb_agg(slug order by slug), '[]'::jsonb)::text from lung.scopes where status='active' and kind in ('project','shared_lib')",
    );
    return Array.isArray(out) ? out.map(String) : [];
  } catch {
    return (process.env.LUNG_PROJECTS ?? "")
      .split(",")
      .map((x) => x.trim())
      .filter(Boolean);
  }
}

// Per-(chat, thread) active project and session nonce
const projectByKey = new Map<string, string>();
const sessionGenByKey = new Map<string, number>();

function keyOf(chatId: number, threadId?: number): string {
  return `${Math.abs(chatId)}-${threadId ?? 0}`;
}

function sessionIdOf(chatId: number, threadId: number | undefined, project: string): string {
  const k = keyOf(chatId, threadId);
  const gen = sessionGenByKey.get(k) ?? 1;
  return `tg-${project.replace(/[^a-z0-9-]/gi, "").toLowerCase()}-${k}-${gen}`;
}

function latestStreamStatus(events: Array<Record<string, unknown>>, turnNum: number): { seq: number; line: string } {
  const turnEvs = events.filter((e) => Number(e.turn ?? 0) === turnNum);
  for (let i = turnEvs.length - 1; i >= 0; i--) {
    const e = turnEvs[i];
    if ((e.kind === "status" || e.kind === "thinking") && typeof e.text === "string" && e.text.trim() && e.text.trim().length <= 120) {
      return { seq: Number(e.seq ?? 0), line: e.text.trim() };
    }
  }
  return { seq: 0, line: "Working on your question…" };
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

interface TgUpdate {
  update_id: number;
  message?: Part;
  callback_query?: {
    id: string;
    from: { id: number };
    message?: { message_id: number; chat: { id: number } };
    data?: string;
  };
}

async function handleCallback(cb: NonNullable<TgUpdate["callback_query"]>): Promise<void> {
  const p = await resolvePrincipal(cb.from.id);
  if (!p.linked || !p.email) {
    await tg("answerCallbackQuery", {
      callback_query_id: cb.id,
      text: "Your Telegram account is not linked to an approved principal.",
      show_alert: true,
    });
    return;
  }
  const raw = cb.data ?? "";
  if (!raw.startsWith("ask:")) {
    await tg("answerCallbackQuery", { callback_query_id: cb.id });
    return;
  }
  const parts = raw.split(":");
  const askId = parts[1] ?? "";
  const choice = parts.slice(2).join(":");
  const res = await fetch(`${GATEWAY_URL}/v1/commands/answer_ask`, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({
      ask_id: askId,
      choice,
      note: `Answered via Telegram by ${p.display_name || p.email}`,
    }),
  });
  if (!res.ok) {
    await tg("answerCallbackQuery", {
      callback_query_id: cb.id,
      text: "Could not record decision (may already be answered).",
      show_alert: true,
    });
    return;
  }
  await tg("answerCallbackQuery", { callback_query_id: cb.id, text: `Recorded: ${choice}` });
  if (cb.message) {
    await tg("editMessageReplyMarkup", {
      chat_id: cb.message.chat.id,
      message_id: cb.message.message_id,
      reply_markup: { inline_keyboard: [] },
    });
    await tg("sendMessage", {
      chat_id: cb.message.chat.id,
      reply_to_message_id: cb.message.message_id,
      text: `Recorded decision "${choice}" by ${p.display_name || p.email}.`,
    });
  }
}

async function handleMessage({first: msg, text: rawText, files}: Turn): Promise<void> {
  const fromId = msg.from?.id;
  if (!fromId || !rawText) return;
  const threadOpt = msg.message_thread_id ? { message_thread_id: msg.message_thread_id } : {};
  const k = keyOf(msg.chat.id, msg.message_thread_id);

  if (rawText === "/whoami" || rawText === "/start") {
    const p = await resolvePrincipal(fromId);
    const projs = await activeProjects();
    const cur = projectByKey.get(k) ?? DEFAULT_PROJECT;
    const status = p.linked
      ? `Linked as ${p.display_name || p.email}. Active steward: steward:${cur}.\nProjects: fleet, ${projs.join(", ")}\nUse /project <name> to switch, or /steward <project> <question>.`
      : `Not linked yet. Ask an owner to link Telegram ID ${fromId} in Users & Roles.`;
    await tg("sendMessage", {
      chat_id: msg.chat.id,
      ...threadOpt,
      text: `Telegram User ID: ${fromId}\nChat ID: ${msg.chat.id}\n${status}`,
    });
    return;
  }

  const p = await resolvePrincipal(fromId);
  if (!p.linked) {
    await tg("sendMessage", {
      chat_id: msg.chat.id,
      ...threadOpt,
      text: `Your Telegram account (${fromId}) is not linked. Run /whoami and link your ID in Users & Roles.`,
    });
    return;
  }

  if (rawText === "/new") {
    sessionGenByKey.set(k, (sessionGenByKey.get(k) ?? 1) + 1);
    const cur = projectByKey.get(k) ?? DEFAULT_PROJECT;
    await tg("sendMessage", {
      chat_id: msg.chat.id,
      ...threadOpt,
      text: `Started a fresh conversation with steward:${cur}.`,
    });
    return;
  }

  if (rawText.startsWith("/project")) {
    const arg = rawText.replace(/^\/project(?:@\S+)?\s*/, "").trim().toLowerCase();
    const projs = await activeProjects();
    const allowed = ["fleet", ...projs];
    if (!arg) {
      const cur = projectByKey.get(k) ?? DEFAULT_PROJECT;
      await tg("sendMessage", {
        chat_id: msg.chat.id,
        ...threadOpt,
        text: `Active steward: steward:${cur}\nAvailable: ${allowed.join(", ")}\nUsage: /project <name>`,
      });
      return;
    }
    if (!allowed.includes(arg)) {
      await tg("sendMessage", {
        chat_id: msg.chat.id,
        ...threadOpt,
        text: `Unknown project "${arg}". Available: ${allowed.join(", ")}`,
      });
      return;
    }
    projectByKey.set(k, arg);
    await tg("sendMessage", {
      chat_id: msg.chat.id,
      ...threadOpt,
      text: `Switched this chat to steward:${arg}.`,
    });
    return;
  }

  let targetProject = projectByKey.get(k) ?? DEFAULT_PROJECT;
  let prompt = rawText;

  if (rawText.startsWith("/steward")) {
    const rest = rawText.replace(/^\/steward(?:@\S+)?\s*/, "").trim();
    const projs = await activeProjects();
    const allowed = new Set(["fleet", ...projs]);
    const firstSpace = rest.indexOf(" ");
    if (firstSpace > 0) {
      const cand = rest.slice(0, firstSpace).toLowerCase();
      if (allowed.has(cand)) {
        targetProject = cand;
        prompt = rest.slice(firstSpace + 1).trim();
      } else {
        prompt = rest;
      }
    } else if (rest) {
      prompt = rest;
    } else {
      await tg("sendMessage", {
        chat_id: msg.chat.id,
        ...threadOpt,
        text: `Usage: /steward [project] <question>\nProjects: fleet, ${projs.join(", ")}`,
      });
      return;
    }
  }

  const images = await imagesFor(files, API_BASE, BOT_TOKEN);
  const steward = `steward:${targetProject}`;
  const sessionId = sessionIdOf(msg.chat.id, msg.message_thread_id, targetProject);

  const isPrivate = msg.chat.type === "private";
  const draftId = Math.max(1, (msg.message_id % 1_000_000) + 1);
  let editId: number | null = null;

  await tg("sendChatAction", { chat_id: msg.chat.id, ...threadOpt, action: "typing" });
  if (isPrivate) {
    const dr = await tg("sendRichMessageDraft", {
      chat_id: msg.chat.id,
      ...threadOpt,
      draft_id: draftId,
      rich_message: { markdown: `⏳ *${steward}* — Working on your question…` },
    });
    if (!dr.ok) {
      const ph = await tg("sendMessage", {
        chat_id: msg.chat.id,
        ...threadOpt,
        reply_to_message_id: msg.message_id,
        text: `⏳ [${steward}] Working on your question…`,
      });
      editId = ph.ok && ph.result && typeof (ph.result as { message_id?: number }).message_id === "number"
        ? (ph.result as { message_id: number }).message_id
        : null;
    }
  } else {
    const ph = await tg("sendMessage", {
      chat_id: msg.chat.id,
      ...threadOpt,
      reply_to_message_id: msg.message_id,
      text: `⏳ [${steward}] Working on your question…`,
    });
    editId = ph.ok && ph.result && typeof (ph.result as { message_id?: number }).message_id === "number"
      ? (ph.result as { message_id: number }).message_id
      : null;
  }

  // Send turn to local gateway
  const sendRes = await fetch(`${GATEWAY_URL}/v1/commands/send_chat`, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({
      session_id: sessionId,
      steward,
      project: targetProject === "fleet" ? null : targetProject,
      text: prompt,
      ...(images.length ? {images} : {}),
    }),
  });
  if (!sendRes.ok) {
    const errTxt = await sendRes.text().catch(() => "");
    await tg("sendMessage", {
      chat_id: msg.chat.id,
      ...threadOpt,
      text: `Could not start steward turn (HTTP ${sendRes.status}): ${errTxt.slice(0, 200)}`,
    });
    return;
  }

  // Poll chat.v1 until turn finishes, streaming live animated drafts via sendRichMessageDraft!
  let lastSummarizedSeq = 0;
  let lastStatus = "";
  let lastEditMs = 0;
  let finalReply = "";
  let targetTurn = 0;

  for (let i = 0; ; i++) {
    await new Promise((r) => setTimeout(r, 1500));
    const pollRes = await fetch(
      `${GATEWAY_URL}/v1/views/chat.v1?session_id=${encodeURIComponent(sessionId)}`,
    );
    if (!pollRes.ok) continue;
    const body = (await pollRes.json().catch(() => null)) as {
      data?: { status?: string; events?: Array<Record<string, unknown>> };
    } | null;
    const events = body?.data?.events ?? [];
    const inFlight = body?.data?.status === "in_flight";
    if (events.length > 0) {
      targetTurn = Math.max(targetTurn, ...events.map((e) => Number(e.turn ?? 0)));
    }
    const latestSeq = events.length > 0 ? Number(events[events.length - 1].seq ?? 0) : 0;
    if (inFlight && latestSeq > lastSummarizedSeq && Date.now() - lastEditMs >= 2000) {
      const { seq, line } = latestStreamStatus(events, targetTurn);
      if (seq > 0) lastSummarizedSeq = seq;
      if (line && line !== lastStatus) {
        lastStatus = line;
        lastEditMs = Date.now();
        await tg("sendChatAction", { chat_id: msg.chat.id, ...threadOpt, action: "typing" });
        if (editId) {
          await tg("editMessageText", {
            chat_id: msg.chat.id,
            message_id: editId,
            text: `⏳ [${steward}] ${line}`,
          });
        } else if (isPrivate) {
          await tg("sendRichMessageDraft", {
            chat_id: msg.chat.id,
            ...threadOpt,
            draft_id: draftId,
            rich_message: { markdown: `⏳ *${steward}* — ${line}` },
          });
        }
      }
    }
    const turnEvs = events.filter((e) => Number(e.turn ?? 0) === targetTurn);
    const hasEnd = turnEvs.some((e) => e.kind === "turnEnd" || e.kind === "refusal");
    if (!inFlight && (hasEnd || i >= 4)) {
      const assistants = turnEvs.filter((e) => e.kind === "assistant" && typeof e.text === "string");
      const lastA = assistants.at(-1);
      const refusal = turnEvs.find((e) => e.kind === "refusal");
      if (lastA && typeof lastA.text === "string") {
        finalReply = lastA.text.trim();
      } else if (refusal && typeof refusal.reason === "string") {
        finalReply = `Steward refused: ${refusal.reason}`;
      }
      break;
    }
  }

  const outText = finalReply || `[${steward}] Turn finished without a text reply.`;
  const richClipped = outText.length > 32000 ? outText.slice(0, 31990) + "\n…" : outText;

  // Persist final full GitHub Flavored Markdown (headings, native tables, lists, code) via Bot API 10.1 sendRichMessage!
  if (editId) {
    await tg("deleteMessage", { chat_id: msg.chat.id, message_id: editId });
  }
  const rich = await tg("sendRichMessage", {
    chat_id: msg.chat.id,
    ...threadOpt,
    reply_parameters: { message_id: msg.message_id },
    rich_message: { markdown: richClipped },
  });
  if (!rich.ok) {
    const clipped = outText.length > 3800 ? outText.slice(0, 3790) + "\n…" : outText;
    const html = markdownToTelegramHtml(clipped);
    const r = await tg("sendMessage", { chat_id: msg.chat.id, ...threadOpt, text: html, parse_mode: "HTML" });
    if (!r.ok) await tg("sendMessage", { chat_id: msg.chat.id, ...threadOpt, text: clipped });
  }
}

async function pollOutboundAsks(): Promise<void> {
  try {
    const rows = (await psqlJson("select public.lung_channel_pending_ask_notices('telegram')::text")) as Array<{
      notification_id: string;
      ask_id: string;
      payload: Record<string, unknown>;
    }> | null;
    if (!Array.isArray(rows) || rows.length === 0) return;
    for (const row of rows) {
      const p = row.payload ?? {};
      const chatId = String(p.external_chat_id ?? "");
      const question = String(p.question ?? "Open decision");
      const why = String(p.why_yours ?? "");
      const opts = Array.isArray(p.options) ? (p.options as Array<{ id?: string; label?: string }>) : [];
      const keyboard: Array<Array<{ text: string; callback_data?: string; url?: string }>> = [];
      for (const o of opts) {
        if (o.id && o.label) keyboard.push([{ text: o.label.slice(0, 60), callback_data: `ask:${row.ask_id}:${o.id}` }]);
      }
      if (UI_BASE_URL) {
        keyboard.push([{ text: "Open Fleet UI", url: UI_BASE_URL }]);
      }
      const text = ["Decision needed (LAN Fleet):", question, why ? `\nWhy yours: ${why}` : ""].filter(Boolean).join("\n");
      const sent = await tg("sendMessage", {
        chat_id: chatId,
        text: text.slice(0, 4000),
        reply_markup: keyboard.length > 0 ? { inline_keyboard: keyboard } : undefined,
      });
      await psqlJson(
        "select public.lung_channel_mark_notified(:'nid'::uuid, :'st', nullif(:'mid',''), :'err')::text",
        [
          ["nid", row.notification_id],
          ["st", sent.ok ? "sent" : "failed"],
          ["mid", sent.ok && sent.result && (sent.result as { message_id?: number }).message_id ? String((sent.result as { message_id: number }).message_id) : ""],
          ["err", sent.ok ? "" : sent.description ?? "send_failed"],
        ],
      );
    }
  } catch (e) {
    console.error("pollOutboundAsks error:", e);
  }
}

const bursts = new Map<string, {parts: Part[]; timer: ReturnType<typeof setTimeout>}>();
const sending = new Map<string, Promise<void>>();
function enqueue(msg: Part) {
  const key = scope(msg);
  const previous = bursts.get(key);
  if (previous) clearTimeout(previous.timer);
  const parts = previous?.parts ?? [];
  parts.push(msg);
  const timer = setTimeout(() => {
    bursts.delete(key);
    const dialog = keyOf(msg.chat.id, msg.message_thread_id);
    const job = (sending.get(dialog) ?? Promise.resolve()).then(async () => {
      for (const turn of turns(parts, messageTextOf)) {
        try { await handleMessage(turn); }
        catch {
          await tg('sendMessage', {chat_id: msg.chat.id, message_thread_id: msg.message_thread_id,
            text: 'I could not process this message or its attachments.'}).catch(() => {});
        }
      }
    }).finally(() => { if (sending.get(dialog) === job) sending.delete(dialog); });
    sending.set(dialog, job);
  }, quietMs);
  bursts.set(key, {parts, timer});
}

async function main(): Promise<void> {
  console.log(`telegram-lan-poller starting (gateway=${GATEWAY_URL}, default_project=${DEFAULT_PROJECT})`);
  // Clear any leftover webhook so getUpdates works cleanly
  await tg("deleteWebhook", { drop_pending_updates: false });

  setInterval(() => {
    void pollOutboundAsks();
  }, 30_000);
  void pollOutboundAsks();

  let offset = 0;
  while (true) {
    const res = await tg("getUpdates", { offset, timeout: 25, allowed_updates: ["message", "callback_query"] }, 35_000);
    if (res.ok && Array.isArray(res.result)) {
      for (const u of res.result as TgUpdate[]) {
        if (u.update_id < offset) continue;
        offset = u.update_id + 1;
        if (u.callback_query) {
          void handleCallback(u.callback_query);
        } else if (u.message && accepts(u.message)) {
          enqueue(u.message);
        }
      }
    } else {
      await new Promise((r) => setTimeout(r, 3000));
    }
  }
}

void main();
