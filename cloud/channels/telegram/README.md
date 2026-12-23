# Lung Telegram Channel Adapter (`cloud/channels/telegram`)

Generic Cloudflare Worker adapter connecting Telegram Bot API to any Lung project:
- **Outbound Ask Notices (`scheduled()` cron):** Polls `public.lung_channel_pending_ask_notices('telegram')` and sends rich ask cards with inline keyboard buttons + deep link to `${APP_BASE_URL}/asks/<id>` for file attachments or write-only secret deposits.
- **Inline Button Callbacks:** Verifies `from.id` via `public.lung_channel_resolve_principal('telegram', id)` (fail-closed) and calls `public.lung_gateway_answer_ask` durably.
- **Live Chat (Steward / Ask):** Sends Telegram `typing` action + a single placeholder message that edits in place (`editMessageText`) with live one-line status updates as SSE `thinking` frames arrive, then replaces it with the final answer (respecting forum `message_thread_id`).

## Photos, forwards and comments

The LAN poller and webhook collect rapid updates by sender, chat and topic. Telegram provides an album ID but no end-of-selection event for ordinary forwards. After 1.5 seconds of quiet, a burst containing photos or forwarded material becomes one turn, including comments before or after it. Plain text messages remain individual turns. A later comment is a new turn. Forwarded commands are quoted, not executed.

The adapters resolve the sender before downloading. They send the largest photo variant or an image document as an inline data URL in `images`, in message order. Use a vision-capable chat model. A downstream `/api/ask/sessions/.../messages` handler must consume the `images` array alongside `text`; accepting text alone does not enable vision. The shared `send_chat` gateways handle inline images directly. Remote image URLs and local paths are not accepted.

For an existing webhook deployment, change the entry point to `src/worker.ts` and include the `TELEGRAM_TURNS` Durable Object binding and SQLite migration from the example. Each object collects one conversation's pending Telegram references across webhook requests. The LAN poller needs no Cloudflare binding. Neither transport promises exactly-once delivery across a crash during an external send.

## Setup
1. Create a bot via `@BotFather` and store `TELEGRAM_BOT_TOKEN` + a random `TELEGRAM_WEBHOOK_SECRET` in Cloudflare Secrets Store.
2. Copy `wrangler.jsonc.example` to `wrangler.jsonc`, set `SUPABASE_URL` and `APP_BASE_URL`, and deploy with `wrangler deploy`.
3. Register the webhook:
   ```bash
   curl -X POST "https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/setWebhook" \
     -H "Content-Type: application/json" \
     -d '{"url":"https://<worker-domain>/webhook","secret_token":"<TELEGRAM_WEBHOOK_SECRET>"}'
   ```
4. Send `/whoami` to your bot to get your numeric Telegram ID, then link it to your principal in `lung.channel_links`.
