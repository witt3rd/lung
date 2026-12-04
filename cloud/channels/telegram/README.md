# Lung Telegram Channel Adapter (`cloud/channels/telegram`)

Generic Cloudflare Worker adapter connecting Telegram Bot API to any Lung project:
- **Outbound Ask Notices (`scheduled()` cron):** Polls `public.lung_channel_pending_ask_notices('telegram')` and sends rich ask cards with inline keyboard buttons + deep link to `${APP_BASE_URL}/asks/<id>` for file attachments or write-only secret deposits.
- **Inline Button Callbacks:** Verifies `from.id` via `public.lung_channel_resolve_principal('telegram', id)` (fail-closed) and calls `public.lung_gateway_answer_ask` durably.
- **Live Chat (Steward / Ask):** Sends Telegram `typing` action + a single placeholder message that edits in place (`editMessageText`) with live one-line status updates as SSE `thinking` frames arrive, then replaces it with the final answer (respecting forum `message_thread_id`).

## Setup (3 steps)
1. Create a bot via `@BotFather` and store `TELEGRAM_BOT_TOKEN` + a random `TELEGRAM_WEBHOOK_SECRET` in Cloudflare Secrets Store.
2. Copy `wrangler.jsonc.example` to `wrangler.jsonc`, set `SUPABASE_URL` and `APP_BASE_URL`, and deploy with `wrangler deploy`.
3. Register the webhook:
   ```bash
   curl -X POST "https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/setWebhook" \
     -H "Content-Type: application/json" \
     -d '{"url":"https://<worker-domain>/webhook","secret_token":"<TELEGRAM_WEBHOOK_SECRET>"}'
   ```
4. Send `/whoami` to your bot to get your numeric Telegram ID, then link it to your principal in `lung.channel_links`.
