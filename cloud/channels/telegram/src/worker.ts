import { DurableObject } from 'cloudflare:workers';
import { deliverBatch, type TelegramAdapterEnv } from './index.ts';
import { quietMs, type Part } from './turn.ts';
export { default } from './index.ts';

// One object per sender, chat and topic. Webhook requests may arrive in
// different isolates. Retain Telegram references, never tokens or image bytes.
export class TelegramTurns extends DurableObject<TelegramAdapterEnv> {
  async fetch(request: Request) {
    const part = await request.json() as Part;
    const store = this.ctx.storage;
    const last = await store.get<number>('delivered');
    if (last === undefined || part.message_id > last) {
      await store.put(`part:${part.message_id}`, part);
      await store.setAlarm(Date.now() + quietMs);
    }
    return Response.json({ok:true});
  }

  async alarm() {
    const store = this.ctx.storage;
    if (await store.getAlarm() !== null) return;
    const parts = await store.list<Part>({prefix:'part:'});
    if (!parts.size) return;
    const messages = [...parts.values()];
    await deliverBatch(messages, this.env);
    await store.transaction(async tx => {
      await tx.put('delivered', messages.reduce((n, m) => Math.max(n, m.message_id), 0));
      await tx.delete([...parts.keys()]);
    });
  }
}
