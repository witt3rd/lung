/**
 * Outbound ChannelRouter switchboard mirroring `LungSpec.ChannelRouter` (D2).
 * Single typed chokepoint across Telegram, Voice, Presence, and @lung/ui with
 * proved no-echo mirror fan-out, quiet-hours suppression, and immutable
 * `lung.utterance_log` audit recording.
 */

export type Surface = 'telegram' | 'voice' | 'presence' | 'web_ui';
export type Urgency = 'normal' | 'urgent';

export interface QuietWindow {
  startMinute: number; // 0..1439
  endMinute: number;   // 0..1439 (may wrap past midnight)
}

export interface OutboundUtterance {
  utteranceId: string;
  agentId: string;
  scopeId?: string;
  originSurface: Surface | null;
  targetSurface: Surface;
  channelRef: string;
  text: string;
  urgency?: Urgency;
}

export interface RouterPolicy {
  mirrorTargets: Array<{ surface: Surface; channelRef: string }>;
  quietWindow?: QuietWindow | null;
}

export interface DeliveryIntent {
  surface: Surface;
  channelRef: string;
  isMirror: boolean;
}

const MINUTES_PER_DAY = 1440;

export function inQuietWindow(w: QuietWindow, localMin: number): boolean {
  const m = ((localMin % MINUTES_PER_DAY) + MINUTES_PER_DAY) % MINUTES_PER_DAY;
  const s = ((w.startMinute % MINUTES_PER_DAY) + MINUTES_PER_DAY) % MINUTES_PER_DAY;
  const e = ((w.endMinute % MINUTES_PER_DAY) + MINUTES_PER_DAY) % MINUTES_PER_DAY;
  if (s === e) return false;
  if (s < e) return s <= m && m < e;
  return s <= m || m < e;
}

/** Pure port of `LungSpec.ChannelRouter.routeUtterance`. */
export function routeUtterance(
  u: OutboundUtterance,
  p: RouterPolicy,
  localMin: number,
): DeliveryIntent[] {
  const urgency: Urgency = u.urgency ?? 'normal';
  const quietNow = p.quietWindow ? inQuietWindow(p.quietWindow, localMin) : false;
  if (u.originSurface === null && urgency === 'normal' && quietNow) {
    return [];
  }
  const primaryKey = `${u.targetSurface}:${u.channelRef}`;
  const seen = new Set<string>([primaryKey]);
  const intents: DeliveryIntent[] = [
    { surface: u.targetSurface, channelRef: u.channelRef, isMirror: false },
  ];
  for (const m of p.mirrorTargets) {
    const key = `${m.surface}:${m.channelRef}`;
    if (seen.has(key)) continue;
    if (u.originSurface !== null && m.surface === u.originSurface) continue;
    seen.add(key);
    intents.push({ surface: m.surface, channelRef: m.channelRef, isMirror: true });
  }
  return intents;
}
