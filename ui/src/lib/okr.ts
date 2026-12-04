import type { GoalKeyResult, ItemsCompletionSplit, KeyResultStatus } from "./gateway";

/** Format a raw integer KeyResult value according to its unit (e.g. permille -> %, s -> s). */
export function formatKrValue(value: number, unit: string): string {
  const u = unit.trim();
  if (u === "permille") {
    const pct = Math.round(value / 10);
    return `${pct}%`;
  }
  if (!u) return String(value);
  if (u === "%" || u === "s" || u === "ms" || u === "m" || u === "h") {
    return `${value}${u}`;
  }
  return `${value} ${u}`;
}

/** Format a KeyResult comparator + target compactly (e.g. "<5%", ">=3", "==0"). */
export function formatKrTarget(kr: Pick<GoalKeyResult, "comparator" | "target" | "unit">): string {
  const cmp = kr.comparator === "<=" ? "<" : kr.comparator === ">=" ? ">=" : "=";
  return `${cmp}${formatKrValue(kr.target, kr.unit)}`;
}

/** Map KeyResult status to the monochrome-quiet semantic badge class. */
export function krStatusClass(status: KeyResultStatus): "progress" | "running" | "cost" | "failure" {
  switch (status) {
    case "met":
      return "progress";
    case "on_track":
      return "running";
    case "at_risk":
      return "cost";
    case "red":
      return "failure";
  }
}

/** Compute real completion percentage from landed vs remaining + blocked items (never 100% while blocked > 0). */
export function completionPct(split: ItemsCompletionSplit | null | undefined): number {
  if (!split) return 0;
  const blocked = split.blocked ?? 0;
  const total = split.landed + split.remaining + blocked;
  if (total <= 0) return 0;
  return Math.max(0, Math.min(100, Math.round((split.landed / total) * 100)));
}

/** Format completion counts without trailing percentage ("X done · Y running · Z left [· B blocked]"). */
export function formatCompletionCounts(split: ItemsCompletionSplit | null | undefined): string {
  const done = split?.landed ?? 0;
  const running = split?.running ?? 0;
  const left = split?.left ?? Math.max(0, (split?.remaining ?? 0) - running);
  const blocked = split?.blocked ?? 0;
  const blockedPart = blocked > 0 ? ` · ${blocked} blocked` : "";
  return `${done} done · ${running} running · ${left} left${blockedPart}`;
}

/** Format completion summary matching InitiativeDrawer ("X done · Y running · Z left [· B blocked] (P%)"). */
export function formatCompletionSummary(split: ItemsCompletionSplit | null | undefined): string {
  const pct = completionPct(split);
  return `${formatCompletionCounts(split)} (${pct}%)`;
}

export type NextStepBadgeTone = "insight" | "running" | "queued" | "cost" | "progress" | "failure" | "";

export interface NextStepBadge {
  label: string;
  tone: NextStepBadgeTone;
}

/** Map the closed NextStep enum to a human-readable label and semantic badge tone (never raw snake_case constants). */
export function nextStepBadge(nextStep: string | null | undefined): NextStepBadge | null {
  const s = (nextStep ?? "").trim();
  if (!s || s === "none") return null;
  switch (s) {
    case "plan_items":
      return { label: "Needs plan", tone: "insight" };
    case "dispatch_ready":
      return { label: "Queued", tone: "queued" };
    case "verify_outcome":
      return { label: "In flight", tone: "running" };
    case "wait_for_ask":
      return { label: "Needs decision", tone: "cost" };
    case "wait_for_upstream":
      return { label: "Waiting upstream", tone: "cost" };
    case "close":
      return { label: "Ready to close", tone: "progress" };
    default:
      return { label: s.replace(/_/g, " "), tone: "" };
  }
}

/** Format initiative next_step as a plain human label. */
export function formatNextStep(nextStep: string | null | undefined): string {
  return nextStepBadge(nextStep)?.label ?? "";
}

/** Collapse initiative status + next_step into a single crisp badge (never two redundant badges). */
export function initiativeBadge(
  status: string | null | undefined,
  nextStep: string | null | undefined,
  split?: ItemsCompletionSplit | null,
): NextStepBadge {
  const st = (status ?? "").trim().toLowerCase();
  if (st === "completed" || st === "done") return { label: "Completed", tone: "progress" };
  if (st === "abandoned") return { label: "Abandoned", tone: "" };
  if (st === "paused") return { label: "Paused", tone: "cost" };
  if (st === "proposed") return { label: "Proposed", tone: "insight" };
  if ((split?.running ?? 0) > 0) return { label: "Running", tone: "running" };
  if ((split?.remaining ?? 0) === 0 && (split?.blocked ?? 0) > 0) {
    return { label: "Blocked", tone: "failure" };
  }
  const nb = nextStepBadge(nextStep);
  if (nb) return nb;
  if (st === "blocked") return { label: "Blocked", tone: "failure" };
  if (st === "waiting_decision") return { label: "Needs decision", tone: "cost" };
  return { label: "Active", tone: "running" };
}
