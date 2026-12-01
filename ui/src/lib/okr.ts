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

/** Compute real completion percentage from landed vs remaining items (0 when no items). */
export function completionPct(split: ItemsCompletionSplit | null | undefined): number {
  if (!split) return 0;
  const total = split.landed + split.remaining;
  if (total <= 0) return 0;
  return Math.max(0, Math.min(100, Math.round((split.landed / total) * 100)));
}

/** Format completion summary ("X landed / Y remaining"). */
export function formatCompletionSummary(split: ItemsCompletionSplit | null | undefined): string {
  const landed = split?.landed ?? 0;
  const remaining = split?.remaining ?? 0;
  return `${landed} landed / ${remaining} remaining`;
}

/** Format initiative next_step for display; never surface raw static "plan_items" when real state is known. */
export function formatNextStep(nextStep: string | null | undefined): string {
  const s = (nextStep ?? "").trim();
  if (!s || s === "none") return "";
  switch (s) {
    case "plan_items":
      return "plan items";
    case "dispatch_ready":
      return "dispatch ready";
    case "wait_for_ask":
      return "wait for decision";
    case "wait_for_upstream":
      return "wait for upstream";
    case "verify_outcome":
      return "verify outcome";
    case "close":
      return "ready to close";
    default:
      return s.replace(/_/g, " ");
  }
}
