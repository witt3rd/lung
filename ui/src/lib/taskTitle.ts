const MAX_TITLE_CHARS = 110;

export function shortTaskTitle(raw: string | null | undefined, maxChars = MAX_TITLE_CHARS): string {
  const src = (raw ?? "").trim();
  if (!src) return "";
  const firstLine = src.split(/\r?\n/, 1)[0] ?? "";
  const itemIdx = firstLine.indexOf("ITEM:");
  const clean = (itemIdx >= 0 ? firstLine.slice(0, itemIdx) : firstLine).trim();
  const text = clean || firstLine.trim() || src;
  if (text.length <= maxChars) return text;
  const limit = Math.max(1, maxChars - 1);
  let cut = text.slice(0, limit);
  const lastSpace = cut.lastIndexOf(" ");
  if (lastSpace > 0) {
    cut = cut.slice(0, lastSpace);
  }
  cut = cut.replace(/[,;:\-\s]+$/, "");
  return `${(cut || text.slice(0, limit)).trimEnd()}…`;
}

export function taskPromptBody(rawPrompt: string | null | undefined, fallbackTitle?: string | null): string {
  const src = (rawPrompt ?? "").trim();
  if (src) {
    const discIdx = src.indexOf("WORK DISCIPLINE:");
    const stripped = (discIdx >= 0 ? src.slice(0, discIdx) : src).trim();
    return stripped || src;
  }
  return taskBriefBody(fallbackTitle);
}

export function taskBriefBody(raw: string | null | undefined): string {
  const src = (raw ?? "").trim();
  if (!src) return "";

  const itemIdx = src.indexOf("ITEM:");
  let body: string;
  if (itemIdx >= 0) {
    body = src.slice(itemIdx + "ITEM:".length).trim();
  } else {
    const nlIdx = src.search(/\r?\n/);
    if (nlIdx >= 0) {
      body = src.slice(nlIdx).trim();
    } else {
      body = "";
    }
  }

  if (!body) return "";

  const discIdx = body.indexOf("WORK DISCIPLINE:");
  if (discIdx >= 0) {
    body = body.slice(0, discIdx).trim();
  }

  return body;
}

/** Return the full untruncated task headline (stripping only ITEM: / trailing prompt blocks, never cutting with …). */
export function fullTaskTitle(raw: string | null | undefined): string {
  const src = (raw ?? "").trim();
  if (!src) return "";
  const firstLine = src.split(/\r?\n/, 1)[0] ?? "";
  const itemIdx = firstLine.indexOf("ITEM:");
  const clean = (itemIdx >= 0 ? firstLine.slice(0, itemIdx) : firstLine).trim();
  return clean || firstLine.trim() || src;
}
