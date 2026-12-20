import type { ExtensionAPI } from "@earendil-works/pi-coding-agent";
import { Type } from "typebox";
import { execFile } from "node:child_process";
import { randomBytes } from "node:crypto";
import { realpathSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

const execFileAsync = promisify(execFile);

interface PendingTask {
  itemId: string;
  project: string;
  question: string;
  poolTask: string;
}

function shellEnvSnippet(): string {
  return 'HOME_="${LUNG_HOME:-$HOME/.lung}"; [ ! -r "$HOME_/pool.env" ] || . "$HOME_/pool.env"; export PGHOST="${LUNG_POOL_HOST:-${PGHOST:-}}" PGPORT="${LUNG_POOL_PORT:-${PGPORT:-5432}}" PGDATABASE="${LUNG_POOL_DB:-${PGDATABASE:-lungpool}}" PGUSER="${LUNG_POOL_USER:-${PGUSER:-h_$(hostname -s)}}" PGCONNECT_TIMEOUT="${PGCONNECT_TIMEOUT:-5}"; [ -n "${PGPASSWORD:-}" ] || export PGPASSFILE="${PGPASSFILE:-$HOME_/pool.pgpass}"';
}

async function resolveProjectId(project: string): Promise<string> {
  const cmd = `${shellEnvSnippet()}; \${LUNG_POOL_PSQL:-psql} -XAt -v slug="$1" <<< "select project_id from lung.projects where slug = :'slug' limit 1"`;
  const { stdout } = await execFileAsync("bash", ["-c", cmd, "_", project], { timeout: 15_000 });
  const pid = stdout.trim();
  if (!pid) throw new Error(`Project '${project}' is not enrolled in lung.projects`);
  return pid;
}

async function submitReport(
  poolTask: string,
  project: string,
  projectId: string,
  itemId: string,
  replyInbox: string,
  question: string,
): Promise<void> {
  await execFileAsync(poolTask, ["--report", project, itemId, replyInbox, question], {
    env: { ...process.env, LUNG_PROJECT_ID: projectId },
    timeout: 15_000,
  });
}

async function pollResult(poolTask: string, itemId: string): Promise<string | null> {
  try {
    const { stdout } = await execFileAsync(poolTask, ["--result", itemId], { timeout: 15_000 });
    return stdout.trim() || null;
  } catch (err: unknown) {
    const code = (err as { code?: number }).code;
    if (code === 10) return null; // still running
    throw err;
  }
}

export default function (pi: ExtensionAPI) {
  const pending = new Map<string, PendingTask>();
  let timer: ReturnType<typeof setInterval> | null = null;
  let checking = false;

  const stopTimer = () => {
    if (timer) {
      clearInterval(timer);
      timer = null;
    }
  };

  const ensureTimer = () => {
    if (timer) return;
    timer = setInterval(async () => {
      if (checking || pending.size === 0) return;
      checking = true;
      try {
        for (const [itemId, task] of Array.from(pending.entries())) {
          const raw = await pollResult(task.poolTask, itemId);
          if (raw === null) continue;
          pending.delete(itemId);
          if (pending.size === 0) stopTimer();
          pi.sendMessage(
            {
              customType: "lung-worker-result",
              content:
                `Lung worker finished task \`${itemId}\` for project \`${task.project}\`.\n` +
                `Original question: ${task.question}\n\n` +
                `Outcome JSON:\n\`\`\`json\n${raw}\n\`\`\`\n\n` +
                `Summarize the worker's findings (including source revision/citations or explicit failure reason) for the user.`,
              display: true,
              details: { itemId, project: task.project, raw },
            },
            { triggerTurn: true, deliverAs: "followUp" },
          );
        }
      } catch {
        // Keep pending on transient DB error; next tick will retry.
      } finally {
        checking = false;
      }
    }, 5_000);
  };

  pi.on("session_shutdown", async () => {
    stopTimer();
    pending.clear();
  });

  pi.registerTool({
    name: "lung_ask_worker",
    label: "Ask Lung Worker",
    description:
      "Delegate a read-only question about an enrolled repository to the Lung worker pool. Returns immediately so the conversation can continue; the worker's answer or failure is delivered automatically when complete.",
    parameters: Type.Object({
      question: Type.String({ description: "The question for the Lung worker to investigate in the repository." }),
      project: Type.Optional(
        Type.String({ description: "Enrolled Lung project slug (defaults to current directory name)." }),
      ),
    }),
    async execute(_toolCallId, params, _signal, _onUpdate, ctx) {
      const project = (params.project?.trim() || basename(ctx.cwd)).replace(/[^A-Za-z0-9._-]/g, "");
      if (!project) throw new Error("Could not determine project slug.");
      const lungRoot =
        process.env.LUNG_REPO || resolve(dirname(realpathSync(fileURLToPath(import.meta.url))), "..", "..");
      const poolTask = join(lungRoot, "pool", "task");
      const projectId = await resolveProjectId(project);
      const hex = randomBytes(3).toString("hex");
      const itemId = `ask-${project}-${hex}`;
      const replyInbox = `pi_${randomBytes(4).toString("hex")}`;

      await submitReport(poolTask, project, projectId, itemId, replyInbox, params.question);
      pending.set(itemId, { itemId, project, question: params.question, poolTask });
      ensureTimer();

      return {
        content: [
          {
            type: "text",
            text: `Delegated \`${itemId}\` to the Lung pool for project \`${project}\`. You can continue talking; the worker's result will be delivered automatically when ready.`,
          },
        ],
        details: { itemId, project, projectId, replyInbox },
      };
    },
  });

  pi.registerTool({
    name: "lung_delegate_task",
    label: "Delegate Lung Task",
    description:
      "Delegate a bounded implementation/edit task to the Lung worker pool (via pool/task). The worker implements, verifies, and lands the change; the outcome is delivered automatically when complete.",
    parameters: Type.Object({
      intent: Type.String({ description: "Clear description of the change to implement and land." }),
      done_when: Type.String({ description: "Concrete observable criterion that proves the task is complete." }),
      project: Type.Optional(
        Type.String({ description: "Enrolled Lung project slug (defaults to current directory name)." }),
      ),
      files: Type.Optional(
        Type.String({ description: "Optional comma-separated list of target file paths." }),
      ),
    }),
    async execute(_toolCallId, params, _signal, _onUpdate, ctx) {
      const project = (params.project?.trim() || basename(ctx.cwd)).replace(/[^A-Za-z0-9._-]/g, "");
      if (!project) throw new Error("Could not determine project slug.");
      const lungRoot =
        process.env.LUNG_REPO || resolve(dirname(realpathSync(fileURLToPath(import.meta.url))), "..", "..");
      const poolTask = join(lungRoot, "pool", "task");
      const args = [project, params.intent, "--done-when", params.done_when];
      if (params.files?.trim()) args.push("--files", params.files.trim());

      const { stdout } = await execFileAsync(poolTask, args, { timeout: 15_000 });
      const itemId = stdout.trim();
      if (!itemId) throw new Error("pool/task returned no item id");

      pending.set(itemId, { itemId, project, question: params.intent, poolTask });
      ensureTimer();

      return {
        content: [
          {
            type: "text",
            text: `Delegated task \`${itemId}\` to the Lung pool for project \`${project}\`. You can continue talking; the landed result or failure will be delivered automatically when ready.`,
          },
        ],
        details: { itemId, project },
      };
    },
  });
}
