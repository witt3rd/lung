import { defineConfig } from "vite";
import { svelte } from "@sveltejs/vite-plugin-svelte";

const gatewayTarget = process.env.LUNG_GATEWAY_URL ?? "http://127.0.0.1:8787";
const rawAllowed = (process.env.LUNG_UI_ALLOWED_HOSTS ?? "").trim();
const allowedHosts: true | string[] | undefined =
  rawAllowed === "all" || rawAllowed === "*"
    ? true
    : rawAllowed
      ? rawAllowed.split(",").map((h) => h.trim()).filter(Boolean)
      : undefined;

export default defineConfig({
  plugins: [svelte()],
  server: {
    ...(allowedHosts !== undefined ? { allowedHosts } : {}),
    proxy: {
      "/v1": gatewayTarget,
      "/healthz": gatewayTarget,
    },
  },
});
