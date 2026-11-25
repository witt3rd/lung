import { defineConfig } from "vite";
import { svelte } from "@sveltejs/vite-plugin-svelte";

const gatewayTarget = process.env.LUNG_GATEWAY_URL ?? "http://127.0.0.1:8787";

export default defineConfig({
  plugins: [svelte()],
  server: {
    proxy: {
      "/v1": gatewayTarget,
      "/healthz": gatewayTarget,
    },
  },
});
