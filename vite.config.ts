import { defineConfig } from "vite";
import react from "@vitejs/plugin-react";
import path from "path";
import { mkdir, writeFile } from "node:fs/promises";

function benchmarkRecorder() {
  return {
    name: "tessella-benchmark-recorder",
    configureServer(server: import("vite").ViteDevServer) {
      server.middlewares.use("/__tessella_bench", async (request, response) => {
        if (request.method !== "POST") {
          response.statusCode = 405;
          response.end("Method not allowed");
          return;
        }
        try {
          const chunks: Buffer[] = [];
          let bytes = 0;
          for await (const chunk of request) {
            const buffer = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
            bytes += buffer.length;
            if (bytes > 10_000_000) throw new Error("Benchmark result exceeds 10 MB");
            chunks.push(buffer);
          }
          const result = JSON.parse(Buffer.concat(chunks).toString("utf8"));
          const directory = path.resolve(import.meta.dirname, "tmp", "bench-results");
          await mkdir(directory, { recursive: true });
          const filename = `tessella-${new Date().toISOString().replace(/[:.]/g, "-")}.json`;
          await writeFile(path.join(directory, filename), `${JSON.stringify(result, null, 2)}\n`);
          response.setHeader("Content-Type", "application/json");
          response.end(JSON.stringify({ path: `tmp/bench-results/${filename}` }));
        } catch (error) {
          response.statusCode = 400;
          response.setHeader("Content-Type", "application/json");
          response.end(JSON.stringify({ error: error instanceof Error ? error.message : String(error) }));
        }
      });
    },
  };
}

export default defineConfig({
  plugins: [react(), benchmarkRecorder()],
  // Set BASE_PATH for sub-path deploys (e.g. GitHub Pages: /Tessella/).
  base: process.env.BASE_PATH || "/",
  resolve: {
    alias: {
      "@": path.resolve(import.meta.dirname, "client", "src"),
      "@assets": path.resolve(import.meta.dirname, "attached_assets"),
    },
  },
  root: path.resolve(import.meta.dirname, "client"),
  build: {
    outDir: path.resolve(import.meta.dirname, "dist/public"),
    emptyOutDir: true,
  },
  server: {
    port: 5000,
    fs: {
      strict: true,
      deny: ["**/.*"],
    },
  },
});
