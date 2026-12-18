import { defineConfig } from "vite";
import react from "@vitejs/plugin-react";
import path from "path";
import { mkdir, rm, writeFile } from "node:fs/promises";
import { readFileSync } from "node:fs";
import { randomUUID } from "node:crypto";
import { leanNativeAssetsPlugin } from "./vite-native-assets.ts";
import { VitePWA } from "vite-plugin-pwa";
import { katexProsePlugin } from "./vite-katex-prose.ts";

const replitHosts = [
  process.env.REPLIT_DEV_DOMAIN,
  ...(process.env.REPLIT_DOMAINS ?? "").split(","),
].flatMap((host) => host?.trim() ? [host.trim()] : []);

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

function validPerformanceReport(value: unknown): boolean {
  const object = (item: unknown): item is Record<string, unknown> =>
    item !== null && typeof item === "object" && !Array.isArray(item);
  const keys = (item: Record<string, unknown>, expected: string[]) =>
    Object.keys(item).length === expected.length && expected.every((key) => key in item);
  const number = (item: unknown) => typeof item === "number" && Number.isFinite(item) && item >= 0;
  const count = (item: unknown) => number(item) && Number.isSafeInteger(item);
  const text = (item: unknown, limit: number) => typeof item === "string" && item.length <= limit;
  const timing = (item: unknown) => {
    if (!object(item) || !keys(item, ["count", "truncated", "p50Ms", "p95Ms", "p99Ms", "maxMs", "overMs"]) ||
        !count(item.count) || (item.count as number) > 16384 || !count(item.truncated) ||
        !["p50Ms", "p95Ms", "p99Ms", "maxMs"].every((key) => item[key] === null || number(item[key])) ||
        !object(item.overMs) || !keys(item.overMs, ["33.34", "50", "100", "250"])) return false;
    return Object.values(item.overMs).every(count);
  };
  if (!object(value) ||
      !keys(value, ["schema", "kind", "startedAt", "durationMs", "stopReason", "mode", "timingBoundary",
        "environment", "limitations", "capabilities", "intervals", "drawCpu", "events", "droppedEvents", "gpuSamples"]) ||
      value.schema !== 1 || value.kind !== "tessella-interactive-performance" ||
      !text(value.startedAt, 64) || !Number.isFinite(Date.parse(value.startedAt as string)) ||
      !number(value.durationMs) || !["manual", "timeout", "navigation", "checkpoint"].includes(String(value.stopReason)) ||
      !["interactive", "startup"].includes(String(value.mode)) || !text(value.timingBoundary, 256) ||
      !object(value.environment) || !keys(value.environment, ["userAgent", "devicePixelRatio", "appVersion", "build"]) ||
      !text(value.environment.userAgent, 2048) || !number(value.environment.devicePixelRatio) ||
      !text(value.environment.appVersion, 128) || value.environment.build !== "development" ||
      !Array.isArray(value.limitations) || value.limitations.length > 16 ||
      !value.limitations.every((item) => text(item, 512)) ||
      !object(value.capabilities) || !keys(value.capabilities, ["longTasks", "gpuTimestamp"]) ||
      typeof value.capabilities.longTasks !== "boolean" || !text(value.capabilities.gpuTimestamp, 128) ||
      !object(value.intervals) || !keys(value.intervals, ["callbacks", "submissions"]) ||
      !timing(value.intervals.callbacks) || !timing(value.intervals.submissions) || !timing(value.drawCpu) ||
      !count(value.droppedEvents) || !object(value.gpuSamples) ||
      !keys(value.gpuSamples, ["recorded", "skipped", "unsupported", "failed", "incomplete"]) ||
      !Object.values(value.gpuSamples).every(count) ||
      !Array.isArray(value.events) || value.events.length > 2048) return false;
  return value.events.every((event: unknown) => {
    if (!object(event) || Object.keys(event).some((key) => !["atMs", "kind", "durationMs", "detail"].includes(key)) ||
        !number(event.atMs) || !text(event.kind, 128) ||
        (event.durationMs !== undefined && !number(event.durationMs))) return false;
    if (event.detail === undefined) return true;
    if (!object(event.detail) || Object.keys(event.detail).length > 32) return false;
    return Object.entries(event.detail).every(([key, item]) =>
      key.length <= 128 && (item === null || typeof item === "boolean" ||
        (typeof item === "number" && Number.isFinite(item)) || text(item, 32768)));
  });
}

function performanceRecorder() {
  const finishedCaptures = new Set<string>();
  return {
    name: "tessella-performance-recorder",
    configureServer(server: import("vite").ViteDevServer) {
      server.middlewares.use("/__tessella_perf", async (request, response) => {
        if (request.method !== "POST") {
          response.statusCode = 405;
          response.end("Method not allowed");
          return;
        }
        const origin = request.headers.origin;
        let sameHost = false;
        try {
          sameHost = Boolean(origin && new URL(origin).host === request.headers.host);
        } catch {
          sameHost = false;
        }
        if (!sameHost || request.headers["sec-fetch-site"] !== "same-origin" ||
            request.headers["content-type"]?.split(";")[0].trim() !== "application/json") {
          response.statusCode = 403;
          response.end("Same-origin JSON requests only");
          return;
        }
        try {
          const chunks: Buffer[] = [];
          let bytes = 0;
          for await (const chunk of request) {
            const buffer = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
            bytes += buffer.length;
            if (bytes <= 2_000_000) chunks.push(buffer);
          }
          if (bytes > 2_000_000) {
            response.statusCode = 413;
            response.end("Performance report exceeds 2 MB");
            return;
          }
          const result: unknown = JSON.parse(Buffer.concat(chunks).toString("utf8"));
          const query = new URL(request.url ?? "", "http://localhost").searchParams;
          const capture = query.get("capture");
          const checkpoint = query.get("checkpoint") === "1";
          if (!validPerformanceReport(result) ||
              (capture !== null && !/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/.test(capture)) ||
              (checkpoint !== ((result as { stopReason: string }).stopReason === "checkpoint")) ||
              (checkpoint && capture === null)) {
            response.statusCode = 400;
            response.end("Invalid performance report");
            return;
          }
          const directory = path.resolve(import.meta.dirname, "tmp", "performance-reports");
          await mkdir(directory, { recursive: true });
          const checkpointName = capture ? `tessella-checkpoint-${capture}.json` : null;
          if (checkpoint) {
            if (finishedCaptures.has(capture!)) {
              response.statusCode = 409;
              response.end("Capture already finished");
              return;
            }
            await writeFile(path.join(directory, checkpointName!), `${JSON.stringify(result, null, 2)}\n`);
            // The final save may have landed while this checkpoint was being written.
            if (finishedCaptures.has(capture!)) await rm(path.join(directory, checkpointName!), { force: true });
            response.setHeader("Content-Type", "application/json");
            response.end(JSON.stringify({ path: `tmp/performance-reports/${checkpointName}` }));
            return;
          }
          const filename = `tessella-${Date.now()}-${randomUUID()}.json`;
          await writeFile(path.join(directory, filename), `${JSON.stringify(result, null, 2)}\n`, { flag: "wx" });
          if (capture) {
            finishedCaptures.add(capture);
            if (finishedCaptures.size > 256) finishedCaptures.delete(finishedCaptures.values().next().value!);
            await rm(path.join(directory, checkpointName!), { force: true });
          }
          response.setHeader("Content-Type", "application/json");
          response.end(JSON.stringify({ path: `tmp/performance-reports/${filename}` }));
        } catch (error) {
          response.statusCode = error instanceof SyntaxError ? 400 : 500;
          response.end(error instanceof Error ? error.message : String(error));
        }
      });
    },
  };
}

export default defineConfig({
  plugins: [
    react(), katexProsePlugin(import.meta.dirname), benchmarkRecorder(), performanceRecorder(), leanNativeAssetsPlugin(import.meta.dirname),
    VitePWA({
      registerType: "prompt",
      injectRegister: false,
      manifest: false,
      includeAssets: ["manifest.json"],
      workbox: {
        clientsClaim: true,
        skipWaiting: false,
        cleanupOutdatedCaches: true,
        globPatterns: ["**/*.{js,css,html,json,wasm,svg,png,ico,webp,woff2}"],
        globIgnores: ["lean-source/**"],
        maximumFileSizeToCacheInBytes: 5 * 1024 * 1024,
        runtimeCaching: [
          {
            urlPattern: /\/lean-source\/[^/]+\.json$/,
            handler: "StaleWhileRevalidate",
            options: {
              cacheName: "tessella-lean-source",
              expiration: {
                maxEntries: 96,
              },
            },
          },
        ],
      },
    }),
  ],
  define: {
    "import.meta.env.VITE_APP_VERSION": JSON.stringify(
      JSON.parse(readFileSync(path.resolve(import.meta.dirname, "package.json"), "utf8")).version,
    ),
  },
  // Set BASE_PATH for sub-path deploys (e.g. GitHub Pages: /Tessella/).
  base: process.env.BASE_PATH || "/",
  resolve: {
    alias: {
      "@": path.resolve(import.meta.dirname, "app", "src"),
    },
  },
  root: path.resolve(import.meta.dirname, "app"),
  build: {
    outDir: path.resolve(import.meta.dirname, "dist/public"),
    emptyOutDir: true,
    rolldownOptions: {
      output: {
        // Name the lazy Numbers on the Line figure chunks so the bundle budget can find them.
        chunkFileNames: (chunk) =>
          chunk.moduleIds.length > 0 &&
          chunk.moduleIds.every((id) => id.includes("/numbers-on-the-line/instruments/"))
            ? "assets/number-line-[name]-[hash].js"
            : "assets/[name]-[hash].js",
      },
    },
  },
  server: {
    port: 5000,
    allowedHosts: replitHosts,
    fs: {
      strict: true,
      deny: ["**/.*"],
    },
  },
});
