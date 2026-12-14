import { initWasm, Resvg } from '@resvg/resvg-wasm';
import resvgWasm from '@resvg/resvg-wasm/index_bg.wasm';
import coreWasm from '../generated/lean-native/tessella-core.wasm';
import { encode as encodeJpeg } from 'jpeg-js';
import { instantiateNativeCore, NativeGeneratorLimitError, setNativeCoreLoader } from '../client/src/lib/native/lean-native';
import { readPermalink } from '../client/src/lib/permalink';
import { renderTilingSvg } from '../client/src/lib/tilings/tiling-svg';
import { renderRotation } from '../client/src/lib/tilings/tiling-algorithms';
import { inspectTiling } from '../client/src/lib/tilings/inspection';

setNativeCoreLoader(() => instantiateNativeCore(coreWasm, { maxPeriodicCells: 100_000 }));

interface Env {
  RATE_LIMITER: { limit(options: { key: string }): Promise<{ success: boolean }> };
}

const parameters = new Set([
  'format', 'width', 'height', 'tiling', 'zoom', 'panX', 'panY',
  'colorScheme', 'customPalette', 'motion', 'renderStyle', 'showGridLines',
  'tileSize', 'rotation', 'tileSpacing',
  'truncationLevel', 'triangleType', 'hexOrientation', 'penroseType',
  'iterations', 'snubChirality', 'ammannConstruction', 'phasonX', 'phasonY',
]);
const inspectionParameters = new Set([
  'tiling', 'width', 'height', 'tileSize', 'truncationLevel', 'triangleType',
  'hexOrientation', 'penroseType', 'iterations', 'snubChirality', 'ammannConstruction', 'phasonX', 'phasonY',
]);
let initialized: Promise<void> | undefined;

function initialize(): Promise<void> {
  if (!initialized) {
    initialized = initWasm(resvgWasm);
  }
  return initialized;
}

function error(message: string, status: number): Response {
  return Response.json({ error: message }, { status });
}

function rasterize(svg: string, png: boolean): Uint8Array {
  const renderer = new Resvg(svg);
  try {
    const image = renderer.render();
    try {
      return png ? image.asPng() : image.pixels;
    } finally {
      image.free();
    }
  } finally {
    renderer.free();
  }
}

export default {
  async fetch(request: Request, env: Env, ctx: ExecutionContext): Promise<Response> {
    const url = new URL(request.url);
    const inspection = url.pathname === '/inspect';
    if (!inspection && url.pathname !== '/wallpaper') return error('Not found', 404);
    if (request.method !== 'GET') return error('Only GET is supported', 405);

    const ip = request.headers.get('CF-Connecting-IP');
    if (!ip) return error('Client address is unavailable', 400);
    if (!(await env.RATE_LIMITER.limit({ key: ip })).success) return error('Rate limit exceeded', 429);

    const allowedParameters = inspection ? inspectionParameters : parameters;
    for (const [key] of url.searchParams) {
      if (!allowedParameters.has(key) || url.searchParams.getAll(key).length !== 1) {
        return error(`Unknown or repeated parameter: ${key}`, 400);
      }
    }

    if (inspection) {
      const { state, invalid } = readPermalink(url.search);
      if (invalid.length) return error(`Invalid parameters: ${invalid.join(', ')}`, 400);
      const width = Number(url.searchParams.get('width') ?? '320');
      const height = Number(url.searchParams.get('height') ?? '240');
      if (
        !Number.isFinite(width) || !Number.isFinite(height) ||
        width < 10 || height < 10 || width > 500 || height > 500
      ) {
        return error('Inspection width and height must be between 10 and 500 world units', 400);
      }
      const area = width * height;
      const densityFactor = state.currentTiling === 'penrose'
        ? 12
        : state.currentTiling === 'ammann-beenker' ? 5 : 6;
      if (area / (state.tileSize ** 2) * densityFactor > 10_000) {
        return error('Inspection settings exceed the geometry budget', 400);
      }

      const cache = await caches.open('tessella-wallpaper');
      const cached = await cache.match(request);
      if (cached) return cached;
      try {
        const report = await inspectTiling(
          state.currentTiling,
          { minX: -width / 2, minY: -height / 2, maxX: width / 2, maxY: height / 2 },
          state.tileSize,
          state.patternParams,
          128
        );
        const response = new Response(JSON.stringify(report), {
          headers: {
            'Content-Type': 'application/json; charset=utf-8',
            'Cache-Control': 'public, max-age=3600',
            'X-Content-Type-Options': 'nosniff',
          },
        });
        ctx.waitUntil(cache.put(request, response.clone()));
        return response;
      } catch (cause) {
        if (cause instanceof RangeError) return error(cause.message, 400);
        console.error('Geometry inspection failed', cause);
        return error('Geometry inspection failed', 500);
      }
    }

    const format = url.searchParams.get('format') ?? 'png';
    const width = Number(url.searchParams.get('width') ?? '1920');
    const height = Number(url.searchParams.get('height') ?? '1080');
    if (!['svg', 'png', 'jpeg'].includes(format)) return error('format must be svg, png, or jpeg', 400);
    if (!Number.isInteger(width) || !Number.isInteger(height) ||
        width < 1 || height < 1 || width > 3840 || height > 3840 || width * height > 3840 * 2160) {
      return error('Invalid dimensions; maximum area is 3840 × 2160', 400);
    }
    const link = readPermalink(url.search);
    const state = { ...link.state, renderStyle: { ...link.state.renderStyle } };
    const invalid = [...link.invalid];
    if (url.searchParams.has('tileSpacing')) {
      const spacing = Number(url.searchParams.get('tileSpacing'));
      if (!Number.isFinite(spacing) || spacing < 0 || spacing > 0.4) {
        return error('tileSpacing must be between 0 and 0.4', 400);
      }
      state.renderStyle.groutWidth = spacing;
    }
    if (url.searchParams.has('showGridLines')) {
      const visible = url.searchParams.get('showGridLines');
      if (visible !== 'true' && visible !== 'false') {
        return error('showGridLines must be true or false', 400);
      }
      state.renderStyle.gridVisible = visible === 'true';
    }
    if (invalid.length) return error(`Invalid parameters: ${invalid.join(', ')}`, 400);
    const angle = renderRotation(state) * Math.PI / 180;
    const worldWidth = state.motion.rotate ? Math.hypot(width, height) / state.zoomLevel
      : (Math.abs(width * Math.cos(angle)) + Math.abs(height * Math.sin(angle))) / state.zoomLevel;
    const worldHeight = state.motion.rotate ? worldWidth
      : (Math.abs(width * Math.sin(angle)) + Math.abs(height * Math.cos(angle))) / state.zoomLevel;
    if (worldWidth * worldHeight / (state.tileSize ** 2) > 50000 ||
        Math.abs(state.panX) > 10000 || Math.abs(state.panY) > 10000) {
      return error('Settings exceed the rendering budget', 400);
    }

    const cache = await caches.open('tessella-wallpaper');
    const cached = await cache.match(request);
    if (cached) return cached;

    try {
      const svg = await renderTilingSvg(state.currentTiling, state, width, height);
      let body: BodyInit;
      let contentType: string;
      if (format === 'svg') {
        body = svg;
        contentType = 'image/svg+xml';
      } else {
        await initialize();
        if (format === 'png') {
          body = rasterize(svg, true) as BodyInit;
          contentType = 'image/png';
        } else {
          const pixels = rasterize(svg, false);
          body = encodeJpeg({ data: pixels, width, height }, 90).data as BodyInit;
          contentType = 'image/jpeg';
        }
      }
      const response = new Response(body, {
        headers: {
          'Content-Type': contentType,
          'Cache-Control': 'public, max-age=3600',
          'X-Content-Type-Options': 'nosniff',
        },
      });
      ctx.waitUntil(cache.put(request, response.clone()));
      return response;
    } catch (cause) {
      if (cause instanceof NativeGeneratorLimitError) return error(cause.message, 400);
      console.error('Wallpaper rendering failed', cause);
      return error('Wallpaper rendering failed', 500);
    }
  },
};
