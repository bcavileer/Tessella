import { packScene } from './packing';
import { countVisibleTiles, generateFlatGeometryAsync, SceneGeometry, withAdaptivePeriodicPadding } from '@/tilings/scene/visible-geometry';
import { RenderOptions } from '@/tilings/scene/state';
import { TilingType } from '@/tilings/generate/types';
import { encodeGeometry } from './geometry-transfer';
import '@/lean/browser';

interface GeometryRequest {
  type: TilingType;
  options: RenderOptions;
  width: number;
  height: number;
  measure: boolean;
  gridDedup: boolean;
  includeScene?: boolean;
  padX?: number;
  padY?: number;
  sceneOnly?: boolean;
}

self.addEventListener('message', async (event: MessageEvent<GeometryRequest>) => {
  try {
    const { type, options, width, height, measure, gridDedup, includeScene, padX, padY, sceneOnly } = event.data;
    const generationStart = measure ? performance.now() : 0;
    const generated = await withAdaptivePeriodicPadding(
      type, options, padX ?? width * 0.75, padY ?? height * 0.75,
      (x, y) => generateFlatGeometryAsync(type, options, width, height, x, y),
    );
    const source = generated.value;
    const scene: SceneGeometry[] | null = includeScene ? [] : null;
    if (scene) source.forEach((geometry) => scene.push(geometry));
    const geometrySource = scene ?? source;
    const packingStart = measure ? performance.now() : 0;
    const origin = scene?.length ? scene[0].tile.center : undefined;
    const composite = type === 'penrose' && options.patternParams?.penroseType !== 'P1';
    const packingOptions = composite
      ? { ...options, renderStyle: { ...options.renderStyle, gridVisible: false } }
      : options;
    const packed = sceneOnly ? null : packScene(geometrySource, packingOptions, gridDedup, origin);
    const timings = measure ? {
      generationEpoch: performance.timeOrigin + generationStart,
      generationMs: packingStart - generationStart,
      packingEpoch: performance.timeOrigin + packingStart,
      packingMs: performance.now() - packingStart,
      visibleTiles: countVisibleTiles(geometrySource, options, width, height),
      sentEpoch: performance.timeOrigin + performance.now(),
    } : null;
    const geometry = scene ? encodeGeometry(scene) : null;
    self.postMessage({ packed, tileCount: geometrySource.length, timings, geometry,
      padX: generated.padX, padY: generated.padY }, {
      transfer: [
        ...(packed ? [packed.vertices.buffer, packed.edges.buffer, packed.chunkBounds.buffer, packed.chunkRanges.buffer] : []),
        ...(geometry ? [geometry.values.buffer] : []),
      ],
    });
  } catch (error) {
    self.postMessage({ error: error instanceof Error ? error.message : String(error) });
  }
});
