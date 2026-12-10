import { packScene } from './gpu-renderer';
import { countVisibleTiles, generateGeometryAsync, RenderOptions } from './tiling-algorithms';
import { TilingType } from '@/types/tiling';
import { encodeGeometry } from './geometry-transfer';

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
    const scene = await generateGeometryAsync(
      type, options, width, height, padX ?? width * 0.75, padY ?? height * 0.75,
    );
    const packingStart = measure ? performance.now() : 0;
    const origin = includeScene && scene.length ? scene[0].tile.center : undefined;
    const composite = type === 'penrose' && options.patternParams?.penroseType !== 'P1';
    const packingOptions = composite
      ? { ...options, renderStyle: { ...options.renderStyle, gridVisible: false } }
      : options;
    const packed = sceneOnly ? null : packScene(scene, packingOptions, gridDedup, origin);
    const timings = measure ? {
      generationEpoch: performance.timeOrigin + generationStart,
      generationMs: packingStart - generationStart,
      packingEpoch: performance.timeOrigin + packingStart,
      packingMs: performance.now() - packingStart,
      visibleTiles: countVisibleTiles(scene, options, width, height),
      sentEpoch: performance.timeOrigin + performance.now(),
    } : null;
    const geometry = includeScene ? encodeGeometry(scene) : null;
    self.postMessage({ packed, tileCount: scene.length, timings, geometry }, {
      transfer: [
        ...(packed ? [packed.vertices.buffer, packed.edges.buffer, packed.chunkBounds.buffer, packed.chunkRanges.buffer] : []),
        ...(geometry ? [geometry.values.buffer] : []),
      ],
    });
  } catch (error) {
    self.postMessage({ error: error instanceof Error ? error.message : String(error) });
  }
});
