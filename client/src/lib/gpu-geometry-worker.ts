import { packScene } from './gpu-renderer';
import { countVisibleTiles, generateGeometry, RenderOptions } from './tiling-algorithms';
import { TilingType } from '@/types/tiling';

interface GeometryRequest {
  type: TilingType;
  options: RenderOptions;
  width: number;
  height: number;
  measure: boolean;
  gridDedup: boolean;
}

self.addEventListener('message', (event: MessageEvent<GeometryRequest>) => {
  const { type, options, width, height, measure, gridDedup } = event.data;
  const generationStart = measure ? performance.now() : 0;
  const scene = generateGeometry(type, options, width, height, width * 0.75, height * 0.75);
  const packingStart = measure ? performance.now() : 0;
  const packed = packScene(scene, options, gridDedup);
  const timings = measure ? {
    generationEpoch: performance.timeOrigin + generationStart,
    generationMs: packingStart - generationStart,
    packingEpoch: performance.timeOrigin + packingStart,
    packingMs: performance.now() - packingStart,
    visibleTiles: countVisibleTiles(scene, options, width, height),
    sentEpoch: performance.timeOrigin + performance.now(),
  } : null;
  self.postMessage({ packed, tileCount: scene.length, timings }, {
    transfer: [packed.vertices.buffer, packed.edges.buffer, packed.chunkBounds.buffer, packed.chunkRanges.buffer],
  });
});
