import { PatternParameters, Point, Tile } from '@/types/tiling';
import { Bounds, boundsIntersect, bbox, makeTile } from './geometry';
import { TilingEntry } from './types';
import { adaptiveTileSize, AMMANN_MAX_LINES } from './detail';

/**
 * Ammann–Beenker octagonal quasicrystal tiling via de Bruijn's multigrid
 * method: four grids of parallel lines at 45° to each other are dualized —
 * every line intersection corresponds to one tile (a square for perpendicular
 * grids, a 45° rhombus otherwise). This produces an exact, aperiodic,
 * edge-to-edge tiling and is naturally viewport-boundable.
 */

const DIRS: Point[] = [0, 1, 2, 3].map((k) => ({
  x: Math.cos((k * Math.PI) / 4),
  y: Math.sin((k * Math.PI) / 4),
}));

// Generic grid offsets; slightly perturbed to avoid degenerate triple
// intersections.
const GAMMA = [0.1801, 0.2204, 0.3403, 0.2602];

function generate(bounds: Bounds, tileSize: number, _params: PatternParameters, detailBounds = bounds): Tile[] {
  // Work in units of the tile edge length. The dual map roughly doubles
  // distances (sum of projections over 4 unit directions), so the grid-space
  // region needed is about half the world-space region.
  const spanX = (detailBounds.maxX - detailBounds.minX) / 2;
  const spanY = (detailBounds.maxY - detailBounds.minY) / 2;
  const span = Math.max(spanX, spanY);
  // Degrade gracefully at extreme zoom-outs by enlarging tiles.
  const s = adaptiveTileSize(tileSize, span / AMMANN_MAX_LINES);

  const region = {
    minX: bounds.minX / (2 * s) - 2,
    maxX: bounds.maxX / (2 * s) + 2,
    minY: bounds.minY / (2 * s) - 2,
    maxY: bounds.maxY / (2 * s) + 2,
  };
  const corners: Point[] = [
    { x: region.minX, y: region.minY },
    { x: region.maxX, y: region.minY },
    { x: region.maxX, y: region.maxY },
    { x: region.minX, y: region.maxY },
  ];

  // Integer line ranges per grid covering the region.
  const ranges = DIRS.map((e, k) => {
    let min = Infinity;
    let max = -Infinity;
    for (const c of corners) {
      const v = c.x * e.x + c.y * e.y - GAMMA[k];
      min = Math.min(min, v);
      max = Math.max(max, v);
    }
    return { from: Math.floor(min) - 1, to: Math.ceil(max) + 1 };
  });

  const tiles: Tile[] = [];
  for (let k = 0; k < 4; k++) {
    for (let l = k + 1; l < 4; l++) {
      const ek = DIRS[k];
      const el = DIRS[l];
      const det = ek.x * el.y - ek.y * el.x;
      const isSquare = (l - k) % 4 === 2;
      for (let n = ranges[k].from; n <= ranges[k].to; n++) {
        for (let m = ranges[l].from; m <= ranges[l].to; m++) {
          // Intersection of line x·ek = n + γk with x·el = m + γl.
          const rk = n + GAMMA[k];
          const rl = m + GAMMA[l];
          const x = (rk * el.y - rl * ek.y) / det;
          const y = (rl * ek.x - rk * el.x) / det;
          if (
            x < region.minX || x > region.maxX ||
            y < region.minY || y > region.maxY
          ) {
            continue;
          }
          // Dualize: K_j = ceil(x·e_j − γ_j) for the other grids.
          let base = { x: 0, y: 0 };
          for (let j = 0; j < 4; j++) {
            if (j === k || j === l) continue;
            const kj = Math.ceil(x * DIRS[j].x + y * DIRS[j].y - GAMMA[j]);
            base = { x: base.x + kj * DIRS[j].x, y: base.y + kj * DIRS[j].y };
          }
          const v0: Point = {
            x: (base.x + n * ek.x + m * el.x) * s,
            y: (base.y + n * ek.y + m * el.y) * s,
          };
          const vertices: Point[] = [
            v0,
            { x: v0.x + ek.x * s, y: v0.y + ek.y * s },
            { x: v0.x + (ek.x + el.x) * s, y: v0.y + (ek.y + el.y) * s },
            { x: v0.x + el.x * s, y: v0.y + el.y * s },
          ];
          const tile = makeTile(vertices, isSquare ? 0 : 1);
          if (boundsIntersect(bbox(vertices), bounds)) {
            tiles.push(tile);
          }
        }
      }
    }
  }
  return tiles;
}

export const ammannBeenkerTiling: TilingEntry = {
  id: 'ammann-beenker',
  name: 'Ammann-Beenker',
  notation: 'Octagonal',
  category: 'Non-Periodic',
  periodic: false,
  symmetryGroup: '8-fold',
  description:
    'An aperiodic tiling of squares and 45° rhombi with eight-fold symmetry, generated exactly by de Bruijn\u2019s multigrid method.',
  controls: [],
  generate,
};
