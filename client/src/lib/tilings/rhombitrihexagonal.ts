import { Point, Tile } from '@/types/tiling';
import { Bounds, bbox, boundsIntersect, makeTile } from './geometry';
import { TilingEntry } from './types';

const SQRT3 = Math.sqrt(3);
const HEX_VERTICES: Point[] = [
  { x: 1, y: 0 },
  { x: 0.5, y: SQRT3 / 2 },
  { x: -0.5, y: SQRT3 / 2 },
  { x: -1, y: 0 },
  { x: -0.5, y: -SQRT3 / 2 },
  { x: 0.5, y: -SQRT3 / 2 },
];

function add(a: Point, b: Point): Point {
  return { x: a.x + b.x, y: a.y + b.y };
}

function subtract(a: Point, b: Point): Point {
  return { x: a.x - b.x, y: a.y - b.y };
}

function rotateClockwise(p: Point): Point {
  return { x: p.y, y: -p.x };
}

function scale(p: Point, factor: number): Point {
  return { x: p.x * factor, y: p.y * factor };
}

function squareOn(a: Point, b: Point): Tile {
  const offset = rotateClockwise(subtract(b, a));
  return makeTile([b, a, add(a, offset), add(b, offset)], 1);
}

function triangleAt(index: number): Tile {
  const current = HEX_VERTICES[index];
  const previous = HEX_VERTICES[(index + 5) % 6];
  const next = HEX_VERTICES[(index + 1) % 6];
  return makeTile([
    current,
    add(current, rotateClockwise(subtract(current, previous))),
    add(current, rotateClockwise(subtract(next, current))),
  ], 2);
}

const CELL_TILES: (() => Tile)[] = [
  () => makeTile(HEX_VERTICES.map((point) => ({ ...point })), 0),
  () => squareOn(HEX_VERTICES[0], HEX_VERTICES[1]),
  () => squareOn(HEX_VERTICES[2], HEX_VERTICES[3]),
  () => squareOn(HEX_VERTICES[4], HEX_VERTICES[5]),
  () => triangleAt(0),
  () => triangleAt(1),
];

const LATTICE_U: Point = {
  x: (3 + SQRT3) / 2,
  y: (1 + SQRT3) / 2,
};
const LATTICE_V: Point = {
  x: (-3 - SQRT3) / 2,
  y: (1 + SQRT3) / 2,
};

function latticeCellAt(x: number, y: number, tileSize: number): Point {
  const halfXStep = tileSize * LATTICE_U.x;
  const halfYStep = tileSize * LATTICE_U.y;
  const xIndex = x / halfXStep;
  const yIndex = y / halfYStep;
  return { x: (xIndex + yIndex) / 2, y: (-xIndex + yIndex) / 2 };
}

export function generateRhombitrihexagonal(bounds: Bounds, tileSize: number): Tile[] {
  if (!Number.isFinite(tileSize) || tileSize <= 0) return [];
  const corners = [
    latticeCellAt(bounds.minX, bounds.minY, tileSize),
    latticeCellAt(bounds.maxX, bounds.minY, tileSize),
    latticeCellAt(bounds.maxX, bounds.maxY, tileSize),
    latticeCellAt(bounds.minX, bounds.maxY, tileSize),
  ];
  const minI = Math.floor(Math.min(...corners.map((point) => point.x))) - 1;
  const maxI = Math.ceil(Math.max(...corners.map((point) => point.x))) + 1;
  const minJ = Math.floor(Math.min(...corners.map((point) => point.y))) - 1;
  const maxJ = Math.ceil(Math.max(...corners.map((point) => point.y))) + 1;
  const tiles: Tile[] = [];
  for (let j = minJ; j <= maxJ; j++) {
    for (let i = minI; i <= maxI; i++) {
      const offset = add(scale(LATTICE_U, i), scale(LATTICE_V, j));
      for (const create of CELL_TILES) {
        const tile = create();
        tiles.push(makeTile(
          tile.vertices.map((point) => scale(add(point, offset), tileSize)),
          tile.colorIndex,
        ));
      }
    }
  }
  return tiles.filter((tile) => boundsIntersect(bbox(tile.vertices), bounds));
}

export const rhombitrihexagonalTiling: TilingEntry = {
  id: 'rhombitrihexagonal',
  name: 'Rhombitrihexagonal',
  notation: '3.4.6.4',
  category: 'Semi-Regular',
  periodic: true,
  symmetryGroup: 'p6m',
  description:
    'Triangles, squares and hexagons alternate in a cyclic 3.4.6.4 pattern at every vertex.',
  controls: [],
  generate: generateRhombitrihexagonal,
};
