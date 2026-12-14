import { PatternParameters, TilingType } from '@/types/tiling';
import { TilingEntry } from './types';
import { nativeGeneratorBackend } from './generator-backends';
import { decodeGeneratorBuffer, GeneratorRequest } from './generator-boundary';
import { Bounds } from './geometry';

export type { TilingEntry, ParamControl, TileGenerator } from './types';
export type { Bounds } from './geometry';

type TilingMetadata = Omit<TilingEntry, 'generate'>;

function nativeEntry(metadata: TilingMetadata): TilingEntry {
  return {
    ...metadata,
    async generate(bounds, tileSize, params, detailBounds) {
      const request = generatorRequest(metadata.id, bounds, tileSize, params, detailBounds);
      return decodeGeneratorBuffer(await nativeGeneratorBackend.generate(request), request);
    },
  };
}

/** All available tilings, in sidebar display order. */
export const TILING_REGISTRY: TilingEntry[] = [
  nativeEntry({
    id: 'square',
    name: 'Square Tiling',
    notation: '4.4.4.4',
    category: 'Regular',
    periodic: true,
    symmetryGroup: 'p4m',
    description: 'The simplest regular tiling, where four squares meet at each vertex.',
    controls: [],
  }),
  nativeEntry({
    id: 'triangular',
    name: 'Triangular Tiling',
    notation: '3.3.3.3.3.3',
    category: 'Regular',
    periodic: true,
    symmetryGroup: (params) => params.triangleType === 'isosceles' ? 'cmm' :
      params.triangleType === 'scalene' ? 'p2' : 'p6m',
    description:
      'A regular tiling of triangles. Equilateral is the classic form; any triangle shape tiles the plane when paired with its 180° rotation.',
    controls: [
      {
        kind: 'select',
        key: 'triangleType',
        label: 'Triangle Type',
        options: [
          { value: 'equilateral', label: 'Equilateral (60°-60°-60°)' },
          { value: 'isosceles', label: 'Isosceles (tall)' },
          { value: 'scalene', label: 'Scalene (asymmetric)' },
        ],
        defaultValue: 'equilateral',
      },
    ],
  }),
  nativeEntry({
    id: 'hexagonal',
    name: 'Hexagonal Tiling',
    notation: '6.6.6',
    category: 'Regular',
    periodic: true,
    symmetryGroup: 'p6m',
    description: 'A regular tiling of hexagons, as found in honeycombs. Three hexagons meet at each vertex.',
    controls: [
      {
        kind: 'select',
        key: 'hexOrientation',
        label: 'Hexagon Orientation',
        options: [
          { value: 'pointy', label: 'Pointy Top' },
          { value: 'flat', label: 'Flat Top' },
        ],
        defaultValue: 'pointy',
      },
    ],
  }),
  nativeEntry({
    id: 'truncated-square',
    name: 'Truncated Square',
    notation: '4.8.8',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'p4m',
    description:
      'Octagons and squares produced by truncating the corners of a square tiling. At full truncation the octagons are regular (the 4.8.8 tiling).',
    controls: [
      {
        kind: 'slider',
        key: 'truncationLevel',
        label: 'Truncation Level',
        min: 0,
        max: 1,
        step: 0.05,
        defaultValue: 1,
        format: (value) => `${Math.round(value * 100)}% (100% = regular 4.8.8)`,
      },
    ],
  }),
  nativeEntry({
    id: 'trihexagonal',
    name: 'Trihexagonal',
    notation: '3.6.3.6',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'p6m',
    description: 'Alternating triangles and hexagons — the kagome lattice. Every edge separates a triangle from a hexagon.',
    controls: [],
  }),
  nativeEntry({
    id: 'elongated-triangular',
    name: 'Elongated Triangular',
    notation: '3.3.3.4.4',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'cmm',
    description: 'Offset rows of squares are joined by equilateral triangles. Three triangles and two squares meet at every vertex.',
    controls: [],
  }),
  nativeEntry({
    id: 'snub-hexagonal',
    name: 'Snub Hexagonal',
    notation: '3.3.3.3.6',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'p6',
    description:
      'Four equilateral triangles and one regular hexagon meet at each vertex. The two chiral forms come from replacing alternate six-triangle clusters in opposite orientations.',
    controls: [
      {
        kind: 'select',
        key: 'snubChirality',
        label: 'Handedness',
        options: [
          { value: 'right', label: 'Right-handed' },
          { value: 'left', label: 'Left-handed (mirror)' },
        ],
        defaultValue: 'right',
      },
    ],
  }),
  nativeEntry({
    id: 'truncated-hexagonal',
    name: 'Truncated Hexagonal',
    notation: '3.12.12',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'p6m',
    description:
      'Regular dodecagons sharing edges with small triangles tucked between them, made by truncating the vertices of a triangular tiling.',
    controls: [],
  }),
  nativeEntry({
    id: 'snub-square',
    name: 'Snub Square',
    notation: '3.3.4.3.4',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'p4g',
    description:
      'Squares tilted alternately by ±15° with equilateral triangles between them. The pattern comes in left- and right-handed mirror forms.',
    controls: [
      {
        kind: 'select',
        key: 'snubChirality',
        label: 'Handedness',
        options: [
          { value: 'right', label: 'Right-handed' },
          { value: 'left', label: 'Left-handed (mirror)' },
        ],
        defaultValue: 'right',
      },
    ],
  }),
  nativeEntry({
    id: 'rhombitrihexagonal',
    name: 'Rhombitrihexagonal',
    notation: '3.4.6.4',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'p6m',
    description: 'Triangles, squares and hexagons alternate in a cyclic 3.4.6.4 pattern at every vertex.',
    controls: [],
  }),
  nativeEntry({
    id: 'truncated-trihexagonal',
    name: 'Truncated Trihexagonal',
    notation: '4.6.12',
    category: 'Semi-Regular',
    periodic: true,
    symmetryGroup: 'p6m',
    description:
      'Squares, hexagons and dodecagons meet at every vertex. This uniform tiling is the omnitruncation of the regular hexagonal tiling.',
    controls: [],
  }),
  nativeEntry({
    id: 'penrose',
    name: 'Penrose Tiling',
    notation: 'Aperiodic',
    category: 'Non-Periodic',
    periodic: false,
    symmetryGroup: '5-fold',
    description:
      'A non-periodic tiling with five-fold symmetry, generated by golden-ratio substitution. P1 uses pentagons, stars, boats and diamonds; P2 uses kites and darts; P3 uses thin and thick rhombi.',
    controls: [
      {
        kind: 'select',
        key: 'penroseType',
        label: 'Penrose Type',
        options: [
          { value: 'P3', label: 'P3 (Rhombi)' },
          { value: 'P2', label: 'P2 (Kite & Dart)' },
          { value: 'P1', label: 'P1 (Pentagons)' },
        ],
        defaultValue: 'P3',
      },
      {
        kind: 'slider',
        key: 'iterations',
        label: 'Detail Level',
        min: 1,
        max: 7,
        step: 1,
        defaultValue: 4,
        format: (value) => `${value} (higher = finer tiles)`,
      },
    ],
  }),
  nativeEntry({
    id: 'ammann-beenker',
    name: 'Ammann-Beenker',
    notation: 'Octagonal',
    category: 'Non-Periodic',
    periodic: false,
    symmetryGroup: '8-fold',
    description:
      'An aperiodic tiling of squares and 45° rhombi, constructed by projection from a four-dimensional lattice or by multigrid.',
    controls: [
      {
        kind: 'select',
        key: 'ammannConstruction',
        label: 'Construction',
        options: [
          { value: 'cut-and-project', label: 'Cut and project' },
          { value: 'multigrid', label: 'Multigrid' },
        ],
        defaultValue: 'cut-and-project',
      },
      {
        kind: 'slider',
        key: 'phasonX',
        label: 'Phason X',
        min: -10000,
        max: 10000,
        step: 100,
        defaultValue: 0,
        format: (value) => (value / 10000).toFixed(2),
        visibleWhen: (params) => params.ammannConstruction !== 'multigrid',
      },
      {
        kind: 'slider',
        key: 'phasonY',
        label: 'Phason Y',
        min: -10000,
        max: 10000,
        step: 100,
        defaultValue: 0,
        format: (value) => (value / 10000).toFixed(2),
        visibleWhen: (params) => params.ammannConstruction !== 'multigrid',
      },
    ],
  }),
];

export function generatorRequest(
  type: TilingType, bounds: Bounds, tileSize: number, params: PatternParameters, detailBounds?: Bounds,
): GeneratorRequest {
  if (type === 'penrose') {
    const tiling = params.penroseType === 'P1' ? 'penrose-p1' :
      params.penroseType === 'P2' ? 'penrose-p2' : 'penrose-p3';
    const detail = params.iterations ?? 4;
    return tiling === 'penrose-p1'
      ? { tiling, bounds, tileSize, detail, detailArea: detailBounds
        ? (detailBounds.maxX - detailBounds.minX) * (detailBounds.maxY - detailBounds.minY)
        : undefined }
      : { tiling, bounds, tileSize, detail, seedBounds: detailBounds };
  }
  if (type === 'ammann-beenker') return { tiling: type, bounds, tileSize, detailBounds, params };
  return { tiling: type, bounds, tileSize, params };
}

const byId = new Map<TilingType, TilingEntry>(TILING_REGISTRY.map((entry) => [entry.id, entry]));

export function getTiling(id: TilingType): TilingEntry {
  const entry = byId.get(id);
  if (!entry) throw new Error(`Unknown tiling: ${id}`);
  return entry;
}
