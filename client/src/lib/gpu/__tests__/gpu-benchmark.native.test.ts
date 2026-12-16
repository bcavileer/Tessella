import { describe, expect, it } from 'vitest';
import { gpuUniforms, packScene, triangulatePolygon, visibleDrawRuns } from '@/lib/gpu/gpu-packing';
import { generateFlatGeometryAsync, generateGeometryAsync, geometryVisibleBounds, sceneGeometryFromBuffer } from '@/lib/tilings/tiling-algorithms';
import { polygonArea } from '@/lib/tilings/geometry';
import { INITIAL_STATE } from '@/lib/permalink';
import { generatorRequest, TILING_REGISTRY } from '@/lib/tilings';
import { EDGE_KEY_LIMIT, EDGE_KEY_SCALE } from '@/lib/gpu/gpu-edge-keys';
import { hexWindow, loadPeriodicShaderAssets } from '@/lib/gpu/periodic-wgsl';
import { generalPeriodicWindowForBounds, loadGeneralPeriodicAssets } from '@/lib/gpu/periodic-general-wgsl';
import type { PatternParameters } from '@/types/tiling';
import { encodeGeneratorTiles } from '@/lib/tilings/generator-boundary';

describe('GPU benchmark statistics', () => {
  it('keeps both shared-edge copies outside the edge-key integer range', () => {
    const origin = EDGE_KEY_LIMIT / EDGE_KEY_SCALE + 100;
    const scene = [0, 40].map((x) => {
      const vertices = [
        { x: origin + x, y: 0 }, { x: origin + x + 40, y: 0 },
        { x: origin + x + 40, y: 40 }, { x: origin + x, y: 40 },
      ];
      return { vertices, tile: { vertices, center: { x: origin + x + 20, y: 20 } } };
    });
    const packed = packScene(scene, INITIAL_STATE, true, { x: origin, y: 0 });
    expect(packed.edgeCount).toBe(8);
    expect(packed.edges).toEqual(packScene(scene, INITIAL_STATE, false, { x: origin, y: 0 }).edges);
  });

  it('keeps UI-step generator edges well above the edge-key cell width', async () => {
    for (const entry of TILING_REGISTRY) {
      const parameters: PatternParameters[] = [{}];
      for (const control of entry.controls) {
        const values = control.kind === 'select'
          ? control.options.map(({ value }) => value)
          : [control.min, control.min + control.step, control.max];
        for (const value of values) parameters.push({ [control.key]: value });
      }
      for (const params of parameters) {
        const tiles = await entry.generate({ minX: -50, minY: -50, maxX: 50, maxY: 50 }, 10, params);
        expect(tiles.length, `${entry.id}: ${JSON.stringify(params)}`).toBeGreaterThan(0);
        const minimum = Math.min(...tiles.flatMap(({ vertices }) => vertices.map((a, i) => {
          const b = vertices[(i + 1) % vertices.length];
          return Math.hypot(a.x - b.x, a.y - b.y);
        })));
        expect(Number.isFinite(minimum)).toBe(true);
        expect(minimum * EDGE_KEY_SCALE, `${entry.id}: ${JSON.stringify(params)}`).toBeGreaterThan(8);
      }
    }
  });

  it('executes periodic window guards at UI pan and zoom limits', async () => {
    const hex = await loadPeriodicShaderAssets();
    for (const pan of [-1e9, 1e9]) for (const zoomLevel of [0.1, 5]) {
      const options = { ...INITIAL_STATE, panX: pan, panY: -pan, zoomLevel, tileSize: 40 };
      expect(hexWindow(options, 1920, 1080, hex.metadata)).toBeNull();
      const noGrid = { ...options, renderStyle: { ...options.renderStyle, gridVisible: false } };
      expect(hexWindow(noGrid, 1920, 1080, hex.metadata)).not.toBeNull();
      for (const type of ['square', 'truncated-trihexagonal'] as const) {
        const assets = await loadGeneralPeriodicAssets(type, options);
        const bounds = geometryVisibleBounds(type, options, 1920, 1080, 0, 0);
        expect(generalPeriodicWindowForBounds(type, options, bounds, assets.metadata)).toBeNull();
        expect(generalPeriodicWindowForBounds(type, noGrid, bounds, assets.metadata)).not.toBeNull();
      }
    }
  });

  it.each([
    ...TILING_REGISTRY.map(({ id }) => [id, {}] as const),
    ['hexagonal', { hexOrientation: 'flat' }],
    ['penrose', { penroseType: 'P1', iterations: 3 }],
    ['penrose', { penroseType: 'P2', iterations: 3 }],
  ] as const)('packs flat %s geometry identically to object scenes', async (type, params) => {
    const options = {
      ...INITIAL_STATE,
      panX: -800,
      panY: 400,
      rotation: 17,
      renderStyle: { ...INITIAL_STATE.renderStyle, groutWidth: 0.15 },
      patternParams: { ...INITIAL_STATE.patternParams, ...params },
    };
    const objects = await generateGeometryAsync(type, options, 320, 240, 80, 60);
    const flat = await generateFlatGeometryAsync(type, options, 320, 240, 80, 60);
    expect(flat.length).toBe(objects.length);
    for (const gridVisible of [true, false]) {
      const renderOptions = {
        ...options,
        renderStyle: { ...options.renderStyle, gridVisible },
      };
      for (const gridDedup of [true, false]) {
        expect(packScene(flat, renderOptions, gridDedup))
          .toEqual(packScene(objects, renderOptions, gridDedup));
      }
    }
  });

  it.each([
    ...TILING_REGISTRY.map(({ id }) => [id, {}] as const),
    ['penrose', { penroseType: 'P1', iterations: 3 }],
    ['penrose', { penroseType: 'P2', iterations: 3 }],
  ] as const)(
    'preserves %s fill area, vertex ownership, and unique original edges in packing',
    async (type, params) => {
      const options = {
        ...INITIAL_STATE,
        renderStyle: { ...INITIAL_STATE.renderStyle, groutWidth: 0.15, gridVisible: true },
        patternParams: { ...INITIAL_STATE.patternParams, ...params },
      };
      const scene = await generateGeometryAsync(type, options, 240, 180);
      const edgeKey = (ax: number, ay: number, bx: number, by: number) => {
        const key = (n: number) => Math.round(Math.fround(n) * 1e4) / 1e4;
        const a = `${key(ax)},${key(ay)}`;
        const b = `${key(bx)},${key(by)}`;
        return [a, b].sort().join('|');
      };
      const expectedEdges = new Set<string>();
      for (const geometry of scene) {
        const packed = packScene([geometry], options, false);
        const allowed = new Set(geometry.vertices.map(({ x, y }) => `${Math.fround(x)},${Math.fround(y)}`));
        let area = 0;
        for (let i = 0; i < packed.vertices.length; i += 18) {
          const triangle = [0, 6, 12].map((offset) => {
            const x = packed.vertices[i + offset], y = packed.vertices[i + offset + 1];
            expect(allowed.has(`${x},${y}`)).toBe(true);
            return { x, y };
          });
          area += polygonArea(triangle);
        }
        expect(area).toBeCloseTo(polygonArea(geometry.vertices), 2);
        geometry.tile.vertices.forEach((a, i, vertices) => {
          const b = vertices[(i + 1) % vertices.length];
          expectedEdges.add(edgeKey(a.x, a.y, b.x, b.y));
        });
      }
      const packed = packScene(scene, options, true);
      const actualEdges = new Set<string>();
      for (let i = 0; i < packed.edges.length; i += 4) {
        actualEdges.add(edgeKey(packed.edges[i], packed.edges[i + 1], packed.edges[i + 2], packed.edges[i + 3]));
      }
      expect(actualEdges).toEqual(expectedEdges);
      expect(packed.edgeCount).toBe(expectedEdges.size);
    },
  );

  it('triangulates concave polygons without changing their area', () => {
    const polygon = [
      { x: 0, y: 0 },
      { x: 4, y: 0 },
      { x: 4, y: 4 },
      { x: 2, y: 1.5 },
      { x: 0, y: 4 },
    ];
    const triangles = triangulatePolygon(polygon);
    const area = triangles.reduce((sum, triangle) => sum + polygonArea(triangle), 0);
    expect(triangles).toHaveLength(3);
    expect(area).toBeCloseTo(polygonArea(polygon), 8);
  });

  it('packs and triangulates tiles relative to a far world origin', () => {
    const origin = { x: 1e9, y: -1e9 };
    const vertices = [
      { x: origin.x, y: origin.y },
      { x: origin.x + 4, y: origin.y },
      { x: origin.x + 4, y: origin.y + 2 },
      { x: origin.x, y: origin.y + 2 },
    ];
    const scene = [{
      tile: { vertices, center: { x: origin.x + 2, y: origin.y + 1 }, colorIndex: 0 },
      vertices,
    }];
    const options = INITIAL_STATE;
    const request = generatorRequest('square', {
      minX: origin.x - 1, minY: origin.y - 1, maxX: origin.x + 5, maxY: origin.y + 3,
    }, 40, {});
    const flat = sceneGeometryFromBuffer(encodeGeneratorTiles(request, [{
      vertices,
      center: { x: origin.x + 2, y: origin.y + 1 },
    }]), request, options);
    const packed = packScene(scene, options, false, origin);
    expect(packScene(flat, options, false, origin)).toEqual(packed);
    expect(triangulatePolygon(vertices)).toHaveLength(2);
    expect(packed.triangleVertexCount).toBe(6);
    expect(Math.max(...Array.from(packed.vertices).filter((_, i) => i % 6 < 2).map(Math.abs))).toBeLessThanOrEqual(4);
    const uniforms = gpuUniforms({ ...INITIAL_STATE, panX: -origin.x, panY: -origin.y }, 100, 100, 1, origin);
    expect(uniforms[4]).toBe(0);
    expect(uniforms[5]).toBe(0);
  });

  it('packs configurable screen-width grid quads', () => {
    const scene = [{
      tile: {
        center: { x: 0, y: 0 },
        vertices: [
          { x: -10, y: -10 },
          { x: 10, y: -10 },
          { x: 10, y: 10 },
          { x: -10, y: 10 },
        ],
      },
      vertices: [
        { x: -10, y: -10 },
        { x: 10, y: -10 },
        { x: 10, y: 10 },
        { x: -10, y: 10 },
      ],
    }];
    const packed = packScene(scene, {
      ...INITIAL_STATE,
      zoomLevel: 2,
      renderStyle: { ...INITIAL_STATE.renderStyle, gridWidth: 2, gridVisible: true },
    });
    expect(packed.edgeCount).toBe(4);
    expect(packed.vertices).toHaveLength(6 * 6);
    expect(Array.from(packed.edges)).toEqual([
      -10, -10, 10, -10,
      10, -10, 10, 10,
      10, 10, -10, 10,
      -10, 10, -10, -10,
    ]);
    expect(gpuUniforms(
      { ...INITIAL_STATE, renderStyle: { ...INITIAL_STATE.renderStyle, gridWidth: 3.5 } },
      100,
      100,
    )[14]).toBe(3.5);
  });

  it('packs each shared grid edge once, despite floating-point noise', () => {
    const square = (x: number, noise: number) => {
      const vertices = [
        { x, y: 0 }, { x: x + 10 + noise, y: 0 }, { x: x + 10 - noise, y: 10 }, { x, y: 10 },
      ];
      return { tile: { center: { x: x + 5, y: 5 }, vertices }, vertices };
    };
    const options = { ...INITIAL_STATE, renderStyle: { ...INITIAL_STATE.renderStyle, gridVisible: true } };
    const packed = packScene([square(0, 1e-9), square(10, 0)], options);
    expect(packed.edgeCount).toBe(7);
    const totalEdges = Array.from({ length: packed.chunkRanges.length / 4 }, (_, chunk) => packed.chunkRanges[chunk * 4 + 3])
      .reduce((sum, count) => sum + count, 0);
    expect(totalEdges).toBe(7);
    expect(packScene([square(0, 1e-9), square(10, 0)], options, false).edgeCount).toBe(8);
  });

  it('packs tiles into chunks that bound their geometry and skips only off-screen chunks', async () => {
    const state = {
      ...INITIAL_STATE, currentTiling: 'truncated-square' as const, zoomLevel: 0.4, panX: 300, panY: -120,
      motion: { ...INITIAL_STATE.motion, rotate: true, rotationPhase: 0 },
    };
    const width = 400;
    const height = 300;
    const packed = packScene(await generateGeometryAsync('truncated-square', state, width, height, width * 0.75, height * 0.75), state);
    const { chunkBounds: bounds, chunkRanges: ranges } = packed;
    expect(ranges.length / 4).toBeGreaterThan(16);
    let nextVertex = 0;
    let nextEdge = 0;
    for (let r = 0; r < ranges.length; r += 4) {
      expect([ranges[r], ranges[r + 2]]).toEqual([nextVertex, nextEdge]);
      nextVertex += ranges[r + 1];
      nextEdge += ranges[r + 3];
      for (let v = ranges[r]; v < ranges[r] + ranges[r + 1]; v++) {
        const x = packed.vertices[v * 6];
        const y = packed.vertices[v * 6 + 1];
        expect(x >= Math.fround(bounds[r]) - 1e-3 && x <= Math.fround(bounds[r + 2]) + 1e-3).toBe(true);
        expect(y >= Math.fround(bounds[r + 1]) - 1e-3 && y <= Math.fround(bounds[r + 3]) + 1e-3).toBe(true);
      }
    }
    expect([nextVertex, nextEdge]).toEqual([packed.triangleVertexCount, packed.edgeCount]);

    for (const [rotationCenter, phase, rotation] of [['pattern', 0.1, 0], ['pattern', 0.37, 25], ['view', 0.62, 0]] as const) {
      const frame = { ...state, rotationCenter, rotation, motion: { ...state.motion, rotationPhase: phase } };
      const runs = visibleDrawRuns(packed, frame, width, height);
      const drawn = new Uint8Array(packed.triangleVertexCount);
      for (const run of runs) drawn.fill(1, run.firstVertex, run.firstVertex + run.vertexCount);
      const uniforms = gpuUniforms(frame, width, height);
      const [panX, panY] = [uniforms[4], uniforms[5]];
      const [cos, sin, zoom] = [uniforms[8], uniforms[9], uniforms[10]];
      let onScreen = 0;
      for (let v = 0; v < packed.triangleVertexCount; v++) {
        const dx = packed.vertices[v * 6] + panX - width / 2;
        const dy = packed.vertices[v * 6 + 1] + panY - height / 2;
        const x = (dx * cos - dy * sin) * zoom + width / 2;
        const y = (dx * sin + dy * cos) * zoom + height / 2;
        if (x < 0 || x > width || y < 0 || y > height) continue;
        onScreen++;
        expect(drawn[v]).toBe(1);
      }
      const drawnCount = runs.reduce((sum, run) => sum + run.vertexCount, 0);
      expect(onScreen).toBeGreaterThan(0);
      expect(drawnCount).toBeLessThan(packed.triangleVertexCount * 0.5);
    }
    expect(visibleDrawRuns(packed, { ...state, panX: 1e6 }, width, height)).toEqual([]);
  });
});
