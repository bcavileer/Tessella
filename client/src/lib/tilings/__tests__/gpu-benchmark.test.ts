import { describe, expect, it, vi } from 'vitest';
import { frameStatistics, pixelDifference } from '@/lib/gpu-benchmark';
import { createWebGpuRenderer, gpuUniforms, packScene, triangulatePolygon, visibleDrawRuns } from '@/lib/gpu-renderer';
import { generateFlatGeometryAsync, generateGeometryAsync, SceneGeometry, sceneGeometryFromBuffer } from '@/lib/tiling-algorithms';
import { polygonArea } from '@/lib/tilings/geometry';
import { INITIAL_STATE } from '@/lib/permalink';
import { sampleGpuRender } from '@/lib/gpu-timing';
import { generatorRequest } from '@/lib/tilings';
import { encodeGeneratorTiles } from '@/lib/tilings/generator-boundary';

vi.mock('@/lib/gpu-timing', () => ({ sampleGpuRender: vi.fn(() => null) }));

describe('GPU benchmark statistics', () => {
  it.each([
    ['hexagonal', { hexOrientation: 'flat' }],
    ['square', {}],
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

  it('packs concave P1 polygons identically from flat records with grout', () => {
    const options = {
      ...INITIAL_STATE,
      renderStyle: { ...INITIAL_STATE.renderStyle, groutWidth: 0.15 },
      patternParams: { ...INITIAL_STATE.patternParams, penroseType: 'P1' as const },
    };
    const request = generatorRequest('penrose', {
      minX: -1, minY: -1, maxX: 5, maxY: 5,
    }, 40, options.patternParams);
    const vertices = [
      { x: 0, y: 0 },
      { x: 4, y: 0 },
      { x: 4, y: 4 },
      { x: 2, y: 1.5 },
      { x: 0, y: 4 },
    ];
    const flat = sceneGeometryFromBuffer(encodeGeneratorTiles(request, [{
      vertices,
      center: { x: 2, y: 1.9 },
      colorIndex: 0,
    }]), request, options);
    const objects: SceneGeometry[] = [];
    flat.forEach((geometry) => objects.push(geometry));
    for (const gridDedup of [true, false]) {
      expect(packScene(flat, options, gridDedup)).toEqual(packScene(objects, options, gridDedup));
    }
  });

  it('packs custom spatial palettes and staggered colors directly from flat records', async () => {
    const options = {
      ...INITIAL_STATE,
      colorScheme: 'custom' as const,
      customPalette: {
        ...INITIAL_STATE.customPalette,
        style: 'gradient' as const,
        mapping: 'spatial' as const,
        angle: 37,
        scale: 4,
      },
      motion: { ...INITIAL_STATE.motion, colors: 'staggered' as const, colorPhase: 0.35 },
      renderStyle: { ...INITIAL_STATE.renderStyle, groutWidth: 0.2, gridVisible: true },
    };
    const objects = await generateGeometryAsync('hexagonal', options, 320, 240);
    const flat = await generateFlatGeometryAsync('hexagonal', options, 320, 240);
    expect(packScene(flat, options, true)).toEqual(packScene(objects, options, true));
  });

  it.each([0, 10000, 4000000])('packs near-zero truncation at pan %s', async (panX) => {
    const options = {
      ...INITIAL_STATE,
      tileSize: 35,
      panX,
      panY: -panX,
      rotation: 23,
      patternParams: {
        ...INITIAL_STATE.patternParams,
        truncationLevel: 1.01e-9 * (2 + Math.sqrt(2)) / 70,
      },
      renderStyle: { ...INITIAL_STATE.renderStyle, groutWidth: 0.12 },
    };
    const flat = await generateFlatGeometryAsync('truncated-square', options, 320, 240);
    const objects = await generateGeometryAsync('truncated-square', options, 320, 240);
    for (const gridVisible of [false, true]) {
      const state = { ...options, renderStyle: { ...options.renderStyle, gridVisible } };
      const packed = packScene(flat, state);
      expect(packed.triangleVertexCount).toBeGreaterThan(0);
      expect(packed).toEqual(packScene(objects, state));
    }
  });

  it('computes stable percentiles and FPS from whole frames', () => {
    expect(frameStatistics([1, 2, 3, 4], [10, 20, 30, 40])).toEqual({
      samples: 4,
      jsMsP50: 2,
      jsMsP95: 4,
      frameMsP50: 20,
      frameMsP95: 40,
      frameMsP99: 40,
      fps: 40,
    });
  });

  it('handles an empty failed run without invalid numbers', () => {
    expect(frameStatistics([], [])).toMatchObject({ samples: 0, fps: 0, frameMsP95: 0 });
  });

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

  it('separates minor color rounding from meaningful pixel differences', () => {
    const reference = new Uint8ClampedArray([10, 20, 30, 255, 100, 100, 100, 255]);
    const pixels = new Uint8ClampedArray([11, 22, 31, 255, 110, 100, 100, 255]);
    expect(pixelDifference(reference, pixels)).toEqual({
      exactMismatch: 1,
      meanAbsoluteError: 1.75,
      mismatchTolerance4: 0.5,
    });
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

  it('resolves WebGPU multisampling for capture and recreates its attachment on resize', async () => {
    const renderPass = {
      setPipeline: vi.fn(), setBindGroup: vi.fn(), setVertexBuffer: vi.fn(),
      draw: vi.fn(), end: vi.fn(),
    };
    const encoder = {
      beginRenderPass: vi.fn(() => renderPass),
      copyTextureToBuffer: vi.fn(),
      finish: vi.fn(() => ({})),
    };
    const textures: { width: number; height: number; createView: ReturnType<typeof vi.fn>; destroy: ReturnType<typeof vi.fn> }[] = [];
    const device = {
      lost: new Promise(() => {}),
      addEventListener: vi.fn(),
      queue: { writeBuffer: vi.fn(), submit: vi.fn(), onSubmittedWorkDone: vi.fn(async () => {}) },
      createShaderModule: vi.fn(() => ({ getCompilationInfo: async () => ({ messages: [] }) })),
      createRenderPipelineAsync: vi.fn(async () => ({ getBindGroupLayout: () => ({}) })),
      createBuffer: vi.fn(({ size }: { size: number }) => ({
        size, destroy: vi.fn(), mapAsync: vi.fn(async () => {}),
        getMappedRange: () => new ArrayBuffer(size), unmap: vi.fn(),
      })),
      createBindGroup: vi.fn(() => ({})),
      createCommandEncoder: vi.fn(() => encoder),
      createTexture: vi.fn(({ size }: { size: { width: number; height: number } }) => {
        const texture = { ...size, createView: vi.fn(() => ({})), destroy: vi.fn() };
        textures.push(texture);
        return texture;
      }),
    };
    const adapter = {
      info: {}, features: new Set(), requestDevice: async () => device,
    };
    const swapTexture = { width: 100, height: 100, createView: vi.fn(() => ({})) };
    const context = { configure: vi.fn(), getCurrentTexture: vi.fn(() => swapTexture) };
    const canvas: HTMLCanvasElement = Object.assign(Object.create(null), {
      width: 100, height: 100, getContext: vi.fn(() => context),
    });
    vi.stubGlobal('navigator', { gpu: {
      requestAdapter: async () => adapter, getPreferredCanvasFormat: () => 'rgba8unorm',
    } });
    vi.stubGlobal('GPUTextureUsage', { RENDER_ATTACHMENT: 16, COPY_SRC: 1 });
    vi.stubGlobal('GPUBufferUsage', { VERTEX: 1, COPY_DST: 2, UNIFORM: 4, MAP_READ: 8 });
    vi.stubGlobal('GPUMapMode', { READ: 1 });
    try {
      const renderer = await createWebGpuRenderer(canvas, {
        vertices: new Float32Array(6), triangleVertexCount: 0, edges: new Float32Array(0), edgeCount: 0,
        chunkBounds: new Float64Array(0), chunkRanges: new Uint32Array(0),
      }, 100, 100, [], true, true);
      expect(device.createRenderPipelineAsync).toHaveBeenCalledWith(
        expect.objectContaining({ multisample: { count: 4 } }),
      );
      renderer.draw(INITIAL_STATE, true);
      await renderer.capture();
      expect(device.createTexture).toHaveBeenCalledWith(expect.objectContaining({
        size: { width: 100, height: 100 }, sampleCount: 4,
      }));
      expect(encoder.beginRenderPass).toHaveBeenCalledWith(expect.objectContaining({
        colorAttachments: [expect.objectContaining({ resolveTarget: expect.anything() })],
      }));
      expect(encoder.copyTextureToBuffer).toHaveBeenCalledWith(
        { texture: swapTexture }, expect.anything(), { width: 100, height: 100 },
      );
      renderer.draw(INITIAL_STATE);
      expect(device.createTexture).toHaveBeenCalledTimes(1);
      swapTexture.width = 180;
      swapTexture.height = 180;
      renderer.draw(INITIAL_STATE);
      expect(textures[0].destroy).toHaveBeenCalledOnce();
      expect(device.createTexture).toHaveBeenLastCalledWith(expect.objectContaining({
        size: { width: 180, height: 180 }, sampleCount: 4,
      }));

      const timing = {
        timestampWrites: {}, passWrites: vi.fn((index: number) => ({ index })),
        resolve: vi.fn(), read: vi.fn(), cancel: vi.fn(),
      };
      vi.mocked(sampleGpuRender).mockReturnValueOnce(timing as never);
      renderer.updateScene({
        vertices: new Float32Array(6), triangleVertexCount: 0, edges: new Float32Array(4), edgeCount: 1,
        chunkBounds: new Float64Array([0, 0, 1, 1]), chunkRanges: new Uint32Array([0, 0, 0, 1]),
      });
      encoder.beginRenderPass.mockClear();
      renderer.draw(INITIAL_STATE);
      expect(sampleGpuRender).toHaveBeenLastCalledWith(device, 'standard-render', ['fill', 'lines'], expect.objectContaining({ drawnEdges: 1 }));
      const [fillPass, linePass] = encoder.beginRenderPass.mock.calls.map(([descriptor]) => descriptor) as unknown as GPURenderPassDescriptor[];
      const [fillTarget] = fillPass.colorAttachments as GPURenderPassColorAttachment[];
      const [lineTarget] = linePass.colorAttachments as GPURenderPassColorAttachment[];
      expect(fillTarget).toMatchObject({ loadOp: 'clear', storeOp: 'store' });
      expect(fillTarget.resolveTarget).toBeUndefined();
      expect(lineTarget).toMatchObject({ view: fillTarget.view, loadOp: 'load', storeOp: 'discard', resolveTarget: expect.anything() });
      expect([fillPass.timestampWrites, linePass.timestampWrites]).toEqual([{ index: 0 }, { index: 1 }]);
      expect(renderPass.draw).toHaveBeenLastCalledWith(6, 1, 0, 0);

      vi.mocked(sampleGpuRender).mockReturnValueOnce(timing as never);
      encoder.beginRenderPass.mockClear();
      renderer.draw(INITIAL_STATE);
      expect(sampleGpuRender).toHaveBeenLastCalledWith(device, 'standard-render', ['fill', 'lines'], expect.objectContaining({ drawnEdges: 1 }));
      expect(encoder.beginRenderPass).toHaveBeenCalledTimes(2);
      expect(timing.resolve).toHaveBeenCalledTimes(2);
      renderer.destroy();
      expect(textures[1].destroy).toHaveBeenCalledOnce();
    } finally {
      vi.unstubAllGlobals();
    }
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
