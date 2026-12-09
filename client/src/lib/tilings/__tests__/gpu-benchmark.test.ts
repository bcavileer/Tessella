import { describe, expect, it, vi } from 'vitest';
import { frameStatistics, pixelDifference } from '@/lib/gpu-benchmark';
import { createWebGpuRenderer, gpuUniforms, packScene, triangulatePolygon } from '@/lib/gpu-renderer';
import { polygonArea } from '@/lib/tilings/geometry';
import { INITIAL_STATE } from '@/lib/permalink';
import { sampleGpuRender } from '@/lib/gpu-timing';

vi.mock('@/lib/gpu-timing', () => ({ sampleGpuRender: vi.fn(() => null) }));

describe('GPU benchmark statistics', () => {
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
      });
      encoder.beginRenderPass.mockClear();
      renderer.draw(INITIAL_STATE);
      expect(sampleGpuRender).toHaveBeenLastCalledWith(device, 'standard-render', ['fill', 'lines']);
      const [fillPass, linePass] = encoder.beginRenderPass.mock.calls.map(([descriptor]) => descriptor) as unknown as GPURenderPassDescriptor[];
      const [fillTarget] = fillPass.colorAttachments as GPURenderPassColorAttachment[];
      const [lineTarget] = linePass.colorAttachments as GPURenderPassColorAttachment[];
      expect(fillTarget).toMatchObject({ loadOp: 'clear', storeOp: 'store' });
      expect(fillTarget.resolveTarget).toBeUndefined();
      expect(lineTarget).toMatchObject({ view: fillTarget.view, loadOp: 'load', storeOp: 'discard', resolveTarget: expect.anything() });
      expect([fillPass.timestampWrites, linePass.timestampWrites]).toEqual([{ index: 0 }, { index: 1 }]);
      expect(renderPass.draw).toHaveBeenLastCalledWith(6, 1);
      expect(timing.resolve).toHaveBeenCalledOnce();
      renderer.destroy();
      expect(textures[1].destroy).toHaveBeenCalledOnce();
    } finally {
      vi.unstubAllGlobals();
    }
  });
});
