import { afterEach, expect, it, vi } from 'vitest';
import {
  canvasPixelSize, createPreferredCanvasSurface, createWebGl2CanvasSurface, createWebGpuCanvasSurface,
} from './canvas-surface';

afterEach(() => vi.unstubAllGlobals());

function installResizeObserver() {
  let callback: ResizeObserverCallback | undefined;
  class TestResizeObserver {
    constructor(next: ResizeObserverCallback) {
      callback = next;
    }

    observe = vi.fn();
    disconnect = vi.fn();
  }
  vi.stubGlobal('ResizeObserver', TestResizeObserver);
  vi.stubGlobal('window', {
    devicePixelRatio: 1,
    addEventListener: vi.fn(),
    removeEventListener: vi.fn(),
  });
  return () => callback?.([], {} as ResizeObserver);
}

function fakeCanvas(cssWidth: number, cssHeight: number) {
  let width = cssWidth;
  let height = cssHeight;
  const canvas = {
    width: 0,
    height: 0,
    getBoundingClientRect: () => ({ width, height }),
    setCssSize(nextWidth: number, nextHeight: number) {
      width = nextWidth;
      height = nextHeight;
    },
  };
  return canvas as typeof canvas & HTMLCanvasElement;
}

it('uses CSS size and DPR while clamping backing-store dimensions', () => {
  expect(canvasPixelSize(300.4, 200.4, 2, 2048)).toEqual({ width: 601, height: 401 });
  expect(canvasPixelSize(300, 200, 3, 500)).toEqual({ width: 500, height: 400 });
  expect(canvasPixelSize(300, 200, 0, 2048)).toEqual({ width: 300, height: 200 });
  expect(canvasPixelSize(300, 200, 2, 2048, Number.POSITIVE_INFINITY)).toBeNull();
});

it('does not allocate backing pixels for hidden or invalid canvases', () => {
  expect(canvasPixelSize(0, 200, 1, 2048)).toBeNull();
  expect(canvasPixelSize(200, -1, 1, 2048)).toBeNull();
  expect(canvasPixelSize(200, 200, 1, 0)).toBeNull();
  expect(canvasPixelSize(Number.POSITIVE_INFINITY, 200, 1, 2048)).toBeNull();
});

it('resizes a WebGL2 drawing buffer and viewport from observed CSS size', () => {
  const notifyResize = installResizeObserver();
  const canvas = fakeCanvas(300, 180);
  const gl = {
    MAX_VIEWPORT_DIMS: 1,
    getParameter: () => new Int32Array([1200, 900]),
    viewport: vi.fn(),
  } as unknown as WebGL2RenderingContext;
  canvas.getContext = vi.fn(() => gl) as unknown as typeof canvas.getContext;

  const surface = createWebGl2CanvasSurface(canvas, {}, 1);
  expect(surface.beginFrame()).toEqual({ width: 300, height: 180 });
  expect(gl.viewport).toHaveBeenLastCalledWith(0, 0, 300, 180);
  canvas.setCssSize(420, 240);
  notifyResize();
  expect(surface.beginFrame()).toEqual({ width: 420, height: 240 });
  expect(gl.viewport).toHaveBeenLastCalledWith(0, 0, 420, 240);
  surface.destroy();
});

it('recreates a single-sample WebGPU depth target on resize and skips hidden canvases', () => {
  const notifyResize = installResizeObserver();
  vi.stubGlobal('GPUTextureUsage', { RENDER_ATTACHMENT: 0x10 });
  vi.stubGlobal('navigator', { gpu: { getPreferredCanvasFormat: () => 'bgra8unorm' } });
  const canvas = fakeCanvas(300, 180);
  const context = {
    configure: vi.fn(),
    getCurrentTexture: () => ({
      width: canvas.width, height: canvas.height, createView: () => ({ label: 'color' }),
    }),
    unconfigure: vi.fn(),
  };
  canvas.getContext = vi.fn(() => context) as unknown as typeof canvas.getContext;
  const depthTextures: Array<{ width: number; height: number; destroy: ReturnType<typeof vi.fn> }> = [];
  const device = {
    limits: { maxTextureDimension2D: 4096 },
    createTexture: vi.fn(({ size }: GPUTextureDescriptor) => {
      const texture = {
        width: size.width,
        height: size.height,
        createView: () => ({ label: 'depth' }),
        destroy: vi.fn(() => undefined),
      };
      depthTextures.push(texture);
      return texture;
    }),
  } as unknown as GPUDevice;

  const surface = createWebGpuCanvasSurface(canvas, device);
  const firstFrame = surface.frame();
  expect(firstFrame?.size).toEqual({ width: 300, height: 180 });
  expect(device.createTexture).toHaveBeenCalledWith(expect.objectContaining({
    size: { width: 300, height: 180 }, format: 'depth24plus', sampleCount: 1,
  }));
  canvas.setCssSize(420, 240);
  notifyResize();
  expect(surface.frame()?.size).toEqual({ width: 420, height: 240 });
  expect(depthTextures).toHaveLength(2);
  expect(depthTextures[0].destroy).toHaveBeenCalledOnce();
  canvas.setCssSize(0, 0);
  notifyResize();
  expect(surface.frame()).toBeNull();
  surface.destroy();
  expect(depthTextures[1].destroy).toHaveBeenCalledOnce();
  expect(context.unconfigure).toHaveBeenCalledOnce();
});

it('selects WebGL2 when WebGPU is unavailable and exposes the fallback reason', async () => {
  const notifyResize = installResizeObserver();
  vi.stubGlobal('navigator', {});
  const canvas = fakeCanvas(320, 200);
  const gl = {
    MAX_VIEWPORT_DIMS: 1,
    getParameter: () => new Int32Array([2048, 2048]),
    viewport: vi.fn(),
  } as unknown as WebGL2RenderingContext;
  canvas.getContext = vi.fn((kind: string) => kind === 'webgpu' ? null : gl) as unknown as typeof canvas.getContext;

  const selected = await createPreferredCanvasSurface(canvas);
  expect(selected.backend).toBe('webgl2');
  if (selected.backend !== 'webgl2') throw new Error('Expected the WebGL2 fallback.');
  expect(selected.fallbackReason).toMatch(/WebGPU is unavailable/);
  expect(selected.surface.beginFrame()).toEqual({ width: 320, height: 200 });
  selected.surface.destroy();
  notifyResize();
});
