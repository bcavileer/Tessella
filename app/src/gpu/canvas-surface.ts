import { createRenderAttachment } from './render-attachment';
import { sharedWebGpuDevice } from './device';

export interface CanvasPixelSize {
  width: number;
  height: number;
}

export interface CanvasSizeObservation {
  current(): CanvasPixelSize | null;
  destroy(): void;
}

export function canvasPixelSize(
  cssWidth: number,
  cssHeight: number,
  devicePixelRatio: number,
  maxDimension: number,
  maxPixelRatio = 2,
): CanvasPixelSize | null {
  if (!(cssWidth > 0) || !(cssHeight > 0) || !Number.isFinite(cssWidth) ||
      !Number.isFinite(cssHeight) || !(maxDimension >= 1) || !Number.isFinite(maxDimension) ||
      !(maxPixelRatio > 0) || !Number.isFinite(maxPixelRatio)) return null;
  const dimensionLimit = Math.floor(maxDimension);
  const ratio = Math.min(
    Number.isFinite(devicePixelRatio) && devicePixelRatio > 0 ? devicePixelRatio : 1,
    maxPixelRatio,
  );
  return {
    width: Math.max(1, Math.min(dimensionLimit, Math.round(cssWidth * ratio))),
    height: Math.max(1, Math.min(dimensionLimit, Math.round(cssHeight * ratio))),
  };
}

export function observeCanvasSize(
  canvas: HTMLCanvasElement,
  maxDimension: number,
  onResize: (size: CanvasPixelSize | null) => void,
  maxPixelRatio = 2,
): CanvasSizeObservation {
  let latest: CanvasPixelSize | null = null;
  const sync = () => {
    const rect = canvas.getBoundingClientRect();
    const next = canvasPixelSize(
      rect.width, rect.height, window.devicePixelRatio || 1, maxDimension, maxPixelRatio,
    );
    if (next?.width === latest?.width && next?.height === latest?.height) return;
    latest = next;
    if (next && (canvas.width !== next.width || canvas.height !== next.height)) {
      canvas.width = next.width;
      canvas.height = next.height;
    }
    onResize(next);
  };
  let dprQuery: MediaQueryList | undefined;
  const watchDpr = () => {
    dprQuery?.removeEventListener('change', onDprChange);
    if (typeof window.matchMedia !== 'function') return;
    dprQuery = window.matchMedia(`(resolution: ${window.devicePixelRatio || 1}dppx)`);
    dprQuery.addEventListener('change', onDprChange, { once: true });
  };
  const onDprChange = () => {
    sync();
    watchDpr();
  };
  const onWindowResize = () => {
    sync();
    watchDpr();
  };
  const observer = new ResizeObserver(sync);
  observer.observe(canvas);
  window.addEventListener('resize', onWindowResize);
  sync();
  watchDpr();
  return {
    current: () => latest,
    destroy() {
      observer.disconnect();
      window.removeEventListener('resize', onWindowResize);
      dprQuery?.removeEventListener('change', onDprChange);
      latest = null;
    },
  };
}

export interface WebGpuCanvasFrame {
  texture: GPUTexture;
  colorView: GPUTextureView;
  depthView: GPUTextureView;
  size: CanvasPixelSize;
}

export interface WebGpuCanvasSurface {
  readonly context: GPUCanvasContext;
  readonly format: GPUTextureFormat;
  frame(): WebGpuCanvasFrame | null;
  destroy(): void;
}

export function createWebGpuCanvasSurface(
  canvas: HTMLCanvasElement,
  device: GPUDevice,
  options: { maxPixelRatio?: number; label?: string } = {},
): WebGpuCanvasSurface {
  const context = canvas.getContext('webgpu');
  if (!context) throw new Error('Unable to create a WebGPU canvas context.');
  const format = navigator.gpu.getPreferredCanvasFormat();
  try {
    context.configure({ device, format, alphaMode: 'opaque' });
  } catch (error) {
    context.unconfigure();
    throw error;
  }
  let depth: ReturnType<typeof createRenderAttachment>;
  let sizeObserver: CanvasSizeObservation;
  try {
    depth = createRenderAttachment(device, {
      format: 'depth24plus',
      sampleCount: 1,
      ...(options.label ? { label: `${options.label} depth` } : {}),
    });
    sizeObserver = observeCanvasSize(
      canvas, device.limits.maxTextureDimension2D, () => {}, options.maxPixelRatio,
    );
  } catch (error) {
    context.unconfigure();
    throw error;
  }
  let destroyed = false;
  return {
    context,
    format,
    frame() {
      if (destroyed) throw new Error('The WebGPU canvas surface has been destroyed.');
      const size = sizeObserver.current();
      if (!size) return null;
      const texture = context.getCurrentTexture();
      return {
        texture,
        colorView: texture.createView(),
        depthView: depth.viewFor(size),
        size,
      };
    },
    destroy() {
      if (destroyed) return;
      destroyed = true;
      sizeObserver.destroy();
      depth.destroy();
      context.unconfigure();
    },
  };
}

export interface WebGl2CanvasSurface {
  readonly gl: WebGL2RenderingContext;
  size(): CanvasPixelSize | null;
  beginFrame(): CanvasPixelSize | null;
  destroy(): void;
}

export type PreferredCanvasSurface =
  | { backend: 'webgpu'; surface: WebGpuCanvasSurface; fallbackReason: null }
  | { backend: 'webgl2'; surface: WebGl2CanvasSurface; fallbackReason: string };

export function createWebGl2CanvasSurface(
  canvas: HTMLCanvasElement,
  attributes: WebGLContextAttributes = {},
  maxPixelRatio = 2,
): WebGl2CanvasSurface {
  const gl = canvas.getContext('webgl2', { alpha: false, depth: true, ...attributes });
  if (!gl) throw new Error('Unable to create a WebGL2 context.');
  let size: CanvasPixelSize | null = null;
  const dimensions = gl.getParameter(gl.MAX_VIEWPORT_DIMS) as Int32Array;
  const maxWidth = dimensions[0];
  const maxHeight = dimensions[1];
  const observation = observeCanvasSize(canvas, Math.min(maxWidth, maxHeight), (next) => {
    size = next;
  }, maxPixelRatio);
  return {
    gl,
    size: () => size,
    beginFrame() {
      const next = size;
      if (!next) return null;
      gl.viewport(0, 0, next.width, next.height);
      return next;
    },
    destroy() {
      observation.destroy();
    },
  };
}

export async function createPreferredCanvasSurface(
  canvas: HTMLCanvasElement,
  options: { maxPixelRatio?: number; label?: string } = {},
): Promise<PreferredCanvasSurface> {
  const fallback = (reason: string): PreferredCanvasSurface => {
    try {
      return {
        backend: 'webgl2',
        surface: createWebGl2CanvasSurface(canvas, {}, options.maxPixelRatio),
        fallbackReason: reason,
      };
    } catch (error) {
      const details = error instanceof Error ? error.message : String(error);
      throw new Error(`${reason} WebGL2 fallback is unavailable: ${details}`);
    }
  };
  if (!navigator.gpu) return fallback('WebGPU is unavailable.');

  let device: GPUDevice;
  try {
    ({ device } = await sharedWebGpuDevice());
  } catch (error) {
    const reason = error instanceof Error ? error.message : String(error);
    return fallback(`WebGPU initialization failed: ${reason}`);
  }
  if (!canvas.getContext('webgpu')) return fallback('WebGPU canvas context creation failed.');
  return {
    backend: 'webgpu',
    surface: createWebGpuCanvasSurface(canvas, device, options),
    fallbackReason: null,
  };
}
