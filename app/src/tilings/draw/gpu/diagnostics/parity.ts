import { INITIAL_STATE } from '@/tilings/scene/state';
import { generateGeometryAsync } from '@/tilings/scene/visible-geometry';
import { RenderOptions } from '@/tilings/scene/state';
import { TilingRenderer } from '../../canvas/renderer';
import { createWebGl2Renderer } from '../webgl';
import { createWebGpuRenderer } from '../webgpu';
import { packScene } from '../packing';
import type { GpuEnvironment, GpuRenderer } from '../types';
import { TilingType } from '@/tilings/generate/types';

export const PARITY_TILINGS: TilingType[] = ['square', 'hexagonal', 'trihexagonal', 'snub-square'];
export const PARITY_RATIOS = [1, 1.8];
const VIEW_WIDTH = 480;
const VIEW_HEIGHT = 320;

export interface ParityRow {
  tiling: TilingType;
  ratio: number;
  renderer: 'webgl2' | 'webgpu';
  meanError: number | null;
  mismatch: number | null;
  gridCoverage: number | null;
  error?: string;
}

export interface ParityReport {
  schema: 1;
  userAgent: string;
  devicePixelRatio: number;
  environment: Partial<GpuEnvironment>;
  rows: ParityRow[];
}

function parityOptions(gridVisible: boolean): RenderOptions {
  return {
    ...INITIAL_STATE,
    tileSize: 40,
    renderStyle: {
      ...INITIAL_STATE.renderStyle,
      gridVisible,
      gridColor: '#000000',
      gridWidth: 1,
    },
  };
}

function darkening(off: Uint8ClampedArray, on: Uint8ClampedArray): number {
  let total = 0;
  for (let i = 0; i < off.length; i += 4) {
    for (let c = 0; c < 3; c++) total += Math.max(0, off[i + c] - on[i + c]);
  }
  return total;
}

function compare(reference: Uint8ClampedArray, pixels: Uint8ClampedArray) {
  let absolute = 0;
  let mismatched = 0;
  for (let i = 0; i < reference.length; i += 4) {
    let worst = 0;
    for (let c = 0; c < 3; c++) {
      const error = Math.abs(reference[i + c] - pixels[i + c]);
      absolute += error;
      worst = Math.max(worst, error);
    }
    if (worst > 24) mismatched++;
  }
  const pixelCount = reference.length / 4;
  return { meanError: absolute / (pixelCount * 3), mismatch: mismatched / pixelCount };
}

async function captureGpu(
  renderer: GpuRenderer,
  options: RenderOptions,
): Promise<Uint8ClampedArray> {
  renderer.draw(options, true);
  const pixels = await renderer.capture();
  await renderer.flush();
  const failure = renderer.failure();
  if (failure) throw new Error(failure);
  if (!pixels) throw new Error('The renderer returned no pixels.');
  return pixels;
}

export async function runParity(
  onProgress: (message: string) => void,
): Promise<ParityReport> {
  const rows: ParityRow[] = [];
  const environment: Partial<GpuEnvironment> = {};

  for (const ratio of PARITY_RATIOS) {
    const width = Math.round(VIEW_WIDTH * ratio);
    const height = Math.round(VIEW_HEIGHT * ratio);
    for (const tiling of PARITY_TILINGS) {
      onProgress(`${tiling} at ${ratio}× — Canvas`);
      const on = parityOptions(true);
      const off = parityOptions(false);
      const scene = await generateGeometryAsync(tiling, on, VIEW_WIDTH, VIEW_HEIGHT);
      const referenceCanvas = document.createElement('canvas');
      referenceCanvas.width = width;
      referenceCanvas.height = height;
      const context = referenceCanvas.getContext('2d', { willReadFrequently: true });
      if (!context) throw new Error('Canvas 2D is unavailable.');
      context.scale(width / VIEW_WIDTH, height / VIEW_HEIGHT);
      const canvasRenderer = new TilingRenderer(context, VIEW_WIDTH, VIEW_HEIGHT);
      const read = () => new Uint8ClampedArray(context.getImageData(0, 0, width, height).data);
      canvasRenderer.renderGeometry(scene, off);
      const referenceOff = read();
      canvasRenderer.renderGeometry(scene, on);
      const referenceOn = read();
      const referenceDarkening = darkening(referenceOff, referenceOn);

      for (const kind of ['webgl2', 'webgpu'] as const) {
        onProgress(`${tiling} at ${ratio}× — ${kind}`);
        const row: ParityRow = {
          tiling, ratio, renderer: kind, meanError: null, mismatch: null, gridCoverage: null,
        };
        const canvas = document.createElement('canvas');
        canvas.width = width;
        canvas.height = height;
        let renderer: (GpuRenderer & { environment: Partial<GpuEnvironment> }) | null = null;
        try {
          const packed = packScene(scene, on);
          const diagnostics: string[] = [];
          renderer = kind === 'webgl2'
            ? createWebGl2Renderer(canvas, packed, VIEW_WIDTH, VIEW_HEIGHT)
            : await createWebGpuRenderer(
              canvas, packed, VIEW_WIDTH, VIEW_HEIGHT, diagnostics, true, true,
            );
          Object.assign(environment, renderer.environment);
          const gpuOff = await captureGpu(renderer, off);
          const gpuOn = await captureGpu(renderer, on);
          Object.assign(row, compare(referenceOn, gpuOn));
          row.gridCoverage = darkening(gpuOff, gpuOn) / referenceDarkening;
          if (diagnostics.length) row.error = diagnostics.join('; ');
        } catch (error) {
          row.error = error instanceof Error ? error.message : String(error);
        } finally {
          renderer?.destroy();
        }
        rows.push(row);
      }
    }
  }

  return {
    schema: 1,
    userAgent: navigator.userAgent,
    devicePixelRatio: window.devicePixelRatio,
    environment,
    rows,
  };
}
