import { INITIAL_STATE } from '@/tilings/scene/state';
import { DEFAULT_MOTION } from '@/tilings/scene/state';
import { SceneGeometry, generateFlatGeometryAsync, generateGeometryAsync, geometryGenerationBounds } from '@/tilings/scene/visible-geometry';
import { TilingRenderer } from '../../canvas/renderer';
import { TilingState } from '@/tilings/scene/state';
import { createWebGl2Renderer } from '../webgl';
import { createWebGpuRenderer } from '../webgpu';
import { packScene } from '../packing';
import { queryGpuEnvironment } from '../environment';
import type { GpuEnvironment } from '../types';
import { runPenroseCompute } from './penrose-compute';
import { initializeNativeCore } from '@/lean/core';
import { forEachGeneratorRecord } from '@/tilings/generate/boundary';
import { planPenroseCoreRequest } from '@/tilings/generate/penrose-planning';

export type BenchmarkRenderer = 'canvas' | 'webgl2' | 'webgpu';

export interface BenchmarkScene {
  id: string;
  name: string;
  state: TilingState;
  animated: boolean;
}

export interface FrameStatistics {
  samples: number;
  jsMsP50: number;
  jsMsP95: number;
  frameMsP50: number;
  frameMsP95: number;
  frameMsP99: number;
  fps: number;
}

export interface BenchmarkRun {
  schema: 1;
  scene: string;
  renderer: BenchmarkRenderer;
  tileCount: number;
  generationMs: number;
  uploadMs: number;
  uncapped: FrameStatistics;
  paced30: FrameStatistics;
  pixelMismatch: number | null;
  pixelMeanAbsoluteError: number | null;
  pixelMismatchTolerance4: number | null;
  diagnostics: string[];
}

export interface BenchmarkResult {
  schema: 2;
  benchmarkVersion: string;
  startedAt: string;
  finishedAt: string;
  userAgent: string;
  dpr: number;
  width: number;
  height: number;
  measuredRefreshHz: number | null;
  graphics: Partial<GpuEnvironment>;
  runs: BenchmarkRun[];
  computeRuns: BenchmarkComputeRun[];
}

export interface BenchmarkComputeRun {
  schema: 1;
  variant: 'P2' | 'P3';
  cpuHalfTiles: number;
  gpuHalfTiles: number;
  cpuGenerationMsP50: number;
  cpuGenerationMsP95: number;
  gpuColdSetupMs: number;
  gpuColdPipelineMs: number;
  gpuColdComputeMs: number;
  gpuWarmComputeMsP50: number;
  gpuWarmComputeMsP95: number;
  gpuWaitMsP50: number;
  gpuReadbackMsP50: number;
  gpuDrawSubmissionMs: number;
  gpuDrawCompletionMs: number;
  nonBackgroundPixels: number;
  timestampQuerySupported: boolean;
  timestampTicks: string | null;
  maxStorageBufferBindingSize: number;
  maxBufferSize: number;
  maxComputeWorkgroupsPerDimension: number;
  steps: number;
  capacity: number;
  diagnostics: string[];
}

export interface BenchmarkSample {
  run: BenchmarkRun;
  pixels: Uint8ClampedArray | null;
}

const staticScene = (id: string, name: string, updates: Partial<TilingState>): BenchmarkScene => ({
  id,
  name,
  state: {
    ...INITIAL_STATE,
    ...updates,
    motion: { ...DEFAULT_MOTION },
    patternParams: { ...INITIAL_STATE.patternParams, ...updates.patternParams },
  },
  animated: false,
});

export const BENCHMARK_SCENES: BenchmarkScene[] = [
  staticScene('square', 'Square', {
    currentTiling: 'square',
    colorScheme: 'rainbow',
  }),
  staticScene('hexagonal-dense', 'Hexagonal, dense', {
    currentTiling: 'hexagonal',
    colorScheme: 'ocean',
    tileSize: 10,
  }),
  staticScene('penrose-p3', 'Penrose P3', {
    currentTiling: 'penrose',
    colorScheme: 'rainbow',
  }),
  staticScene('penrose-p3-dense', 'Penrose P3, detail 7', {
    currentTiling: 'penrose',
    colorScheme: 'rainbow',
    patternParams: { penroseType: 'P3', iterations: 7 },
  }),
  staticScene('penrose-p2-dense', 'Penrose P2, detail 7', {
    currentTiling: 'penrose',
    colorScheme: 'sunset',
    patternParams: { penroseType: 'P2', iterations: 7 },
  }),
  staticScene('penrose-p1-dense', 'Penrose P1, detail 7', {
    currentTiling: 'penrose',
    colorScheme: 'earth',
    patternParams: { penroseType: 'P1', iterations: 7 },
  }),
  {
    id: 'animated-color-rotation',
    name: 'Animated color and rotation',
    state: {
      ...INITIAL_STATE,
      currentTiling: 'penrose',
      colorScheme: 'rainbow',
      patternParams: { ...INITIAL_STATE.patternParams, penroseType: 'P3', iterations: 6 },
      motion: {
        ...DEFAULT_MOTION,
        rotate: true,
        colors: 'staggered',
        rotationSpeed: 1,
        colorSpeed: 1,
      },
    },
    animated: true,
  },
];

function percentile(values: number[], fraction: number): number {
  if (!values.length) return 0;
  const ordered = [...values].sort((a, b) => a - b);
  const index = Math.min(ordered.length - 1, Math.max(0, Math.ceil(fraction * ordered.length) - 1));
  return ordered[index];
}

export function frameStatistics(jsTimes: number[], frameTimes: number[]): FrameStatistics {
  const meanFrame = frameTimes.reduce((sum, value) => sum + value, 0) / Math.max(1, frameTimes.length);
  return {
    samples: frameTimes.length,
    jsMsP50: percentile(jsTimes, 0.5),
    jsMsP95: percentile(jsTimes, 0.95),
    frameMsP50: percentile(frameTimes, 0.5),
    frameMsP95: percentile(frameTimes, 0.95),
    frameMsP99: percentile(frameTimes, 0.99),
    fps: meanFrame > 0 ? 1000 / meanFrame : 0,
  };
}

interface CanvasFrameSource {
  renderer: TilingRenderer;
  geometry: SceneGeometry[];
}

async function prepareCanvas(canvas: HTMLCanvasElement, scene: BenchmarkScene): Promise<CanvasFrameSource & { generationMs: number }> {
  const context = canvas.getContext('2d');
  if (!context) throw new Error('Canvas 2D is unavailable.');
  context.setTransform(1, 0, 0, 1, 0, 0);
  const renderer = new TilingRenderer(context, canvas.width, canvas.height);
  const generationStart = performance.now();
  const geometry = await generateGeometryAsync(
    scene.state.currentTiling,
    scene.state,
    canvas.width,
    canvas.height,
  );
  return { renderer, geometry, generationMs: performance.now() - generationStart };
}

function requestFrames(
  count: number,
  intervalMs: number | null,
  draw: (phase: number) => void,
): Promise<{ jsTimes: number[]; frameTimes: number[] }> {
  return new Promise((resolve) => {
    const jsTimes: number[] = [];
    const frameTimes: number[] = [];
    let previous = 0;
    let nextDraw = 0;
    let phase = 0;

    const frame = (time: number) => {
      if (intervalMs !== null && time + 0.5 < nextDraw) {
        requestAnimationFrame(frame);
        return;
      }
      if (previous) frameTimes.push(time - previous);
      previous = time;
      nextDraw = time + (intervalMs ?? 0);
      const start = performance.now();
      draw(phase);
      jsTimes.push(performance.now() - start);
      phase++;
      if (phase < count) {
        requestAnimationFrame(frame);
      } else {
        resolve({ jsTimes, frameTimes });
      }
    };
    requestAnimationFrame(frame);
  });
}

async function runTimedFrames(
  scene: BenchmarkScene,
  draw: (phase: number) => void,
  uncappedCount = 60,
  pacedCount = 30,
): Promise<{ uncapped: FrameStatistics; paced30: FrameStatistics }> {
  draw(0);
  await requestFrames(2, null, draw);
  const uncapped = await requestFrames(uncappedCount, null, draw);
  const paced30 = await requestFrames(pacedCount, 1000 / 30, draw);
  return {
    uncapped: frameStatistics(uncapped.jsTimes, uncapped.frameTimes),
    paced30: frameStatistics(paced30.jsTimes, paced30.frameTimes),
  };
}

function capturePixels(canvas: HTMLCanvasElement): Uint8ClampedArray | null {
  const target = document.createElement('canvas');
  target.width = canvas.width;
  target.height = canvas.height;
  const context = target.getContext('2d', { willReadFrequently: true });
  if (!context) return null;
  context.drawImage(canvas, 0, 0);
  return context.getImageData(0, 0, target.width, target.height).data;
}

export interface PixelDifference {
  exactMismatch: number | null;
  meanAbsoluteError: number | null;
  mismatchTolerance4: number | null;
}

export function pixelDifference(reference: Uint8ClampedArray | null, pixels: Uint8ClampedArray | null): PixelDifference {
  if (!reference || !pixels || reference.length !== pixels.length) {
    return { exactMismatch: null, meanAbsoluteError: null, mismatchTolerance4: null };
  }
  let exactMismatches = 0;
  let tolerantMismatches = 0;
  let absoluteError = 0;
  let samples = 0;
  let channels = 0;
  for (let index = 0; index < reference.length; index += 4) {
    let maxError = 0;
    for (let channel = 0; channel < 4; channel++) {
      const error = Math.abs(reference[index + channel] - pixels[index + channel]);
      absoluteError += error;
      maxError = Math.max(maxError, error);
      channels++;
    }
    if (maxError !== 0) exactMismatches++;
    if (maxError > 4) tolerantMismatches++;
    samples++;
  }
  return {
    exactMismatch: samples ? exactMismatches / samples : 0,
    meanAbsoluteError: channels ? absoluteError / channels : 0,
    mismatchTolerance4: samples ? tolerantMismatches / samples : 0,
  };
}

export async function runCanvasBenchmark(
  canvas: HTMLCanvasElement,
  scene: BenchmarkScene,
  diagnostics: string[],
): Promise<BenchmarkSample> {
  const prepared = await prepareCanvas(canvas, scene);
  const baseState = scene.state;
  const draw = (phase: number) => {
    const fraction = (phase % 600) / 600;
    const options = scene.animated
      ? { ...baseState, motion: { ...baseState.motion, colorPhase: fraction, rotationPhase: fraction } }
      : baseState;
    prepared.renderer.renderGeometry(prepared.geometry, options);
  };

  const timed = await runTimedFrames(scene, draw);
  const comparisonOptions = {
    ...scene.state,
    renderStyle: { ...scene.state.renderStyle, gridVisible: false },
  };
  prepared.renderer.renderGeometry(prepared.geometry, comparisonOptions);
  return {
    run: {
    schema: 1,
    scene: scene.id,
    renderer: 'canvas',
    tileCount: prepared.geometry.length,
    generationMs: prepared.generationMs,
    uploadMs: 0,
    uncapped: timed.uncapped,
    paced30: timed.paced30,
    pixelMismatch: null,
    pixelMeanAbsoluteError: null,
    pixelMismatchTolerance4: null,
    diagnostics,
    },
    pixels: capturePixels(canvas),
  };
}

export async function runGpuBenchmark(
  canvas: HTMLCanvasElement,
  scene: BenchmarkScene,
  renderer: Exclude<BenchmarkRenderer, 'canvas'>,
  reference: Uint8ClampedArray | null,
  diagnostics: string[],
): Promise<BenchmarkSample & { environment: Partial<GpuEnvironment> }> {
  const generationStart = performance.now();
  const geometry = await generateFlatGeometryAsync(scene.state.currentTiling, scene.state, canvas.width, canvas.height);
  const generationMs = performance.now() - generationStart;
  const uploadStart = performance.now();
  const packed = packScene(geometry, scene.state);
  const gpu = renderer === 'webgl2'
    ? createWebGl2Renderer(canvas, packed, canvas.width, canvas.height)
    : await createWebGpuRenderer(canvas, packed, canvas.width, canvas.height, diagnostics, true, true);
  const uploadMs = performance.now() - uploadStart;

  try {
    const draw = (phase: number) => {
      const fraction = (phase % 600) / 600;
      const options = scene.animated
        ? { ...scene.state, motion: { ...scene.state.motion, colorPhase: fraction, rotationPhase: fraction } }
        : scene.state;
      gpu.draw(options);
    };
    const softwareAdapter = gpu.environment.webgpuFallbackAdapter === true;
    const timed = await runTimedFrames(scene, draw, softwareAdapter ? 8 : 60, softwareAdapter ? 8 : 30);
    await gpu.flush();
    gpu.draw({
      ...scene.state,
      renderStyle: { ...scene.state.renderStyle, gridVisible: false },
    }, true);
    let pixels: Uint8ClampedArray | null = null;
    try {
      pixels = await gpu.capture();
    } catch (error) {
      diagnostics.push(`GPU pixel readback failed: ${error instanceof Error ? error.message : String(error)}`);
      pixels = capturePixels(canvas);
    }
    const difference = pixelDifference(reference, pixels);
    return {
      run: {
        schema: 1,
        scene: scene.id,
        renderer,
        tileCount: geometry.length,
        generationMs,
        uploadMs,
        uncapped: timed.uncapped,
        paced30: timed.paced30,
        pixelMismatch: difference.exactMismatch,
        pixelMeanAbsoluteError: difference.meanAbsoluteError,
        pixelMismatchTolerance4: difference.mismatchTolerance4,
        diagnostics,
      },
      pixels,
      environment: gpu.environment,
    };
  } finally {
    gpu.destroy();
  }
}

export async function runPenroseComputeBenchmark(
  canvas: HTMLCanvasElement,
  scene: BenchmarkScene,
  variant: 'P2' | 'P3',
): Promise<BenchmarkComputeRun> {
  const state = {
    ...scene.state,
    patternParams: { ...scene.state.patternParams, penroseType: variant },
  };
  const bounds = geometryGenerationBounds(
    'penrose',
    state,
    canvas.width,
    canvas.height,
  );
  const detail = state.patternParams.iterations ?? 4;
  const request = {
    tiling: variant === 'P2' ? 'penrose-p2' as const : 'penrose-p3' as const,
    bounds,
    tileSize: state.tileSize,
    detail,
  };
  const { plan, rotationSteps, unitBounds } = planPenroseCoreRequest(
    bounds,
    state.tileSize,
    { ...state.patternParams, penroseType: variant, iterations: detail },
    variant,
  );
  const core = await initializeNativeCore();
  const generate = () => variant === 'P2'
    ? core.penroseP2(
      plan.radius, rotationSteps, plan.steps,
      unitBounds.minX, unitBounds.minY, unitBounds.maxX, unitBounds.maxY,
    )
    : core.penroseP3(
      plan.radius, rotationSteps, plan.steps,
      unitBounds.minX, unitBounds.minY, unitBounds.maxX, unitBounds.maxY,
    );
  const countHalfTiles = (buffer: Float64Array) => {
    let count = 0;
    forEachGeneratorRecord(buffer, request, (_offset, vertexCount) => {
      count += vertexCount === 4 ? 2 : 1;
    });
    return count;
  };
  const cpuSamples: number[] = [];
  let cpuHalfTiles = countHalfTiles(generate());
  for (let sample = 0; sample < 5; sample++) {
    const cpuStart = performance.now();
    cpuHalfTiles = countHalfTiles(generate());
    cpuSamples.push(performance.now() - cpuStart);
  }
  const diagnostics: string[] = [];
  try {
    const cold = await runPenroseCompute(plan, variant, canvas);
    const firstDraw = await cold.drawBenchmark({
      width: canvas.width,
      height: canvas.height,
      panX: state.panX,
      panY: state.panY,
      zoom: state.zoomLevel,
      rotation: state.rotation,
    });
    const warm: Awaited<ReturnType<typeof runPenroseCompute>>[] = [];
    for (let sample = 0; sample < 3; sample++) {
      const current = await runPenroseCompute(plan, variant, canvas);
      warm.push(current);
    }
    const all = [cold, ...warm];
    for (const gpu of all) {
      if (gpu.halfTileCount !== cpuHalfTiles) {
        diagnostics.push(`Half-tile count differs from Lean/Wasm: ${gpu.halfTileCount} vs ${cpuHalfTiles}.`);
      }
    }
    if (cold.halfTileCount >= cold.capacity) {
      diagnostics.push('Compute output reached its safety capacity.');
    }
    if (!firstDraw || typeof firstDraw.nonBackgroundPixels !== 'number') {
      throw new Error('Stale benchmark code: hard-reload the page (Ctrl+Shift+R) and run again.');
    }
    if (firstDraw.nonBackgroundPixels === 0) {
      diagnostics.push('Indirect draw produced no non-background pixels in the sample.');
    }
    const result = {
      schema: 1 as const,
      variant,
      cpuHalfTiles,
      gpuHalfTiles: cold.halfTileCount,
      cpuGenerationMsP50: percentile(cpuSamples, 0.5),
      cpuGenerationMsP95: percentile(cpuSamples, 0.95),
      gpuColdSetupMs: cold.setupMs,
      gpuColdPipelineMs: cold.pipelineMs,
      gpuColdComputeMs: cold.computeMs,
      gpuWarmComputeMsP50: percentile(warm.map((sample) => sample.computeMs), 0.5),
      gpuWarmComputeMsP95: percentile(warm.map((sample) => sample.computeMs), 0.95),
      gpuWaitMsP50: percentile(warm.map((sample) => sample.waitMs), 0.5),
      gpuReadbackMsP50: percentile(warm.map((sample) => sample.readbackMs), 0.5),
      gpuDrawSubmissionMs: firstDraw.submissionMs,
      gpuDrawCompletionMs: firstDraw.completionMs,
      nonBackgroundPixels: firstDraw.nonBackgroundPixels,
      timestampQuerySupported: cold.timestampQuerySupported,
      timestampTicks: cold.timestampTicks?.toString() ?? null,
      maxStorageBufferBindingSize: cold.limits.maxStorageBufferBindingSize,
      maxBufferSize: cold.limits.maxBufferSize,
      maxComputeWorkgroupsPerDimension: cold.limits.maxComputeWorkgroupsPerDimension,
      steps: plan.steps,
      capacity: cold.capacity,
      diagnostics,
    };
    all.forEach((sample) => sample.destroy());
    return result;
  } catch (error) {
    return {
      schema: 1,
      variant,
      cpuHalfTiles,
      gpuHalfTiles: 0,
      cpuGenerationMsP50: percentile(cpuSamples, 0.5),
      cpuGenerationMsP95: percentile(cpuSamples, 0.95),
      gpuColdSetupMs: 0,
      gpuColdPipelineMs: 0,
      gpuColdComputeMs: 0,
      gpuWarmComputeMsP50: 0,
      gpuWarmComputeMsP95: 0,
      gpuWaitMsP50: 0,
      gpuReadbackMsP50: 0,
      gpuDrawSubmissionMs: 0,
      gpuDrawCompletionMs: 0,
      nonBackgroundPixels: 0,
      timestampQuerySupported: false,
      timestampTicks: null,
      maxStorageBufferBindingSize: 0,
      maxBufferSize: 0,
      maxComputeWorkgroupsPerDimension: 0,
      steps: plan.steps,
      capacity: 0,
      diagnostics: [error instanceof Error ? error.message : String(error)],
    };
  }
}

export { queryGpuEnvironment };

export async function measureRefreshRate(): Promise<number | null> {
  try {
    const intervals = await requestFrames(12, null, () => undefined);
    const value = intervals.frameTimes.reduce((sum, item) => sum + item, 0) /
      Math.max(1, intervals.frameTimes.length);
    return value > 0 ? Math.round(1000 / value) : null;
  } catch {
    return null;
  }
}
