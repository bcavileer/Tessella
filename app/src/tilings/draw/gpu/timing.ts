import { createPassTimestamps } from '@/gpu/pass-timestamps';
import { performanceCapture } from '../performance-capture';

let lastSample = -Infinity;
let lastSession: number | null = null;
let pending = 0;

export interface GpuTimingSample {
  timestampWrites: GPURenderPassTimestampWrites;
  passWrites(index: number): GPURenderPassTimestampWrites;
  resolve(encoder: GPUCommandEncoder): void;
  read(): void;
  cancel(error: unknown): void;
}

// With several pass names, each pass is timed separately and the total spans all of them.
export function sampleGpuRender(
  device: GPUDevice, label: string, passNames: readonly string[] = [], detail: Record<string, number> = {},
): GpuTimingSample | null {
  const passCount = Math.max(1, passNames.length);
  if (!performanceCapture.isRecording()) return null;
  const currentSession = performanceCapture.recordingSession();
  if (currentSession !== lastSession) {
    lastSample = -Infinity;
    lastSession = currentSession;
  }
  const now = performance.now();
  if (now - lastSample < 1000) return null;
  lastSample = now;
  const supported = device.features.has('timestamp-query');
  performanceCapture.gpuCapability(supported ? 'supported' : 'unsupported');
  if (!supported) {
    performanceCapture.gpuUnavailable();
    return null;
  }
  if (pending >= 2) {
    performanceCapture.gpuSkip();
    return null;
  }
  const session = performanceCapture.gpuBegin();
  if (session === null) return null;
  pending++;
  let timestamps;
  try {
    timestamps = createPassTimestamps(device, passCount);
  } catch (error) {
    pending--;
    performanceCapture.gpuFinish(session, label, null, error instanceof Error ? error.message : String(error), undefined, detail);
    return null;
  }
  const { passWrites, resolve, read, destroy } = timestamps;
  const cleanup = () => {
    destroy();
    pending--;
  };
  return {
    timestampWrites: passWrites(0),
    passWrites,
    resolve,
    read() {
      void read().then((values) => {
        const span = (begin: number, end: number) => values[end] >= values[begin]
          ? Number(values[end] - values[begin]) / 1e6
          : null;
        const duration = span(0, values.length - 1);
        const passes = passNames.length ? Object.fromEntries(passNames.map((name, i) => [name, span(i * 2, i * 2 + 1)])) : undefined;
        const ordered = duration !== null && (!passes || Object.values(passes).every((value) => value !== null));
        performanceCapture.gpuFinish(
          session, label, ordered ? duration : null, ordered ? undefined : 'Timestamp order was invalid.', passes, detail,
        );
      }).catch((error: unknown) => {
        performanceCapture.gpuFinish(session, label, null, error instanceof Error ? error.message : String(error), undefined, detail);
      }).finally(cleanup);
    },
    cancel(error) {
      performanceCapture.gpuFinish(session, label, null, error instanceof Error ? error.message : String(error), undefined, detail);
      cleanup();
    },
  };
}
