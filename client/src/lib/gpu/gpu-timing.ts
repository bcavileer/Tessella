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
  const queryCount = passCount * 2;
  const bytes = queryCount * 8;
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
  let queries: GPUQuerySet | undefined;
  let resolve: GPUBuffer | undefined;
  let readback: GPUBuffer | undefined;
  try {
    queries = device.createQuerySet({ type: 'timestamp', count: queryCount });
    resolve = device.createBuffer({ size: bytes, usage: GPUBufferUsage.QUERY_RESOLVE | GPUBufferUsage.COPY_SRC });
    readback = device.createBuffer({ size: bytes, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
  } catch (error) {
    queries?.destroy();
    resolve?.destroy();
    readback?.destroy();
    pending--;
    performanceCapture.gpuFinish(session, label, null, error instanceof Error ? error.message : String(error), undefined, detail);
    return null;
  }
  const querySet = queries;
  const resolveBuffer = resolve;
  const readbackBuffer = readback;
  const cleanup = () => {
    querySet.destroy();
    resolveBuffer.destroy();
    readbackBuffer.destroy();
    pending--;
  };
  const passWrites = (index: number): GPURenderPassTimestampWrites => ({
    querySet, beginningOfPassWriteIndex: index * 2, endOfPassWriteIndex: index * 2 + 1,
  });
  return {
    timestampWrites: passWrites(0),
    passWrites,
    resolve(encoder) {
      encoder.resolveQuerySet(querySet, 0, queryCount, resolveBuffer, 0);
      encoder.copyBufferToBuffer(resolveBuffer, 0, readbackBuffer, 0, bytes);
    },
    read() {
      void readbackBuffer.mapAsync(GPUMapMode.READ).then(() => {
        const values = new BigUint64Array(readbackBuffer.getMappedRange().slice(0));
        readbackBuffer.unmap();
        const span = (begin: number, end: number) => values[end] >= values[begin]
          ? Number(values[end] - values[begin]) / 1e6
          : null;
        const duration = span(0, queryCount - 1);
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
