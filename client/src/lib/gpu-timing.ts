import { performanceCapture } from './performance-capture';

let lastSample = -Infinity;
let lastSession: number | null = null;
let pending = 0;

export interface GpuTimingSample {
  timestampWrites: GPURenderPassTimestampWrites;
  resolve(encoder: GPUCommandEncoder): void;
  read(): void;
  cancel(error: unknown): void;
}

export function sampleGpuRender(device: GPUDevice, label: string): GpuTimingSample | null {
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
    queries = device.createQuerySet({ type: 'timestamp', count: 2 });
    resolve = device.createBuffer({ size: 16, usage: GPUBufferUsage.QUERY_RESOLVE | GPUBufferUsage.COPY_SRC });
    readback = device.createBuffer({ size: 16, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
  } catch (error) {
    queries?.destroy();
    resolve?.destroy();
    readback?.destroy();
    pending--;
    performanceCapture.gpuFinish(session, label, null, error instanceof Error ? error.message : String(error));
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
  return {
    timestampWrites: { querySet, beginningOfPassWriteIndex: 0, endOfPassWriteIndex: 1 },
    resolve(encoder) {
      encoder.resolveQuerySet(querySet, 0, 2, resolveBuffer, 0);
      encoder.copyBufferToBuffer(resolveBuffer, 0, readbackBuffer, 0, 16);
    },
    read() {
      void readbackBuffer.mapAsync(GPUMapMode.READ).then(() => {
        const values = new BigUint64Array(readbackBuffer.getMappedRange());
        const duration = values[1] >= values[0] ? Number(values[1] - values[0]) / 1e6 : null;
        readbackBuffer.unmap();
        performanceCapture.gpuFinish(session, label, duration, duration === null ? 'Timestamp order was invalid.' : undefined);
      }).catch((error: unknown) => {
        performanceCapture.gpuFinish(session, label, null, error instanceof Error ? error.message : String(error));
      }).finally(cleanup);
    },
    cancel(error) {
      performanceCapture.gpuFinish(session, label, null, error instanceof Error ? error.message : String(error));
      cleanup();
    },
  };
}
