// One WebGPU adapter and device shared by every WebGPU renderer, with failure fan-out.

let sharedWebGpuAdapter: Promise<GPUAdapter> | null = null;
let sharedWebGpu: Promise<{ adapter: GPUAdapter; device: GPUDevice }> | null = null;
const sharedWebGpuFailureListeners = new WeakMap<
  GPUDevice,
  Set<(message: string) => void>
>();

export async function sharedWebGpuDevice(
  allowFallbackAdapter = true,
): Promise<{ adapter: GPUAdapter; device: GPUDevice }> {
  if (!sharedWebGpuAdapter) {
    sharedWebGpuAdapter = (async () => {
      if (!navigator.gpu) throw new Error('WebGPU is unavailable.');
      const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
      if (!adapter) throw new Error('No WebGPU adapter is available.');
      return adapter;
    })().catch((error) => {
      sharedWebGpuAdapter = null;
      throw error;
    });
  }
  const adapter = await sharedWebGpuAdapter;
  if (!allowFallbackAdapter && adapter.info.isFallbackAdapter) {
    throw new Error('WebGPU selected a software fallback adapter for interactive rendering.');
  }
  if (!sharedWebGpu) {
    sharedWebGpu = (async () => {
      const requiredFeatures: GPUFeatureName[] =
        adapter.features.has('timestamp-query') ? ['timestamp-query'] : [];
      // The default 256 MiB buffer limit is below large animated scenes on many GPUs.
      const maxBufferSize = adapter.limits?.maxBufferSize;
      const device = await adapter.requestDevice({
        requiredFeatures,
        ...(maxBufferSize ? { requiredLimits: { maxBufferSize } } : {}),
      });
      device.lost.then(() => {
        sharedWebGpu = null;
        // A lost device can invalidate its adapter; request a fresh one next time.
        sharedWebGpuAdapter = null;
      });
      return { adapter, device };
    })().catch((error) => {
      sharedWebGpu = null;
      throw error;
    });
  }
  return sharedWebGpu;
}

export function subscribeToWebGpuFailures(
  device: GPUDevice,
  listener: (message: string) => void,
): () => void {
  let listeners = sharedWebGpuFailureListeners.get(device);
  if (!listeners) {
    listeners = new Set();
    sharedWebGpuFailureListeners.set(device, listeners);
    device.lost.then((info) => {
      if (info.reason === 'destroyed') return;
      const message = `WebGPU device lost: ${info.message || info.reason}`;
      listeners?.forEach((subscriber) => subscriber(message));
    });
    device.addEventListener('uncapturederror', (event) => {
      const message = `WebGPU error: ${event.error.message}`;
      listeners?.forEach((subscriber) => subscriber(message));
    });
  }
  listeners.add(listener);
  return () => listeners?.delete(listener);
}
