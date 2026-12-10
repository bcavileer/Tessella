import { createLeanVirRuntime } from '../generated/lean-vir-worker';
import { setLeanGeometryHostLoader } from '../client/src/lib/lean-geometry';

let runtimePromise: ReturnType<typeof createLeanVirRuntime> | null = null;

function runtime() {
  runtimePromise ??= createLeanVirRuntime().catch((error: unknown) => {
    runtimePromise = null;
    throw error;
  });
  return runtimePromise;
}

export function useLeanWorkerHost(): void {
  setLeanGeometryHostLoader(runtime);
}
