// Temporary URL switches for GPU performance experiments: ?gridDedup=0 and ?uncapped=1.
export interface GpuExperiments {
  gridDedup: boolean;
  uncapped: boolean;
}

export function readGpuExperiments(search: string): GpuExperiments {
  const params = new URLSearchParams(search);
  return { gridDedup: params.get('gridDedup') !== '0', uncapped: params.get('uncapped') === '1' };
}

// Workers cannot see the page URL, so they receive these values in their requests instead.
export const gpuExperiments: GpuExperiments = readGpuExperiments(
  typeof window === 'undefined' ? '' : window.location.search,
);
