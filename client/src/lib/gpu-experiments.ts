// Temporary URL switches for GPU performance experiments.
export interface GpuExperiments {
  gridDedup: boolean;
  uncapped: boolean;
  periodicWgsl: boolean;
}

export function readGpuExperiments(search: string): GpuExperiments {
  const params = new URLSearchParams(search);
  return {
    gridDedup: params.get('gridDedup') !== '0',
    uncapped: params.get('uncapped') === '1',
    periodicWgsl: params.get('periodicWgsl') === '1',
  };
}

// Workers cannot see the page URL, so they receive these values in their requests instead.
export const gpuExperiments: GpuExperiments = readGpuExperiments(
  typeof window === 'undefined' ? '' : window.location.search,
);
