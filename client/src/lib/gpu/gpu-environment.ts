import type { GpuEnvironment } from './gpu-types';

export async function queryGpuEnvironment(): Promise<Partial<GpuEnvironment>> {
  const canvas = document.createElement('canvas');
  const environment: Partial<GpuEnvironment> = {};
  const gl = canvas.getContext('webgl2');
  if (gl) {
    const debug = gl.getExtension('WEBGL_debug_renderer_info');
    environment.webgl2Renderer = debug
      ? String(gl.getParameter(debug.UNMASKED_RENDERER_WEBGL))
      : String(gl.getParameter(gl.RENDERER));
    environment.webgl2Vendor = debug
      ? String(gl.getParameter(debug.UNMASKED_VENDOR_WEBGL))
      : String(gl.getParameter(gl.VENDOR));
  }
  if (navigator.gpu) {
    const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
    if (adapter) {
      environment.webgpuVendor = adapter.info.vendor;
      environment.webgpuArchitecture = adapter.info.architecture;
      environment.webgpuDescription = adapter.info.description;
      environment.webgpuFallbackAdapter = adapter.info.isFallbackAdapter;
      environment.webgpuTimestampQuery = adapter.features.has('timestamp-query');
    }
  }
  return environment;
}
