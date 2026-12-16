export interface CanvasState {
  width: number;
  height: number;
  context: CanvasRenderingContext2D | null;
  tileCount: number;
  renderTime: number;
  buildTime?: number;
  geometryBuildTime?: number;
  frameTime?: number;
  fps: number;
  renderer: 'webgpu' | 'webgl2' | 'canvas';
  rendererFallback: string | null;
  rendererDetail: string | null;
  tileCountAvailable: boolean;
}
