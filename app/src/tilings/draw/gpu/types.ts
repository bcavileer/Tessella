import type { Point } from '@/tilings/generate/polygon';
import type { RenderOptions } from '@/tilings/scene/state';

export interface GpuRenderer {
  draw(options: RenderOptions, capture?: boolean): void;
  updateScene(packed: PackedScene): void;
  subscribeFailure(listener: (message: string) => void): () => void;
  capture(): Promise<Uint8ClampedArray | null>;
  flush(): Promise<void>;
  destroy(): void;
  failure(): string | null;
}

export interface PackedScene {
  origin?: Point;
  /** Fill triangles: position.xy, hsl, colorOffset per vertex. */
  vertices: Float32Array;
  triangleVertexCount: number;
  /** Grid edges: start.xy, end.xy per instance. */
  edges: Float32Array;
  edgeCount: number;
  /** World bounds per spatial chunk: minX, minY, maxX, maxY. */
  chunkBounds: Float64Array;
  /** Per chunk: firstVertex, vertexCount, firstEdge, edgeCount. Chunks are stored in buffer order. */
  chunkRanges: Uint32Array;
}

export interface DrawRun {
  firstVertex: number;
  vertexCount: number;
  firstEdge: number;
  edgeCount: number;
}

export interface GpuEnvironment {
  webgl2Renderer: string | null;
  webgl2Vendor: string | null;
  webgpuVendor: string | null;
  webgpuArchitecture: string | null;
  webgpuDescription: string | null;
  webgpuFallbackAdapter: boolean | null;
  webgpuTimestampQuery: boolean;
}
