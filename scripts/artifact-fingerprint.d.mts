type ArtifactKind = 'wasm' | 'wgsl' | 'figures';
export const requiredWgslFiles: readonly string[];
export const requiredFigureFiles: readonly string[];
export function checkStamp(kind: ArtifactKind | 'source'): string | null;
export function writeStamp(kind: ArtifactKind | 'source', inputs?: Record<string, string>): void;
