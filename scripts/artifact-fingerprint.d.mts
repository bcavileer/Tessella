type ArtifactKind = 'wasm' | 'wgsl';
export const requiredWgslFiles: readonly string[];
export function checkStamp(kind: ArtifactKind): string | null;
export function writeStamp(kind: ArtifactKind): void;
