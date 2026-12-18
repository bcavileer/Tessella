export type ArtifactKind = 'wasm' | 'wgsl' | 'figures' | 'ledger' | 'source';
export const requiredWgslFiles: readonly string[];
export const requiredFigureFiles: readonly string[];
export const requiredLedgerFiles: readonly string[];
export function checkStamp(kind: ArtifactKind, options?: { outputRoot?: string }): string | null;
export function writeStamp(kind: ArtifactKind, inputs?: Record<string, string>): void;
export function snapshotInputs(kind: ArtifactKind): Record<string, string>;
export function inputsKey(kind: ArtifactKind): string;
export function withArtifactDependencies(kinds: readonly ArtifactKind[]): ArtifactKind[];
