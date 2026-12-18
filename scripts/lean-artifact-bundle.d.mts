import type { ArtifactKind } from './artifact-fingerprint.mjs';

export const releaseTag: string;
export const defaultBaseUrl: string;
export function bundleName(kind: ArtifactKind, key: string): string;
export function packBundle(kind: ArtifactKind, directory: string): string;
export function fetchBundle(
  kind: ArtifactKind,
  options?: { baseUrl?: string; timeoutMs?: number },
): Promise<{ installed: true } | { installed: false; reason: string }>;
export function assetsToPrune<Asset extends { name: string; createdAt: string }>(
  assets: readonly Asset[],
  keep: number,
): Asset[];
