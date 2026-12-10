import { Tile } from '@/types/tiling';
import { decodeLeanTiles } from './lean-geometry-buffer';

const GENERATOR_ENTRY = 'TessellaWasm.Generator.rhombitrihexagonal';

export interface VirProgram {
  call(name: string, ...args: number[]): unknown;
  dispose(): void;
}

interface VirModule {
  createProgram(options: {
    runtimeManifestUrl: URL;
    programManifestUrl: URL;
  }): Promise<VirProgram>;
}

interface PublishedResources {
  runtimeModule: string;
  runtimeManifest: string;
  programManifest: string;
}

let programPromise: Promise<VirProgram> | null = null;
let hostLoader: () => Promise<VirProgram> = loadProgram;

function appOrigin(): string {
  return globalThis.location?.origin ?? 'http://localhost/';
}

async function loadProgram(): Promise<VirProgram> {
  const baseUrl = (import.meta as ImportMeta & { env: { BASE_URL: string } }).env.BASE_URL;
  const configUrl = new URL('lean-wasm/app.json', new URL(baseUrl, appOrigin()));
  const response = await fetch(configUrl);
  if (!response.ok) {
    throw new Error(`Unable to load Lean geometry resources: HTTP ${response.status}`);
  }
  const config = await response.json() as PublishedResources;
  const runtimeUrl = new URL(config.runtimeModule, configUrl);
  const { createProgram } = await import(/* @vite-ignore */ runtimeUrl.href) as VirModule;
  return createProgram({
    runtimeManifestUrl: new URL(config.runtimeManifest, configUrl),
    programManifestUrl: new URL(config.programManifest, configUrl),
  });
}

export function setLeanGeometryHostLoader(loader: () => Promise<VirProgram>): void {
  hostLoader = loader;
  programPromise = null;
}

export function initializeLeanGeometry(): Promise<VirProgram> {
  programPromise ??= hostLoader().catch((error) => {
    programPromise = null;
    throw error;
  });
  return programPromise;
}

export async function generateLeanRhombitrihexagonal(
  minX: number,
  minY: number,
  maxX: number,
  maxY: number,
  tileSize: number,
): Promise<Tile[]> {
  const program = await initializeLeanGeometry();
  return decodeLeanTiles(program.call(
    GENERATOR_ENTRY,
    minX,
    minY,
    maxX,
    maxY,
    tileSize,
  ));
}
