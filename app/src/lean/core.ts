// Loads the WebAssembly build of the native core (scripts/build-lean-wasm.mjs)
// and calls its generators. Works in Node and in browsers: the module needs only
// a handful of WASI preview 1 imports, which are stubbed here.
//
// The module keeps its latest result inside its own linear memory, so every call
// copies the doubles out into a fresh Float64Array before returning.

export interface NativeCore {
  /** E8 graph: version, counts, doubled 8D coordinates, edge pairs, orbit IDs. */
  e8Graph(): Float64Array;
  /** 600-cell: version, simplex counts, exact ZPhi coefficients, simplex indices. */
  cell600(): Float64Array;
  /** P1 tiles as `[kind, vertexCount, x, y, ...]` records. */
  penroseP1(
    edge: number, depth: number, minX: number, minY: number, maxX: number, maxY: number,
  ): Float64Array;
  /** Ammann–Beenker tiles as `[kind, vertexCount, x, y, ...]` records. */
  ammannBeenker(
    minX: number, minY: number, maxX: number, maxY: number, tileSize: number,
  ): Float64Array;
  /** Exact-window Ammann–Beenker tiles with four shift numerators over 10,000. */
  ammannBeenkerWindow(
    minX: number, minY: number, maxX: number, maxY: number, tileSize: number,
    s0: number, s1: number, s2: number, s3: number,
  ): Float64Array;
  /** Periodic tiles as `[kind, vertexCount, x, y, ...]` records. */
  periodic(
    tiling: number, variant: number, param: number,
    minX: number, minY: number, maxX: number, maxY: number, tileSize: number,
  ): Float64Array;
  /** Size of the module's linear memory, which only grows. Steady-state calls must not raise it. */
  memoryBytes(): number;
  /**
   * Pruned exact P2 tiles. The wheel is exact at radius 1, rotated exactly by
   * `rotationSteps` (a whole number from 0 to 9) steps of 36 degrees; the box is
   * in that unit, host-aligned space.
   */
  penroseP2(
    scale: number, rotationSteps: number, depth: number,
    minX: number, minY: number, maxX: number, maxY: number,
  ): Float64Array;
  /**
   * Pruned exact P3 tiles. Same unit-wheel, 36-degree rotation step, and
   * host-aligned box contract as `penroseP2`.
   */
  penroseP3(
    scale: number, rotationSteps: number, depth: number,
    minX: number, minY: number, maxX: number, maxY: number,
  ): Float64Array;
}

export const BROWSER_MAX_PERIODIC_CELLS = 500_000;

export class NativeGeneratorLimitError extends RangeError {
  constructor(message: string) {
    super(message);
    this.name = 'NativeGeneratorLimitError';
  }
}

interface CoreExports {
  memory: WebAssembly.Memory;
  _initialize(): void;
  tessella_init(): number;
  tessella_run_e8_graph(): number;
  tessella_run_cell600(): number;
  tessella_run_periodic(
    a: number, b: number, c: number, d: number, e: number, f: number, g: number, h: number, i: number,
  ): number;
  tessella_run_ammann_beenker(a: number, b: number, c: number, d: number, e: number): number;
  tessella_run_ammann_beenker_window(
    a: number, b: number, c: number, d: number, e: number,
    f: number, g: number, h: number, i: number,
  ): number;
  tessella_run_penrose_p1(a: number, b: number, c: number, d: number, e: number, f: number): number;
  tessella_run_penrose_p2(
    a: number, b: number, c: number, d: number, e: number, f: number, g: number,
  ): number;
  tessella_run_penrose_p3(
    a: number, b: number, c: number, d: number, e: number, f: number, g: number,
  ): number;
  tessella_result(): number;
  tessella_release(): void;
}

const ERRNO_SUCCESS = 0;
const ERRNO_BADF = 8;
const ERRNO_SPIPE = 70;

function wasiImports(getMemory: () => WebAssembly.Memory) {
  const view = () => new DataView(getMemory().buffer);
  const bytes = () => new Uint8Array(getMemory().buffer);
  const decoder = new TextDecoder();
  let pending = '';

  return {
    environ_sizes_get(countPtr: number, sizePtr: number) {
      view().setUint32(countPtr, 0, true);
      view().setUint32(sizePtr, 0, true);
      return ERRNO_SUCCESS;
    },
    environ_get: () => ERRNO_SUCCESS,
    clock_time_get(_id: number, _precision: bigint, outPtr: number) {
      view().setBigUint64(outPtr, BigInt(Math.round(performance.now() * 1e6)), true);
      return ERRNO_SUCCESS;
    },
    fd_close: () => ERRNO_SUCCESS,
    fd_fdstat_get(fd: number, outPtr: number) {
      if (fd > 2) return ERRNO_BADF;
      const out = view();
      out.setUint8(outPtr, 2); // character device
      out.setUint16(outPtr + 2, 0, true);
      out.setBigUint64(outPtr + 8, BigInt(0), true);
      out.setBigUint64(outPtr + 16, BigInt(0), true);
      return ERRNO_SUCCESS;
    },
    fd_prestat_get: () => ERRNO_BADF,
    fd_prestat_dir_name: () => ERRNO_BADF,
    fd_read(_fd: number, _iovs: number, _count: number, nreadPtr: number) {
      view().setUint32(nreadPtr, 0, true);
      return ERRNO_SUCCESS;
    },
    fd_seek: () => ERRNO_SPIPE,
    // Only runtime diagnostics write here (panics, fatal errors).
    fd_write(_fd: number, iovs: number, count: number, nwrittenPtr: number) {
      const memory = view();
      let written = 0;
      for (let i = 0; i < count; i++) {
        const pointer = memory.getUint32(iovs + i * 8, true);
        const length = memory.getUint32(iovs + i * 8 + 4, true);
        pending += decoder.decode(bytes().subarray(pointer, pointer + length), { stream: true });
        written += length;
      }
      memory.setUint32(nwrittenPtr, written, true);
      const lines = pending.split('\n');
      pending = lines.pop() ?? '';
      for (const line of lines) console.error(`[lean-native] ${line}`);
      return ERRNO_SUCCESS;
    },
    proc_exit(code: number): never {
      throw new Error(`The native core exited with code ${code}.`);
    },
    random_get(pointer: number, length: number) {
      const target = bytes().subarray(pointer, pointer + length);
      for (let offset = 0; offset < length; offset += 65536) {
        globalThis.crypto.getRandomValues(target.subarray(offset, offset + 65536));
      }
      return ERRNO_SUCCESS;
    },
  };
}

/** Instantiates the core from bytes or a precompiled WebAssembly module. */
export async function instantiateNativeCore(
  wasm: BufferSource | WebAssembly.Module,
  options: { maxPeriodicCells?: number } = {},
): Promise<NativeCore> {
  const maxPeriodicCells = options.maxPeriodicCells ?? BROWSER_MAX_PERIODIC_CELLS;
  if (!Number.isInteger(maxPeriodicCells) || maxPeriodicCells < 1 || maxPeriodicCells > 0xffff_ffff) {
    throw new RangeError('The periodic cell limit must be a positive 32-bit integer.');
  }
  let memory: WebAssembly.Memory | undefined;
  const imports = {
    wasi_snapshot_preview1: wasiImports(() => {
      if (!memory) throw new Error('The native core used its memory before it was ready.');
      return memory;
    }),
  };
  const module = wasm instanceof WebAssembly.Module ? wasm : await WebAssembly.compile(wasm);
  const instance = await WebAssembly.instantiate(module, imports);
  const core = instance.exports as unknown as CoreExports;
  memory = core.memory;
  core._initialize();
  if (core.tessella_init() !== 0) {
    throw new Error('The native core failed to initialise the Lean runtime.');
  }

  const collect = (length: number, operation = 'periodic', request?: readonly number[]): Float64Array => {
    if (length === -2) {
      const message = operation === 'periodic'
        ? 'The periodic request is invalid or exceeds resource limits.'
        : `The ${operation} request is invalid, ambiguous or exceeds resource limits.`;
      throw new NativeGeneratorLimitError(request ? `${message} Request: ${request.join(', ')}.` : message);
    }
    if (length < 0) throw new Error('The native core failed to initialise.');
    if (length === 0) {
      core.tessella_release();
      return new Float64Array(0);
    }
    // memory.buffer is replaced when the module grows, so read it after the call.
    const result = new Float64Array(core.memory.buffer, core.tessella_result(), length).slice();
    core.tessella_release();
    return result;
  };

  return {
    memoryBytes: () => core.memory.buffer.byteLength,
    e8Graph: () => collect(core.tessella_run_e8_graph(), 'E8 graph'),
    cell600: () => collect(core.tessella_run_cell600(), '600-cell'),
    penroseP1: (...args) => collect(core.tessella_run_penrose_p1(...args), 'Penrose P1'),
    ammannBeenker: (...args) => collect(core.tessella_run_ammann_beenker(...args), 'Ammann-Beenker'),
    ammannBeenkerWindow: (...args) => collect(
      core.tessella_run_ammann_beenker_window(...args), 'Ammann-Beenker window',
    ),
    periodic: (...args) => collect(core.tessella_run_periodic(...args, maxPeriodicCells), 'periodic', args),
    penroseP2: (...args) => collect(core.tessella_run_penrose_p2(...args), 'Penrose P2'),
    penroseP3: (...args) => collect(core.tessella_run_penrose_p3(...args), 'Penrose P3'),
  };
}

let corePromise: Promise<NativeCore> | null = null;
let hostLoader: () => Promise<NativeCore> = async () => {
  throw new Error('The native core host loader has not been configured.');
};

/** Replaces how the core is loaded (Node tests and Workers supply their own). */
export function setNativeCoreLoader(loader: () => Promise<NativeCore>): void {
  hostLoader = loader;
  corePromise = null;
}

/** The shared core instance, loaded on first use. A failed load can be retried. */
export function initializeNativeCore(): Promise<NativeCore> {
  corePromise ??= hostLoader().catch((error) => {
    corePromise = null;
    throw error;
  });
  return corePromise;
}
