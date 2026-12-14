#!/usr/bin/env node
import { createServer } from 'vite';

const usage = `Usage: npm run --silent inspect -- [options]

Options:
  --tiling ID                 Tiling registry ID (default: hexagonal)
  --width UNITS               Sample width, 10–500 (default: 320)
  --height UNITS              Sample height, 10–500 (default: 240)
  --tile-size UNITS           Base tile size, 10–100 (default: 40)
  --truncation-level NUMBER   Truncated-square level, 0–1
  --triangle-type TYPE        equilateral, isosceles, or scalene
  --hex-orientation TYPE      pointy or flat
  --penrose-type TYPE         P1, P2, or P3
  --iterations INTEGER        Penrose detail, 1–7
  --snub-chirality TYPE       Snub-hexagonal handedness, left or right
  --ammann-construction TYPE  cut-and-project or multigrid
  --phason-x INTEGER          Window shift numerator, -10000–10000 in steps of 100
  --phason-y INTEGER          Window shift numerator, -10000–10000 in steps of 100
  --help                      Show this help

The report is deterministic JSON written to stdout.`;

const optionToQuery = new Map([
  ['tiling', 'tiling'],
  ['width', 'width'],
  ['height', 'height'],
  ['tile-size', 'tileSize'],
  ['truncation-level', 'truncationLevel'],
  ['triangle-type', 'triangleType'],
  ['hex-orientation', 'hexOrientation'],
  ['penrose-type', 'penroseType'],
  ['iterations', 'iterations'],
  ['snub-chirality', 'snubChirality'],
  ['ammann-construction', 'ammannConstruction'],
  ['phason-x', 'phasonX'],
  ['phason-y', 'phasonY'],
]);

function parseOptions(args) {
  const query = new URLSearchParams();
  for (let i = 0; i < args.length; i++) {
    const option = args[i];
    if (!option.startsWith('--')) throw new Error(`Unexpected argument: ${option}`);
    const key = option.slice(2);
    const queryKey = optionToQuery.get(key);
    if (!queryKey) throw new Error(`Unknown option: ${option}`);
    const value = args[++i];
    if (!value || value.startsWith('--')) throw new Error(`Missing value for ${option}`);
    if (query.has(queryKey)) throw new Error(`Option ${option} may only be specified once`);
    query.set(queryKey, value);
  }
  return query;
}

if (process.argv.includes('--help')) {
  console.log(usage);
} else {
  let server;
  try {
    const query = parseOptions(process.argv.slice(2));
    const width = Number(query.get('width') ?? '320');
    const height = Number(query.get('height') ?? '240');
    if (!Number.isFinite(width) || !Number.isFinite(height) ||
        width < 10 || height < 10 || width > 500 || height > 500) {
      throw new RangeError('Width and height must be between 10 and 500 world units.');
    }

    server = await createServer({
      appType: 'custom',
      logLevel: 'error',
      server: { middlewareMode: true },
    });
    const { useNativeNodeHost } = await server.ssrLoadModule('/src/lib/native/lean-native-node.ts');
    useNativeNodeHost();
    const [{ readPermalink }, { inspectTiling }] = await Promise.all([
      server.ssrLoadModule('/src/lib/permalink.ts'),
      server.ssrLoadModule('/src/lib/tilings/inspection.ts'),
    ]);
    const { state, invalid } = readPermalink(`?${query.toString()}`);
    if (invalid.length) throw new RangeError(`Invalid settings: ${invalid.join(', ')}`);
    const report = await inspectTiling(
      state.currentTiling,
      { minX: -width / 2, minY: -height / 2, maxX: width / 2, maxY: height / 2 },
      state.tileSize,
      state.patternParams,
      128
    );
    console.log(JSON.stringify(report, null, 2));
  } catch (cause) {
    console.error(cause instanceof Error ? cause.message : cause);
    console.error(usage);
    process.exitCode = 1;
  } finally {
    await server?.close();
  }
}
