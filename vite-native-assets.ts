import { copyFile, mkdir, readFile } from 'node:fs/promises';
import path from 'node:path';
import type { IncomingMessage, ServerResponse } from 'node:http';
import type { Plugin } from 'vite';

// The WebAssembly build of the Lean generators (npm run build:wasm). The app
// fetches it from `lean-native/tessella-core.wasm`, so the dev server serves it
// and a production build copies it.
const publicDirectory = 'lean-native';
const fileName = 'tessella-core.wasm';
const periodicNames = [
  'square', 'triangular', 'hexagonal', 'truncated-square', 'truncated-square-zero',
  'trihexagonal', 'elongated-triangular', 'snub-hexagonal', 'truncated-hexagonal',
  'snub-square', 'rhombitrihexagonal',
];
const shaderFiles = [
  'hexagonal.wgsl', 'hexagonal.json',
  ...periodicNames.flatMap((name) => [`periodic-${name}.wgsl`, `periodic-${name}.json`]),
];

export function leanNativeAssetsPlugin(root: string): Plugin {
  const source = path.join(root, 'generated', 'lean-native', fileName);
  const shaderSource = path.join(root, 'generated', 'lean-wgsl');
  let output = path.join(root, 'dist', 'public');
  let prefix = `/${publicDirectory}/`;
  let shaderPrefix = '/lean-wgsl/';
  return {
    name: 'tessella-lean-native-assets',
    configResolved(config) {
      output = config.build.outDir;
      prefix = `${new URL(config.base, 'http://localhost/').pathname}${publicDirectory}/`;
      shaderPrefix = `${new URL(config.base, 'http://localhost/').pathname}lean-wgsl/`;
    },
    configureServer(server) {
      server.middlewares.use(async (request: IncomingMessage, response: ServerResponse, next) => {
        const pathname = new URL(request.url ?? '/', 'http://localhost').pathname;
        const shaderFile = shaderFiles.find((file) => pathname === `${shaderPrefix}${file}`);
        if (shaderFile) {
          try {
            const bytes = await readFile(path.join(shaderSource, shaderFile));
            response.statusCode = 200;
            response.setHeader('Content-Type', shaderFile.endsWith('.json') ? 'application/json' : 'text/plain');
            response.end(bytes);
          } catch (error) {
            if ((error as NodeJS.ErrnoException).code === 'ENOENT') {
              response.statusCode = 404;
              response.end('The experimental shader was not built. Run npm run build:wgsl.');
              return;
            }
            next(error);
          }
          return;
        }
        if (pathname !== `${prefix}${fileName}`) return next();
        try {
          const bytes = await readFile(source);
          response.statusCode = 200;
          response.setHeader('Content-Type', 'application/wasm');
          response.end(bytes);
        } catch (error) {
          if ((error as NodeJS.ErrnoException).code === 'ENOENT') {
            response.statusCode = 404;
            response.end('The WebAssembly core was not built. Run npm run build:wasm.');
            return;
          }
          next(error);
        }
      });
    },
    async closeBundle() {
      try {
        const target = path.join(output, publicDirectory);
        await mkdir(target, { recursive: true });
        await copyFile(source, path.join(target, fileName));
      } catch (error) {
        if ((error as NodeJS.ErrnoException).code === 'ENOENT') {
          throw new Error('The WebAssembly core was not built. Run npm run build:wasm.', { cause: error });
        }
        throw error;
      }
      for (const shaderFile of shaderFiles) {
        try {
          const target = path.join(output, 'lean-wgsl');
          await mkdir(target, { recursive: true });
          await copyFile(path.join(shaderSource, shaderFile), path.join(target, shaderFile));
        } catch (error) {
          if ((error as NodeJS.ErrnoException).code !== 'ENOENT') throw error;
          this.warn(`Experimental shader asset ${shaderFile} is unavailable; the opt-in renderer will fall back.`);
        }
      }
    },
  };
}
