import { copyFile, mkdir, readFile } from 'node:fs/promises';
import path from 'node:path';
import type { IncomingMessage, ServerResponse } from 'node:http';
import type { Plugin } from 'vite';

// The WebAssembly build of the Lean generators (npm run build:wasm). The app
// fetches it from `lean-native/tessella-core.wasm`, so the dev server serves it
// and a production build copies it.
const publicDirectory = 'lean-native';
const fileName = 'tessella-core.wasm';

export function leanNativeAssetsPlugin(root: string): Plugin {
  const source = path.join(root, 'generated', 'lean-native', fileName);
  let output = path.join(root, 'dist', 'public');
  let prefix = `/${publicDirectory}/`;
  return {
    name: 'tessella-lean-native-assets',
    configResolved(config) {
      output = config.build.outDir;
      prefix = `${new URL(config.base, 'http://localhost/').pathname}${publicDirectory}/`;
    },
    configureServer(server) {
      server.middlewares.use(async (request: IncomingMessage, response: ServerResponse, next) => {
        const pathname = new URL(request.url ?? '/', 'http://localhost').pathname;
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
    },
  };
}
