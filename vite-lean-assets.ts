import { copyFile, mkdir, readdir, stat } from 'node:fs/promises';
import path from 'node:path';
import type { IncomingMessage, ServerResponse } from 'node:http';
import type { Plugin } from 'vite';

const pathName = 'lean-wasm/';

async function copyTree(source: string, target: string): Promise<void> {
  await mkdir(target, { recursive: true });
  for (const entry of await readdir(source)) {
    if (entry.startsWith('.')) continue;
    const from = path.join(source, entry);
    const to = path.join(target, entry);
    if ((await stat(from)).isDirectory()) await copyTree(from, to);
    else await copyFile(from, to);
  }
}

function contentType(file: string): string {
  if (file.endsWith('.wasm')) return 'application/wasm';
  if (file.endsWith('.js')) return 'text/javascript; charset=utf-8';
  if (file.endsWith('.json')) return 'application/json; charset=utf-8';
  if (file.endsWith('.irpkg') || file.endsWith('.irpkg-set.json')) {
    return 'application/vnd.lean-vir.ir-package';
  }
  return 'application/octet-stream';
}

export function leanAssetsPlugin(root: string): Plugin {
  const source = path.join(root, 'generated', 'lean-vir');
  let output = path.join(root, 'dist', 'public');
  let prefix = `/${pathName}`;
  return {
    name: 'tessella-lean-assets',
    configResolved(config) {
      output = config.build.outDir;
      prefix = `${new URL(config.base, 'http://localhost/').pathname}${pathName}`;
    },
    configureServer(server) {
      server.middlewares.use(async (request: IncomingMessage, response: ServerResponse, next) => {
        const pathname = new URL(request.url ?? '/', 'http://localhost').pathname;
        if (!pathname.startsWith(prefix)) return next();
        const relative = pathname.slice(prefix.length);
        if (!relative || path.basename(relative) !== relative && relative.includes('..')) {
          response.statusCode = 404;
          response.end('Not found');
          return;
        }
        const normalized = path.normalize(relative);
        if (normalized.startsWith('..') || path.isAbsolute(normalized)) {
          response.statusCode = 404;
          response.end('Not found');
          return;
        }
        const file = path.join(source, normalized);
        try {
          const { readFile } = await import('node:fs/promises');
          const bytes = await readFile(file);
          response.statusCode = 200;
          response.setHeader('Content-Type', contentType(file));
          response.end(bytes);
        } catch (error) {
          if ((error as NodeJS.ErrnoException).code === 'ENOENT') {
            response.statusCode = 404;
            response.end('Lean assets were not generated. Run npm run ensure:lean.');
            return;
          }
          next(error);
        }
      });
    },
    async closeBundle() {
      try {
        await copyTree(source, path.join(output, 'lean-wasm'));
      } catch (error) {
        if ((error as NodeJS.ErrnoException).code !== 'ENOENT') throw error;
      }
    },
  };
}
