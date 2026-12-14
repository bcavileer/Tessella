import { createRequire } from 'node:module';
import { readFile, writeFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { initWasm, Resvg } from '@resvg/resvg-wasm';

const root = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const publicDir = path.join(root, 'client/public');
const svg = await readFile(path.join(root, 'docs/brand/tessella-mark.svg'));
const darkSvg = await readFile(path.join(root, 'docs/brand/tessella-mark-dark.svg'));
const require = createRequire(import.meta.url);
await initWasm(await readFile(require.resolve('@resvg/resvg-wasm/index_bg.wasm')));

function render(size) {
  const renderer = new Resvg(svg, {
    fitTo: { mode: 'width', value: size },
    background: '#f5f0e5',
  });
  try {
    const image = renderer.render();
    try {
      return Buffer.from(image.asPng());
    } finally {
      image.free();
    }
  } finally {
    renderer.free();
  }
}

const sizes = [16, 32, 36, 48, 70, 72, 96, 144, 150, 180, 192, 310, 512];
const pngs = new Map(sizes.map((size) => [size, render(size)]));
const icons = [
  ...[16, 32, 96].map((size) => [`favicon-${size}x${size}.png`, size]),
  ...[36, 48, 72, 96, 144, 192, 512].map((size) => [`android-icon-${size}x${size}.png`, size]),
  ...[70, 144, 150, 310].map((size) => [`ms-icon-${size}x${size}.png`, size]),
  ['apple-icon-180x180.png', 180],
];

await writeFile(path.join(publicDir, 'tessella-mark.svg'), svg);
await writeFile(path.join(publicDir, 'tessella-mark-dark.svg'), darkSvg);
for (const [filename, size] of icons) {
  await writeFile(path.join(publicDir, filename), pngs.get(size));
}

const icoSizes = [16, 32, 48];
const header = Buffer.alloc(6 + icoSizes.length * 16);
header.writeUInt16LE(1, 2);
header.writeUInt16LE(icoSizes.length, 4);
let offset = header.length;
for (const [index, size] of icoSizes.entries()) {
  const entry = 6 + index * 16;
  const png = pngs.get(size);
  header.writeUInt8(size, entry);
  header.writeUInt8(size, entry + 1);
  header.writeUInt16LE(1, entry + 4);
  header.writeUInt16LE(32, entry + 6);
  header.writeUInt32LE(png.length, entry + 8);
  header.writeUInt32LE(offset, entry + 12);
  offset += png.length;
}
const ico = Buffer.concat([header, ...icoSizes.map((size) => pngs.get(size))]);
await writeFile(path.join(publicDir, 'favicon.ico'), ico);
await writeFile(path.join(root, 'client/favicon.ico'), ico);
