import path from 'node:path';

export const generatedDir = path.resolve(import.meta.dirname, process.env.TESSELLA_GENERATED_DIR || 'generated');
export const alias = {
  '@': path.join(import.meta.dirname, 'app/src'),
  '@generated': generatedDir,
};
