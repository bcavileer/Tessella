import { accessSync, readFileSync, readdirSync, statSync } from 'node:fs';
import path from 'node:path';

const ledgerPath = 'lean-ledger/headline-theorems.json';

function chapterFiles(directory) {
  return readdirSync(directory, { withFileTypes: true }).flatMap((entry) => {
    const file = path.join(directory, entry.name);
    if (entry.isDirectory()) return chapterFiles(file);
    return entry.isFile()
      && entry.name.endsWith('.ts')
      && !entry.name.endsWith('.test.ts')
      && path.basename(directory) === 'chapters'
      ? [file]
      : [];
  });
}

function parseLedger(value, ledgerFile) {
  if (
    value === null
    || typeof value !== 'object'
    || Array.isArray(value)
    || value.schemaVersion !== 1
    || !Array.isArray(value.theorems)
    || value.theorems.length === 0
  ) {
    throw new Error(`The generated headline ledger is invalid (${ledgerFile}). Run npm run build:ledger.`);
  }

  const names = new Set();
  return value.theorems.map((theorem) => {
    if (
      theorem === null
      || typeof theorem !== 'object'
      || typeof theorem.name !== 'string'
      || theorem.name.length === 0
      || typeof theorem.module !== 'string'
      || !/^Tessella(?:\.[A-Za-z0-9_]+)+$/.test(theorem.module)
      || !['exactModel', 'runtimeCorrespondence'].includes(theorem.assurance)
      || names.has(`${theorem.module}.${theorem.name}`)
    ) {
      throw new Error(`The generated headline ledger contains an invalid entry (${ledgerFile}). Run npm run build:ledger.`);
    }
    names.add(`${theorem.module}.${theorem.name}`);
    return {
      name: theorem.name,
      module: theorem.module,
      path: `${theorem.module.replaceAll('.', '/')}.lean`,
      assurance: theorem.assurance,
    };
  });
}

/** Derive the browser's proof data and its source files without invoking Lean. */
export function deriveLeanSourceManifest(root, generatedDir = path.join(root, 'generated')) {
  const contentRoot = path.join(root, 'app/src/content');
  const tierFile = path.join(root, 'app/src/proof/tiling-proof-tiers.ts');
  const ledgerFile = path.join(generatedDir, ledgerPath);
  const citedFiles = [...chapterFiles(contentRoot), tierFile];
  const paths = new Set();

  for (const file of citedFiles) {
    const source = readFileSync(file, 'utf8');
    for (const match of source.matchAll(/'(Tessella\/[A-Za-z0-9_/]+\.lean)'/g)) {
      paths.add(match[1]);
    }
    for (const match of source.matchAll(/`(Tessella\/Proofs\/Runtime\/Penrose\/\$\{variant\}\.lean)`/g)) {
      for (const variant of ['P2', 'P3']) {
        paths.add(match[1].replace('${variant}', variant));
      }
    }
  }

  let ledgerJson;
  try {
    ledgerJson = JSON.parse(readFileSync(ledgerFile, 'utf8'));
  } catch (error) {
    if (error.code === 'ENOENT') {
      throw new Error(`Missing ${ledgerFile}. Run npm run build:ledger.`, { cause: error });
    }
    throw new Error(`The generated headline ledger is malformed (${ledgerFile}). Run npm run build:ledger.`, { cause: error });
  }
  const ledger = parseLedger(ledgerJson, ledgerFile);
  for (const theorem of ledger) paths.add(theorem.path);

  if (paths.size === 0) {
    throw new Error('Could not derive any Lean source modules from chapter citations, proof tiers, or the headline ledger.');
  }

  const modules = [...paths].sort().map((sourcePath) => ({
    name: sourcePath.replace(/\.lean$/, '').replaceAll('/', '.'),
    path: sourcePath,
  }));
  for (const module of modules) {
    try {
      accessSync(path.join(root, 'proofs', module.path));
    } catch (error) {
      if (error.code === 'ENOENT') {
        throw new Error(`Published Lean source module does not exist: ${module.path}`, { cause: error });
      }
      throw error;
    }
  }

  return {
    headlineTheorems: ledger,
    moduleManifest: { schemaVersion: 1, modules },
    inputFiles: [...citedFiles, ledgerFile],
  };
}
