#!/usr/bin/env node
import { readFile, readdir } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createServer } from 'vite';
import { parseWgsl, validate, nagaVersion } from 'naga-wasm';
import { ResourceType, WgslReflect } from 'wgsl_reflect/wgsl_reflect.module.js';
import { requiredWgslFiles } from './artifact-fingerprint.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const shaderRoot = path.join(root, 'app/src/gpu/shaders');
const contractPath = path.join(shaderRoot, 'contracts.json');
const errors = [];
const shaderSources = [];

async function listWgsl(dir) {
  const found = [];
  for (const entry of await readdir(dir, { withFileTypes: true })) {
    const fullPath = path.join(dir, entry.name);
    if (entry.isDirectory()) found.push(...await listWgsl(fullPath));
    else if (entry.isFile() && entry.name.endsWith('.wgsl')) found.push(fullPath);
  }
  return found.sort();
}

function sameJson(left, right) {
  return JSON.stringify(left) === JSON.stringify(right);
}

const contracts = JSON.parse(await readFile(contractPath, 'utf8'));
const files = await listWgsl(shaderRoot);
const names = files.map(file => path.relative(shaderRoot, file).split(path.sep).join('/'));
for (const name of names) {
  if (!Object.hasOwn(contracts, name)) errors.push(`${name}: missing reflection contract`);
}
for (const name of Object.keys(contracts)) {
  if (!names.includes(name)) errors.push(`${name}: contract has no WGSL source`);
}

for (const file of files) {
  const name = path.relative(shaderRoot, file).split(path.sep).join('/');
  const source = await readFile(file, 'utf8');
  shaderSources.push({ name, source });
  let reflection;
  try {
    reflection = new WgslReflect(source);
  } catch (error) {
    errors.push(`${name}: ${error instanceof Error ? error.message : String(error)}`);
    continue;
  }
  const contract = contracts[name];
  if (!contract) continue;

  const bindings = reflection.getBindGroups().flatMap(group => group.map(resource => ({
    group: resource.group,
    binding: resource.binding,
    name: resource.name,
    resourceType: ResourceType[resource.resourceType],
  }))).sort((a, b) => a.group - b.group || a.binding - b.binding);
  const expectedBindings = [...contract.bindings]
    .sort((a, b) => a.group - b.group || a.binding - b.binding);
  if (!sameJson(bindings, expectedBindings)) {
    errors.push(`${name}: reflected bindings ${JSON.stringify(bindings)} do not match ` +
      `contract ${JSON.stringify(expectedBindings)}`);
  }
  const slots = new Set();
  for (const binding of bindings) {
    const slot = `${binding.group}:${binding.binding}`;
    if (slots.has(slot)) errors.push(`${name}: duplicate binding ${slot}`);
    slots.add(slot);
  }

  for (const [structName, expected] of Object.entries(contract.structs)) {
    const struct = reflection.getStructInfo(structName);
    if (!struct) {
      errors.push(`${name}: missing struct ${structName}`);
      continue;
    }
    if (struct.align !== expected.alignment || struct.size !== expected.size) {
      errors.push(`${name}: ${structName} alignment/size ${struct.align}/${struct.size} do not match ` +
        `${expected.alignment}/${expected.size}`);
    }
    const members = Object.fromEntries(struct.members.map(member => [
      member.name, { offset: member.offset, size: member.size },
    ]));
    if (!sameJson(members, expected.members)) {
      errors.push(`${name}: ${structName} member offsets/sizes ${JSON.stringify(members)} do not match ` +
        `contract ${JSON.stringify(expected.members)}`);
    }
  }
}

const vite = await createServer({
  configFile: path.join(root, 'vite.config.ts'),
  server: { middlewareMode: true },
  appType: 'custom',
  logLevel: 'error',
});
try {
  const renderer = await vite.ssrLoadModule('/src/tilings/draw/gpu/webgpu.ts');
  const penrose = await vite.ssrLoadModule('/src/tilings/draw/gpu/diagnostics/penrose-compute.ts');
  const sectionShaders = await vite.ssrLoadModule('/src/gpu/section-shaders.ts');
  const periodic = await vite.ssrLoadModule('/src/tilings/draw/gpu/periodic/wgsl.ts');
  const generalPeriodic = await vite.ssrLoadModule('/src/tilings/draw/gpu/periodic/general-wgsl.ts');
  const hexagonalAssets = await periodic.loadPeriodicShaderAssets();
  shaderSources.push({
    name: 'tilings/draw/gpu/webgpu.ts: base renderer',
    source: renderer.TILING_BASE_WGSL,
  });
  for (const [name, source] of Object.entries(penrose.PENROSE_COMPUTE_SHADER_SOURCES)) {
    shaderSources.push({ name: `tilings/draw/gpu/diagnostics/penrose-compute.ts: ${name}`, source });
  }
  shaderSources.push({ name: 'gpu/section-shaders.ts', source: sectionShaders.SECTION_WGSL });
  shaderSources.push({
    name: 'tilings/draw/gpu/periodic/wgsl.ts: hexagonal renderer',
    source: renderer.composePeriodicShaderSource(hexagonalAssets.shader),
  });
  for (const file of requiredWgslFiles.filter(file => file.startsWith('periodic-') && file.endsWith('.wgsl'))) {
    const tiling = file.slice('periodic-'.length, -'.wgsl'.length);
    const specialZeroSquare = tiling === 'truncated-square-zero';
    const assetType = specialZeroSquare ? 'truncated-square' : tiling;
    const assets = await generalPeriodic.loadGeneralPeriodicAssets(assetType, {
      tileSize: 1,
      patternParams: { truncationLevel: specialZeroSquare ? 0 : 1 },
    });
    shaderSources.push({
      name: `tilings/draw/gpu/periodic/general-wgsl.ts: ${tiling}`,
      source: renderer.composePeriodicShaderSource(assets.shader, true),
    });
  }
} catch (error) {
  errors.push(`Unable to load emitted tiling WGSL sources: ${error instanceof Error ? error.message : String(error)}`);
} finally {
  await vite.close();
}

for (const { name, source } of shaderSources) {
  let module;
  try {
    module = parseWgsl(source);
    const info = validate(module);
    info.free();
  } catch (error) {
    errors.push(`${name}: ${error instanceof Error ? error.message : String(error)}`);
  } finally {
    module?.free();
  }
}

const frameContract = contracts['frame-uniforms.wgsl']?.structs?.FrameUniforms;
const hostSource = await readFile(path.join(root, 'app/src/gpu/frame-uniforms.ts'), 'utf8');
const hostSize = /FRAME_UNIFORM_BYTES\s*=\s*(\d+)/.exec(hostSource)?.[1];
if (!frameContract || hostSize !== String(frameContract.size)) {
  errors.push('frame-uniforms.wgsl: host buffer size does not match the reflected FrameUniforms size');
}

if (errors.length) {
  console.error(errors.map(error => `- ${error}`).join('\n'));
  process.exitCode = 1;
} else {
  console.log(
    `Naga ${nagaVersion} validated ${shaderSources.length} WGSL sources; ` +
    `reflection contracts passed for ${files.length} shared shaders.`,
  );
}
