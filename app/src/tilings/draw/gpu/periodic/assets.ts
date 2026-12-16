const shaders = import.meta.glob<string>('../../../../../../generated/lean-wgsl/*.wgsl', {
  query: '?raw',
  import: 'default',
});
const metadata = import.meta.glob<string>('../../../../../../generated/lean-wgsl/*.json', {
  query: '?raw',
  import: 'default',
});

export async function loadPeriodicAssetPair(name: string): Promise<{ shader: string; metadata: unknown }> {
  const prefix = `../../../../../../generated/lean-wgsl/${name}`;
  const loadShader = shaders[`${prefix}.wgsl`];
  const loadMetadata = metadata[`${prefix}.json`];
  if (!loadShader || !loadMetadata) {
    throw new Error(`Lean-generated ${name} shader assets are unavailable. Run npm run build:wgsl.`);
  }
  const [shader, metadataText] = await Promise.all([loadShader(), loadMetadata()]);
  return { shader, metadata: JSON.parse(metadataText) };
}
