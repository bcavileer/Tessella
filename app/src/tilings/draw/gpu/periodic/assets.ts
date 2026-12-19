const shaders = import.meta.glob<string>('@generated/lean-wgsl/*.wgsl', {
  query: '?raw',
  import: 'default',
});
const metadata = import.meta.glob<string>('@generated/lean-wgsl/*.json', {
  query: '?raw',
  import: 'default',
});

export async function loadPeriodicAssetPair(name: string): Promise<{ shader: string; metadata: unknown }> {
  const loadShader = Object.entries(shaders).find(([file]) => file.endsWith(`/${name}.wgsl`))?.[1];
  const loadMetadata = Object.entries(metadata).find(([file]) => file.endsWith(`/${name}.json`))?.[1];
  if (!loadShader || !loadMetadata) {
    throw new Error(`Lean-generated ${name} shader assets are unavailable. Run npm run build:wgsl.`);
  }
  const [shader, metadataText] = await Promise.all([loadShader(), loadMetadata()]);
  return { shader, metadata: JSON.parse(metadataText) };
}
