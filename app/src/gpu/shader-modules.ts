import drafting from './shaders/drafting.wgsl?raw';
import frameUniforms from './shaders/frame-uniforms.wgsl?raw';
import matteLighting from './shaders/matte-lighting.wgsl?raw';
import draftingGlsl from './shaders/drafting.glsl?raw';
import matteLightingGlsl from './shaders/matte-lighting.glsl?raw';

export const SHARED_WGSL = {
  frameUniforms,
  drafting,
  matteLighting,
} as const;

export const SHARED_GLSL = {
  drafting: draftingGlsl,
  matteLighting: matteLightingGlsl,
} as const;
