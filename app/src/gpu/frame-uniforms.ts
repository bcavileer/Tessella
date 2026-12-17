import type { Mat4Arg } from 'wgpu-matrix';
import { SHARED_WGSL } from './shader-modules';

/** WGSL layout: mat4x4<f32> + vec2<f32> + f32 + u32, exactly 80 bytes. */
export const FRAME_UNIFORM_BYTES = 80;

export const FRAME_UNIFORMS_WGSL = SHARED_WGSL.frameUniforms;

export function createFrameBindGroupLayout(
  device: GPUDevice,
  visibility: GPUShaderStageFlags = GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT,
): GPUBindGroupLayout {
  return device.createBindGroupLayout({
    label: 'shared frame uniforms',
    entries: [{
      binding: 0,
      visibility,
      buffer: { type: 'uniform' as const, minBindingSize: FRAME_UNIFORM_BYTES },
    }],
  });
}

export function createFrameBindGroup(
  device: GPUDevice,
  layout: GPUBindGroupLayout,
  buffer: GPUBuffer,
): GPUBindGroup {
  if (buffer.size < FRAME_UNIFORM_BYTES) {
    throw new RangeError(`Frame uniform buffer must be at least ${FRAME_UNIFORM_BYTES} bytes.`);
  }
  return device.createBindGroup({
    label: 'shared frame uniforms',
    layout,
    entries: [{ binding: 0, resource: { buffer, offset: 0, size: FRAME_UNIFORM_BYTES } }],
  });
}

export function packFrameUniforms(
  viewProjection: Mat4Arg,
  width: number,
  height: number,
  timeSeconds: number,
  target = new ArrayBuffer(FRAME_UNIFORM_BYTES),
): ArrayBuffer {
  if (target.byteLength < FRAME_UNIFORM_BYTES) {
    throw new RangeError(`Frame uniform storage must be at least ${FRAME_UNIFORM_BYTES} bytes.`);
  }
  let validMatrix = viewProjection.length >= 16;
  for (let index = 0; validMatrix && index < 16; index++) {
    validMatrix = Number.isFinite(viewProjection[index]);
  }
  if (!validMatrix || !(width > 0) || !(height > 0) || !Number.isFinite(timeSeconds)) {
    throw new RangeError('Frame uniforms require a finite matrix, positive viewport, and finite time.');
  }
  const view = new DataView(target);
  for (let index = 0; index < 16; index++) {
    view.setFloat32(index * 4, viewProjection[index], true);
  }
  view.setFloat32(64, width, true);
  view.setFloat32(68, height, true);
  view.setFloat32(72, timeSeconds, true);
  view.setUint32(76, 0, true);
  return target;
}
