import { afterEach, expect, it, vi } from 'vitest';
import { mat4 } from 'wgpu-matrix';
import {
  createFrameBindGroup, createFrameBindGroupLayout, FRAME_UNIFORM_BYTES, packFrameUniforms,
} from './frame-uniforms';

afterEach(() => vi.unstubAllGlobals());

it('packs the shared matrix, viewport, time, and flags at the WGSL offsets', () => {
  const matrix = mat4.translation([1, 2, 3]);
  const packed = packFrameUniforms(matrix, 640, 480, 1.25);
  expect(packed.byteLength).toBe(FRAME_UNIFORM_BYTES);
  const view = new DataView(packed);
  expect(Array.from({ length: 16 }, (_, index) => view.getFloat32(index * 4, true)))
    .toEqual(Array.from(matrix));
  expect(view.getFloat32(64, true)).toBe(640);
  expect(view.getFloat32(68, true)).toBe(480);
  expect(view.getFloat32(72, true)).toBe(1.25);
  expect(view.getUint32(76, true)).toBe(0);
});

it('rejects storage that cannot contain the binary frame layout', () => {
  expect(() => packFrameUniforms(mat4.identity(), 1, 1, 0, new ArrayBuffer(76)))
    .toThrow(/at least 80 bytes/);
  expect(() => packFrameUniforms(mat4.identity(), 0, 1, 0)).toThrow(/finite matrix/);
});

it('keeps the host bind-group descriptor at the reflected uniform slot and size', () => {
  vi.stubGlobal('GPUShaderStage', { VERTEX: 1, FRAGMENT: 2 });
  const layout = { label: 'frame layout' } as GPUBindGroupLayout;
  const group = { label: 'frame group' } as GPUBindGroup;
  const device = {
    createBindGroupLayout: vi.fn(() => layout),
    createBindGroup: vi.fn(() => group),
  } as unknown as GPUDevice;
  const buffer = { size: FRAME_UNIFORM_BYTES } as GPUBuffer;

  const createdLayout = createFrameBindGroupLayout(device);
  expect(createdLayout).toBe(layout);
  expect(device.createBindGroupLayout).toHaveBeenCalledWith({
    label: 'shared frame uniforms',
    entries: [{
      binding: 0,
      visibility: GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT,
      buffer: { type: 'uniform', minBindingSize: FRAME_UNIFORM_BYTES },
    }],
  });
  expect(createFrameBindGroup(device, layout, buffer)).toBe(group);
  expect(device.createBindGroup).toHaveBeenCalledWith({
    label: 'shared frame uniforms',
    layout,
    entries: [{
      binding: 0, resource: { buffer, offset: 0, size: FRAME_UNIFORM_BYTES },
    }],
  });
});
