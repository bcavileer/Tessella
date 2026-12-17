import { afterEach, expect, it, vi } from 'vitest';
import { createRenderAttachment } from './render-attachment';

afterEach(() => vi.unstubAllGlobals());

function fixture() {
  vi.stubGlobal('GPUTextureUsage', { RENDER_ATTACHMENT: 0x10 });
  const firstView: GPUTextureView = { __brand: 'GPUTextureView', label: 'first' };
  const secondView: GPUTextureView = { __brand: 'GPUTextureView', label: 'second' };
  const first = { width: 120, height: 80, createView: () => firstView, destroy: vi.fn(() => undefined) };
  const second = { width: 120, height: 90, createView: () => secondView, destroy: vi.fn(() => undefined) };
  const createTexture = vi.fn<(descriptor: GPUTextureDescriptor) => typeof first>()
    .mockReturnValueOnce(first).mockReturnValueOnce(second);
  const attachment = createRenderAttachment({ createTexture }, { format: 'depth24plus' });
  return { attachment, first, second, firstView, secondView, createTexture };
}

it('reuses a view until the extent changes and retires the old texture', () => {
  const { attachment, first, second, firstView, secondView, createTexture } = fixture();
  expect(attachment.viewFor(first)).toBe(firstView);
  expect(attachment.viewFor(first)).toBe(firstView);
  expect(createTexture).toHaveBeenCalledTimes(1);
  expect(first.destroy).not.toHaveBeenCalled();

  expect(attachment.viewFor(second)).toBe(secondView);
  expect(createTexture).toHaveBeenLastCalledWith({
    size: { width: 120, height: 90 }, format: 'depth24plus', usage: GPUTextureUsage.RENDER_ATTACHMENT,
  });
  expect(first.destroy).toHaveBeenCalledOnce();
  attachment.destroy();
  attachment.destroy();
  expect(second.destroy).toHaveBeenCalledOnce();
});

it('discards a failed replacement without losing the previous attachment', () => {
  const { attachment, first, second, firstView } = fixture();
  second.createView = () => { throw new Error('Cannot create view'); };
  attachment.viewFor(first);
  expect(() => attachment.viewFor(second)).toThrow('Cannot create view');
  expect(second.destroy).toHaveBeenCalledOnce();
  expect(first.destroy).not.toHaveBeenCalled();
  expect(attachment.viewFor(first)).toBe(firstView);
  attachment.destroy();
});
