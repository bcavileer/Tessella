import { afterEach, expect, it, vi } from 'vitest';
import { createPassTimestamps } from './pass-timestamps';

afterEach(() => vi.unstubAllGlobals());

function fixture() {
  vi.stubGlobal('GPUBufferUsage', { QUERY_RESOLVE: 1, COPY_SRC: 2, COPY_DST: 4, MAP_READ: 8 });
  vi.stubGlobal('GPUMapMode', { READ: 1 });
  const querySet = { destroy: vi.fn() };
  const buffers: Array<{
    size: number;
    destroy: ReturnType<typeof vi.fn>;
    mapAsync: ReturnType<typeof vi.fn>;
    getMappedRange: ReturnType<typeof vi.fn>;
    unmap: ReturnType<typeof vi.fn>;
  }> = [];
  const device = {
    createQuerySet: vi.fn(() => querySet),
    createBuffer: vi.fn(({ size }: GPUBufferDescriptor) => {
      const buffer = {
        size,
        destroy: vi.fn(),
        mapAsync: vi.fn(async () => undefined),
        getMappedRange: vi.fn(() => new ArrayBuffer(size)),
        unmap: vi.fn(),
      };
      buffers.push(buffer);
      return buffer;
    }),
  } as unknown as GPUDevice;
  return { device, querySet, buffers };
}

it('resolves and reads one timestamp pair per render pass, then destroys resources', async () => {
  const { device, querySet, buffers } = fixture();
  const timestamps = createPassTimestamps(device, 2);
  expect(device.createQuerySet).toHaveBeenCalledWith({ type: 'timestamp', count: 4 });
  expect(buffers.map(buffer => buffer.size)).toEqual([32, 32]);
  expect(timestamps.passWrites(1)).toEqual({
    querySet, beginningOfPassWriteIndex: 2, endOfPassWriteIndex: 3,
  });

  const encoder = {
    resolveQuerySet: vi.fn(),
    copyBufferToBuffer: vi.fn(),
  } as unknown as GPUCommandEncoder;
  timestamps.resolve(encoder);
  expect(encoder.resolveQuerySet).toHaveBeenCalledWith(querySet, 0, 4, buffers[0], 0);
  expect(encoder.copyBufferToBuffer).toHaveBeenCalledWith(buffers[0], 0, buffers[1], 0, 32);
  expect((await timestamps.read())).toHaveLength(4);
  expect(buffers[1].unmap).toHaveBeenCalledOnce();

  timestamps.destroy();
  expect(querySet.destroy).toHaveBeenCalledOnce();
  expect(buffers.map(buffer => buffer.destroy.mock.calls.length)).toEqual([1, 1]);
});

it('rejects invalid counts and cleans up if readback allocation fails', () => {
  const empty = fixture();
  expect(() => createPassTimestamps(empty.device, 0)).toThrow(/positive integer/);

  const { device, querySet, buffers } = fixture();
  const allocated = { destroy: vi.fn() };
  vi.mocked(device.createBuffer).mockImplementationOnce(({ size }: GPUBufferDescriptor) => ({
    size,
    ...allocated,
  }) as GPUBuffer);
  vi.mocked(device.createBuffer).mockImplementationOnce(() => {
    throw new Error('allocation failed');
  });
  expect(() => createPassTimestamps(device, 1)).toThrow('allocation failed');
  expect(buffers).toHaveLength(0);
  expect(allocated.destroy).toHaveBeenCalledOnce();
  expect(querySet.destroy).toHaveBeenCalledOnce();
});
