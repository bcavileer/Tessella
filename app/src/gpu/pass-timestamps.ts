/** Call only when the device has the optional timestamp-query feature. */
export function createPassTimestamps(device: GPUDevice, passCount: number) {
  if (!Number.isInteger(passCount) || passCount < 1) {
    throw new RangeError('Timestamp pass count must be a positive integer.');
  }
  const queryCount = passCount * 2;
  const bytes = queryCount * BigUint64Array.BYTES_PER_ELEMENT;
  const querySet = device.createQuerySet({ type: 'timestamp', count: queryCount });
  let resolveBuffer: GPUBuffer | undefined;
  try {
    resolveBuffer = device.createBuffer({
      size: bytes, usage: GPUBufferUsage.QUERY_RESOLVE | GPUBufferUsage.COPY_SRC,
    });
    const resolve = resolveBuffer;
    const readback = device.createBuffer({
      size: bytes, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
    });
    return {
      passWrites(index: number): GPURenderPassTimestampWrites {
        return { querySet, beginningOfPassWriteIndex: index * 2, endOfPassWriteIndex: index * 2 + 1 };
      },
      resolve(encoder: GPUCommandEncoder): void {
        encoder.resolveQuerySet(querySet, 0, queryCount, resolve, 0);
        encoder.copyBufferToBuffer(resolve, 0, readback, 0, bytes);
      },
      async read(): Promise<BigUint64Array> {
        await readback.mapAsync(GPUMapMode.READ);
        try {
          return new BigUint64Array(readback.getMappedRange().slice(0));
        } finally {
          readback.unmap();
        }
      },
      destroy(): void {
        readback.destroy();
        resolve.destroy();
        querySet.destroy();
      },
    };
  } catch (error) {
    resolveBuffer?.destroy();
    querySet.destroy();
    throw error;
  }
}
