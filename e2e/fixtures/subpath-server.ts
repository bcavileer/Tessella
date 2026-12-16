import { createServer } from 'vite';

export async function startSubpathViteServer(base = '/Tessella/'): Promise<{
  baseUrl: string;
  close: () => Promise<void>;
}> {
  const server = await createServer({
    base,
    server: { host: '127.0.0.1', port: 0 },
    logLevel: 'error',
  });
  await server.listen();
  const address = server.httpServer?.address();
  if (!address || typeof address === 'string') {
    await server.close();
    throw new Error('Vite did not provide a TCP port.');
  }
  return {
    baseUrl: `http://127.0.0.1:${address.port}${base}`,
    close: () => server.close(),
  };
}
