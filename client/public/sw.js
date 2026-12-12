// Tessella service worker: runtime caching with network-first for navigation
// Wasm and generated shaders, and cache-first for other static assets. No hardcoded asset lists —
// works in dev, production, and under a sub-path base (e.g. GitHub Pages).
const CACHE_NAME = 'tessella-v12';

self.addEventListener('install', (event) => {
  event.waitUntil(self.skipWaiting());
});

self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches
      .keys()
      .then((names) =>
        Promise.all(names.filter((n) => n !== CACHE_NAME).map((n) => caches.delete(n)))
      )
      .then(() => self.clients.claim())
  );
});

self.addEventListener('fetch', (event) => {
  const { request } = event;
  if (request.method !== 'GET') return;
  const url = new URL(request.url);
  if (url.origin !== self.location.origin) return;

  if (request.mode === 'navigate') {
    // Network-first for pages so deploys show up immediately.
    event.respondWith(
      fetch(request)
        .then((response) => {
          const copy = response.clone();
          caches.open(CACHE_NAME).then((cache) => cache.put(request, copy));
          return response;
        })
        .catch(() =>
          caches.match(request).then((response) =>
            response || caches.match(request, { ignoreSearch: true })
          )
        )
    );
    return;
  }

  if (url.pathname.endsWith('.wasm') ||
      (url.pathname.includes('/lean-wgsl/') &&
        (url.pathname.endsWith('.wgsl') || url.pathname.endsWith('.json')))) {
    event.respondWith(
      fetch(request)
        .then((response) => {
          if (response.ok) {
            const copy = response.clone();
            caches.open(CACHE_NAME).then((cache) => cache.put(request, copy));
          }
          return response;
        })
        .catch(() => caches.match(request).then((response) => response || Response.error()))
    );
    return;
  }

  // Cache-first for static assets (hashed filenames make this safe).
  event.respondWith(
    caches.match(request).then(
      (cached) =>
        cached ||
        fetch(request).then((response) => {
          if (response.ok) {
            const copy = response.clone();
            caches.open(CACHE_NAME).then((cache) => cache.put(request, copy));
          }
          return response;
        })
    )
  );
});
