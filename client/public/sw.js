// Tessella service worker: runtime caching with network-first for navigation
// and cache-first for static assets. No hardcoded asset lists — works in dev,
// production, and under a sub-path base (e.g. GitHub Pages).
const CACHE_NAME = 'tessella-v10';
const LEAN_PREFIX = 'tessella-lean-';
let leanCacheName;

async function hashText(value) {
  const digest = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(value));
  return Array.from(new Uint8Array(digest), (byte) => byte.toString(16).padStart(2, '0')).join('').slice(0, 16);
}

async function leanAssetUrls(scope) {
  const configUrl = new URL('lean-wasm/app.json', scope);
  const configResponse = await fetch(configUrl);
  if (!configResponse.ok) throw new Error(`Lean manifest request failed: HTTP ${configResponse.status}`);
  const configText = await configResponse.text();
  const config = JSON.parse(configText);
  const urls = new Set([configUrl.href]);
  const loadBundle = async (manifestPath) => {
    const manifestUrl = new URL(manifestPath, configUrl);
    const response = await fetch(manifestUrl);
    if (!response.ok) throw new Error(`Lean bundle request failed: HTTP ${response.status}`);
    const text = await response.text();
    const bundle = JSON.parse(text);
    urls.add(manifestUrl.href);
    for (const file of bundle.descriptor.files ?? []) {
      urls.add(new URL(file.path, manifestUrl).href);
    }
    for (const entry of bundle.descriptor.fileEntries ?? []) {
      urls.add(new URL(entry.path, manifestUrl).href);
    }
    return text;
  };
  const runtimeText = await loadBundle(config.runtimeManifest);
  const programText = await loadBundle(config.programManifest);
  urls.add(new URL(config.runtimeModule, configUrl).href);
  return { urls: [...urls], cacheKey: await hashText(configText + runtimeText + programText) };
}

async function prepareLeanAssets() {
  const { urls, cacheKey } = await leanAssetUrls(self.registration.scope);
  leanCacheName = `${LEAN_PREFIX}${cacheKey}`;
  const names = await caches.keys();
  if (names.includes(leanCacheName)) return;
  const cache = await caches.open(leanCacheName);
  await cache.addAll(urls);
}

self.addEventListener('install', (event) => {
  event.waitUntil(prepareLeanAssets().then(() => self.skipWaiting()));
});

self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches
      .keys()
      .then((names) =>
        Promise.all(names.filter((n) =>
          n !== CACHE_NAME &&
          (!n.startsWith(LEAN_PREFIX) || n !== leanCacheName)
        ).map((n) => caches.delete(n)))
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
