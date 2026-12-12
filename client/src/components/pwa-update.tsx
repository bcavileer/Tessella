import { useEffect, useState } from 'react';
import { registerSW } from 'virtual:pwa-register';

export function PwaUpdate() {
  const [update, setUpdate] = useState<(() => Promise<void>) | null>(null);

  useEffect(() => {
    if (!('serviceWorker' in navigator)) return;
    const updateServiceWorker = registerSW({
      immediate: true,
      onNeedRefresh: () => setUpdate(() => () => updateServiceWorker(true)),
      onNeedReload: () => {},
      onRegisteredSW: (_url, registration) => {
        if (!navigator.onLine || !registration) return;
        void registration.update().catch((error) =>
          console.error('Tessella: Service Worker update check failed:', error));
      },
      onRegisterError: (error) => console.error('Tessella: Service Worker registration failed:', error),
    });
  }, []);

  if (!update) return null;
  return (
    <button
      type="button"
      className="fixed bottom-4 right-4 z-50 rounded-md bg-primary px-4 py-2 text-primary-foreground shadow-lg"
      onClick={() => void update().catch((error) =>
        console.error('Tessella: Service Worker update failed:', error))}
    >
      Update available — Reload
    </button>
  );
}
