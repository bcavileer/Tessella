type Position = { x: number; y: number };
type Landing = { element: Element; block: ScrollLogicalPosition };
type ScrollAction = Position | Landing;

export function resolveNavigationScroll(
  root: Pick<Document, 'getElementById' | 'querySelector'>,
  hash: string,
  saved?: Position,
): ScrollAction | undefined {
  if (root.querySelector('[data-scroll-pending]')) return;
  if (saved) return saved;
  if (hash) {
    let id: string;
    try {
      id = decodeURIComponent(hash.slice(1));
    } catch (error) {
      if (!(error instanceof URIError)) throw error;
      return { x: 0, y: 0 };
    }
    const element = root.getElementById(id);
    if (element) return { element, block: 'start' };
  } else {
    const element = root.querySelector('[data-scroll-landing]');
    if (element) return { element, block: 'center' };
  }
  return { x: 0, y: 0 };
}

type Entry = { href: string; previous?: string; position?: Position };
const entryKey = 'tessellaScrollKey';
const storagePrefix = 'tessella-scroll:';
const storageIndex = `${storagePrefix}index`;
export const MAX_SCROLL_ENTRIES = 100;
const SAVE_DELAY_MS = 200;
let previousHref: (() => string | undefined) | undefined;

export function canReturnByHistory(href: string): boolean {
  const previous = previousHref?.();
  if (!previous) return false;
  const a = new URL(previous);
  const b = new URL(href, window.location.href);
  a.searchParams.sort();
  b.searchParams.sort();
  return a.origin === b.origin && a.pathname === b.pathname && a.search === b.search;
}

// sessionStorage can be missing or throw (private modes, full quota); positions then live in memory only.
function storage(): Storage | undefined {
  try {
    return window.sessionStorage;
  } catch {
    return undefined;
  }
}

function readStoredPosition(key: string): Position | undefined {
  try {
    const raw = storage()?.getItem(`${storagePrefix}${key}`);
    if (!raw) return;
    const value: unknown = JSON.parse(raw);
    if (typeof value !== 'object' || value === null) return;
    const { x, y } = value as Record<string, unknown>;
    return typeof x === 'number' && Number.isFinite(x) && typeof y === 'number' && Number.isFinite(y)
      ? { x, y }
      : undefined;
  } catch {
    return undefined;
  }
}

function writeStoredPosition(key: string, position: Position) {
  try {
    const store = storage();
    if (!store) return;
    let index: string[] = [];
    try {
      const parsed: unknown = JSON.parse(store.getItem(storageIndex) ?? '[]');
      if (Array.isArray(parsed)) index = parsed.filter((item): item is string => typeof item === 'string');
    } catch {
      // A corrupt index is rebuilt from scratch.
    }
    index = index.filter((item) => item !== key);
    index.push(key);
    while (index.length > MAX_SCROLL_ENTRIES) store.removeItem(`${storagePrefix}${index.shift()}`);
    store.setItem(`${storagePrefix}${key}`, JSON.stringify(position));
    store.setItem(storageIndex, JSON.stringify(index));
  } catch {
    // Keep the in-memory position.
  }
}

export function installNavigationScroll() {
  const { history, location, document } = window;
  const entries = new Map<string, Entry>();
  const originalRestoration = history.scrollRestoration;
  // Native restoration can run while the previous route or a loading fallback is still laid out.
  history.scrollRestoration = 'manual';

  const readKey = (): string | undefined => history.state?.[entryKey];
  const writeKey = (key: string) => history.replaceState({ ...history.state, [entryKey]: key }, '');
  let sequence = 0;
  const prefix = `${Date.now()}-${Math.random()}`;
  const newKey = () => `${prefix}-${++sequence}`;
  let activeKey = readKey() ?? newKey();
  const active = () => entries.get(activeKey);
  const getPreviousHref = () => {
    const key = active()?.previous;
    return key ? entries.get(key)?.href : undefined;
  };
  previousHref = getPreviousHref;

  function remember(key: string, entry: Entry) {
    entries.delete(key);
    entries.set(key, entry);
    for (const oldest of Array.from(entries.keys())) {
      if (entries.size <= MAX_SCROLL_ENTRIES) break;
      if (oldest !== activeKey) entries.delete(oldest);
    }
  }

  let frame = 0;
  let retry = 0;
  let saveTimer = 0;
  let pending: { hash: string; saved?: Position } | undefined;
  const observer = new MutationObserver(() => schedule());
  const resizeObserver = new ResizeObserver(() => schedule());

  // A pending restoration means the page is not yet where the reader left it, so its offset is not saved.
  function save(key = activeKey) {
    const entry = entries.get(key);
    if (!entry || pending) return;
    entry.position = { x: window.scrollX, y: window.scrollY };
    writeStoredPosition(key, entry.position);
  }

  function cancel() {
    pending = undefined;
    cancelAnimationFrame(frame);
    clearTimeout(retry);
    frame = retry = 0;
    observer.disconnect();
    resizeObserver.disconnect();
  }

  function schedule(allowClamp = false) {
    if (!pending || frame) return;
    frame = requestAnimationFrame(() => {
      frame = 0;
      if (!pending) return;
      const action = resolveNavigationScroll(document, pending.hash, pending.saved);
      if (!action) return;
      const viewport = document.scrollingElement;
      if (!allowClamp && pending.saved && viewport
        && (pending.saved.y > viewport.scrollHeight - viewport.clientHeight
          || pending.saved.x > viewport.scrollWidth - viewport.clientWidth)) {
        if (!retry) retry = window.setTimeout(() => {
          cancelAnimationFrame(frame);
          frame = retry = 0;
          schedule(true);
        }, 500);
        return;
      }
      cancel();
      if ('element' in action) action.element.scrollIntoView({ block: action.block, behavior: 'instant' });
      else window.scrollTo({ left: action.x, top: action.y, behavior: 'instant' });
    });
  }

  function request(saved?: Position) {
    cancel();
    pending = { hash: location.hash, saved };
    observer.observe(document.body, {
      childList: true,
      subtree: true,
      attributes: true,
      attributeFilter: ['id', 'data-scroll-pending', 'data-scroll-landing'],
    });
    resizeObserver.observe(document.body);
    schedule();
  }

  function navigate(kind: 'push' | 'pop' | 'hash') {
    const entry = active();
    const destinationKey = kind === 'push' ? undefined : readKey();
    if (kind !== 'push' && destinationKey === activeKey && entry?.href === location.href) return;
    clearTimeout(saveTimer);
    save();
    const from = activeKey;
    const reused = destinationKey && destinationKey !== from ? destinationKey : undefined;
    let known = reused ? entries.get(reused) : undefined;
    if (reused && !known) {
      const position = readStoredPosition(reused);
      known = { href: location.href, position };
    }
    activeKey = reused ?? newKey();
    remember(activeKey, known ?? { href: location.href, previous: kind === 'push' ? from : undefined });
    if (readKey() !== activeKey) writeKey(activeKey);
    request(known?.position);
  }

  const onPush = () => navigate('push');
  const onPop = () => navigate('pop');
  const onHash = () => navigate('hash');
  const onReplace = () => {
    const entry = active();
    if (entry) entry.href = location.href;
    if (readKey() !== activeKey) writeKey(activeKey);
  };
  const onScrollKey = (event: KeyboardEvent) => {
    if (['ArrowDown', 'ArrowUp', 'PageDown', 'PageUp', 'Home', 'End', ' '].includes(event.key)) cancel();
  };
  const onScroll = () => {
    clearTimeout(saveTimer);
    saveTimer = window.setTimeout(() => save(), SAVE_DELAY_MS);
  };
  // pagehide and hidden visibility replace unload handlers, which would disable the back/forward cache.
  // Mobile browsers may discard a background tab without firing pagehide.
  const onPageHide = () => save();
  const onVisibility = () => {
    if (document.visibilityState === 'hidden') save();
  };

  const stored = readKey() ? readStoredPosition(activeKey) : undefined;
  remember(activeKey, { href: location.href, position: stored });
  if (readKey() !== activeKey) writeKey(activeKey);
  window.addEventListener('pushState', onPush, true);
  window.addEventListener('replaceState', onReplace, true);
  window.addEventListener('popstate', onPop, true);
  window.addEventListener('hashchange', onHash, true);
  window.addEventListener('wheel', cancel, { passive: true });
  window.addEventListener('touchmove', cancel, { passive: true });
  window.addEventListener('keydown', onScrollKey);
  window.addEventListener('scroll', onScroll, { passive: true });
  window.addEventListener('pagehide', onPageHide);
  document.addEventListener('visibilitychange', onVisibility);
  request(stored);

  return () => {
    cancel();
    clearTimeout(saveTimer);
    window.removeEventListener('pushState', onPush, true);
    window.removeEventListener('replaceState', onReplace, true);
    window.removeEventListener('popstate', onPop, true);
    window.removeEventListener('hashchange', onHash, true);
    window.removeEventListener('wheel', cancel);
    window.removeEventListener('touchmove', cancel);
    window.removeEventListener('keydown', onScrollKey);
    window.removeEventListener('scroll', onScroll);
    window.removeEventListener('pagehide', onPageHide);
    document.removeEventListener('visibilitychange', onVisibility);
    history.scrollRestoration = originalRestoration;
    if (previousHref === getPreviousHref) previousHref = undefined;
  };
}
