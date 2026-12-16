import { afterEach, describe, expect, it, vi } from 'vitest';
import {
  canReturnByHistory,
  installNavigationScroll,
  MAX_SCROLL_ENTRIES,
  resolveNavigationScroll,
} from '../scroll';

function destination() {
  return {
    getElementById: vi.fn<Document['getElementById']>(() => null),
    querySelector: vi.fn<Pick<Document, 'querySelector'>['querySelector']>(() => null),
  };
}

describe('navigation scroll', () => {
  it('lands at the top on a new navigation without a target', () => {
    expect(resolveNavigationScroll(destination(), '')).toEqual({ x: 0, y: 0 });
  });

  it('waits for lazy content before resolving a decoded anchor', () => {
    const root = destination();
    const element = {} as HTMLElement;
    root.querySelector.mockReturnValueOnce(element);

    expect(resolveNavigationScroll(root, '#proof%2Dboundary')).toBeUndefined();
    expect(root.getElementById).not.toHaveBeenCalled();
    root.getElementById.mockReturnValueOnce(element);
    expect(resolveNavigationScroll(root, '#proof%2Dboundary')).toEqual({ element, block: 'start' });
    expect(root.getElementById).toHaveBeenCalledWith('proof-boundary');
  });

  it('restores a saved position on pop rather than jumping to the anchor', () => {
    const root = destination();
    const position = { x: 0, y: 450 };
    expect(resolveNavigationScroll(root, '#proof-boundary', position)).toEqual(position);
    expect(root.getElementById).not.toHaveBeenCalled();
  });

  it.each(['#missing', '#%zz'])('falls back to top for %s after the route is ready', (hash) => {
    expect(resolveNavigationScroll(destination(), hash)).toEqual({ x: 0, y: 0 });
  });
});

// A minimal browser: Wouter-style push/replace events, a history stack, and
// queued animation frames so each navigation resolves only when flushed.
function memoryStorage(): Storage {
  const items = new Map<string, string>();
  return {
    get length() { return items.size; },
    clear: () => items.clear(),
    getItem: (key) => items.get(key) ?? null,
    key: (index) => [...items.keys()][index] ?? null,
    removeItem: (key) => { items.delete(key); },
    setItem: (key, value) => { items.set(key, String(value)); },
  };
}

function fakeBrowser(sessionStorage: Storage = memoryStorage()) {
  const target = new EventTarget();
  const stack: { state: unknown; url: URL }[] = [
    { state: null, url: new URL('https://tessella.test/books/periodic/chapters/clock-turns') },
  ];
  let index = 0;
  const frames = new Map<number, FrameRequestCallback>();
  let nextFrame = 0;
  const mutations: (() => void)[] = [];
  const elements = new Map<string, { scrollIntoView: ReturnType<typeof vi.fn> }>();
  let pending = false;

  const history = {
    scrollRestoration: 'auto' as ScrollRestoration,
    get state() { return stack[index].state; },
    pushState(state: unknown, _title: string, next: string) {
      stack.splice(index + 1, Infinity, { state, url: new URL(next, stack[index].url) });
      index += 1;
      target.dispatchEvent(new Event('pushState'));
    },
    replaceState(state: unknown, _title: string, next?: string) {
      stack[index] = { state, url: next ? new URL(next, stack[index].url) : stack[index].url };
      target.dispatchEvent(new Event('replaceState'));
    },
    go(delta: number) {
      index += delta;
      target.dispatchEvent(new Event('popstate'));
    },
  };
  const win = Object.assign(target, {
    history,
    location: {
      get href() { return stack[index].url.href; },
      get hash() { return stack[index].url.hash; },
    },
    sessionStorage,
    document: Object.assign(new EventTarget(), {
      visibilityState: 'visible' as DocumentVisibilityState,
      body: {},
      scrollingElement: { scrollHeight: 5000, clientHeight: 800, scrollWidth: 1000, clientWidth: 1000 },
      getElementById: (id: string) => elements.get(id) ?? null,
      querySelector: (selector: string) =>
        selector === '[data-scroll-pending]' && pending ? {} : null,
    }),
    scrollX: 0,
    scrollY: 0,
    scrollTo: vi.fn(({ top }: { top: number }) => { win.scrollY = top; }),
    setTimeout: (callback: () => void, ms: number) => setTimeout(callback, ms),
  });

  vi.stubGlobal('window', win);
  vi.stubGlobal('requestAnimationFrame', (callback: FrameRequestCallback) => {
    frames.set(++nextFrame, callback);
    return nextFrame;
  });
  vi.stubGlobal('cancelAnimationFrame', (id: number) => frames.delete(id));
  vi.stubGlobal('MutationObserver', class {
    constructor(callback: () => void) { mutations.push(callback); }
    observe() {}
    disconnect() {}
  });
  vi.stubGlobal('ResizeObserver', class { observe() {} disconnect() {} });

  return {
    win,
    history,
    stack,
    sessionStorage,
    // A reload keeps the history stack and session storage but starts a fresh manager.
    reload(uninstall: () => void) {
      uninstall();
      win.scrollY = 0;
      return installNavigationScroll();
    },
    elements,
    setPending(value: boolean) { pending = value; },
    mutate() { mutations.forEach((callback) => callback()); },
    flush() {
      const queued = [...frames.values()];
      frames.clear();
      queued.forEach((callback) => callback(0));
    },
  };
}

describe('installed navigation scroll manager', () => {
  let uninstall: (() => void) | undefined;
  afterEach(() => {
    uninstall?.();
    uninstall = undefined;
    vi.unstubAllGlobals();
  });

  it('scrolls a pushed page to the top and restores the saved position on Back', () => {
    const browser = fakeBrowser();
    uninstall = installNavigationScroll();
    browser.flush();
    expect(browser.history.scrollRestoration).toBe('manual');

    browser.win.scrollY = 1200;
    browser.history.pushState(null, '', '/source/Tessella.Proofs.Tilings.Periodic.PointGroup');
    browser.flush();
    expect(browser.win.scrollY).toBe(0);
    expect(canReturnByHistory('https://tessella.test/books/periodic/chapters/clock-turns#proof-boundary')).toBe(true);
    expect(canReturnByHistory('https://tessella.test/books/periodic/chapters/clock-turns?rotation=5')).toBe(false);

    browser.win.scrollY = 300;
    browser.history.go(-1);
    browser.flush();
    expect(browser.win.scrollY).toBe(1200);

    browser.history.go(1);
    browser.flush();
    expect(browser.win.scrollY).toBe(300);
  });

  it('keeps entry keys when pages replace state for permalinks', () => {
    const browser = fakeBrowser();
    uninstall = installNavigationScroll();
    browser.flush();
    browser.win.scrollY = 900;
    browser.history.replaceState(browser.history.state, '', '/books/periodic/chapters/clock-turns?rotation=40');
    expect(browser.win.scrollY).toBe(900);

    browser.history.pushState(null, '', '/instruments/tiling-workbench?book=periodic');
    browser.flush();
    browser.history.go(-1);
    browser.flush();
    expect(browser.win.scrollY).toBe(900);
  });

  it('waits for pending content, then lands at the pushed anchor', () => {
    const browser = fakeBrowser();
    uninstall = installNavigationScroll();
    browser.flush();

    browser.setPending(true);
    browser.history.pushState(null, '', '/books/periodic/chapters/symmetry-in-colour#proof-boundary');
    browser.flush();
    const heading = { scrollIntoView: vi.fn() };
    browser.elements.set('proof-boundary', heading);
    browser.setPending(false);
    browser.mutate();
    browser.flush();
    expect(heading.scrollIntoView).toHaveBeenCalledWith({ block: 'start', behavior: 'instant' });
  });

  it.each(['pagehide', 'visibilitychange'])('restores a position saved on %s after a reload', (event) => {
    const browser = fakeBrowser();
    uninstall = installNavigationScroll();
    browser.flush();
    const key = (browser.history.state as Record<string, string>).tessellaScrollKey;

    browser.win.scrollY = 1400;
    if (event === 'pagehide') browser.win.dispatchEvent(new Event('pagehide'));
    else {
      browser.win.document.visibilityState = 'hidden';
      browser.win.document.dispatchEvent(new Event('visibilitychange'));
    }
    uninstall = browser.reload(uninstall);
    browser.flush();

    expect(browser.win.scrollY).toBe(1400);
    expect((browser.history.state as Record<string, string>).tessellaScrollKey).toBe(key);
  });

  it('saves the debounced scroll position but not while a restoration is pending', () => {
    vi.useFakeTimers();
    try {
      const browser = fakeBrowser();
      uninstall = installNavigationScroll();
      browser.flush();
      browser.win.scrollY = 700;
      browser.win.dispatchEvent(new Event('scroll'));
      vi.advanceTimersByTime(250);

      browser.setPending(true);
      uninstall = browser.reload(uninstall);
      browser.win.dispatchEvent(new Event('scroll'));
      vi.advanceTimersByTime(250);
      browser.win.dispatchEvent(new Event('pagehide'));
      browser.setPending(false);
      browser.flush();
      expect(browser.win.scrollY).toBe(700);

      uninstall = browser.reload(uninstall);
      browser.flush();
      expect(browser.win.scrollY).toBe(700);
    } finally {
      vi.useRealTimers();
    }
  });

  it('restores a stored position on pop to an entry that is no longer in memory', () => {
    const browser = fakeBrowser();
    uninstall = installNavigationScroll();
    browser.flush();
    const firstKey = (browser.history.state as Record<string, string>).tessellaScrollKey;
    browser.win.scrollY = 1100;
    browser.history.pushState(null, '', '/source/Tessella.Proofs.Tilings.Periodic.PointGroup');
    browser.flush();
    uninstall = browser.reload(uninstall);
    browser.flush();

    browser.history.go(-1);
    browser.flush();
    expect(browser.win.scrollY).toBe(1100);
    expect((browser.history.state as Record<string, string>).tessellaScrollKey).toBe(firstKey);
    expect(canReturnByHistory('https://tessella.test/source/Tessella.Proofs.Tilings.Periodic.PointGroup')).toBe(false);
  });

  it('prefers a saved position over the hash on reload and pop, but follows the hash on push', () => {
    const browser = fakeBrowser();
    uninstall = installNavigationScroll();
    browser.flush();
    const heading = { scrollIntoView: vi.fn() };
    browser.elements.set('theorem-4', heading);

    browser.history.pushState(null, '', '/source/Tessella.Proofs.Tilings.Periodic.PointGroup#theorem-4');
    browser.flush();
    expect(heading.scrollIntoView).toHaveBeenCalledTimes(1);

    browser.win.scrollY = 2100;
    browser.win.dispatchEvent(new Event('pagehide'));
    uninstall = browser.reload(uninstall);
    browser.flush();
    expect(browser.win.scrollY).toBe(2100);

    browser.history.go(-1);
    browser.flush();
    browser.history.go(1);
    browser.flush();
    expect(browser.win.scrollY).toBe(2100);
    expect(heading.scrollIntoView).toHaveBeenCalledTimes(1);
  });

  it('keeps at most the configured number of stored positions', () => {
    const browser = fakeBrowser();
    uninstall = installNavigationScroll();
    browser.flush();
    for (let page = 0; page < MAX_SCROLL_ENTRIES + 20; page += 1) {
      browser.win.scrollY = page + 1;
      browser.history.pushState(null, '', `/books/periodic/chapters/chapter-${page}`);
      browser.flush();
    }
    browser.win.dispatchEvent(new Event('pagehide'));

    const positions = Array.from({ length: browser.sessionStorage.length }, (_, index) =>
      browser.sessionStorage.key(index)).filter((key) => key !== 'tessella-scroll:index');
    expect(positions).toHaveLength(MAX_SCROLL_ENTRIES);
    expect(JSON.parse(browser.sessionStorage.getItem('tessella-scroll:index') ?? '[]')).toHaveLength(MAX_SCROLL_ENTRIES);
  });

  it('falls back to in-memory positions when sessionStorage throws', () => {
    const failing = memoryStorage();
    for (const method of ['getItem', 'setItem', 'removeItem'] as const) {
      failing[method] = () => { throw new DOMException('denied', 'SecurityError'); };
    }
    const browser = fakeBrowser(failing);
    uninstall = installNavigationScroll();
    browser.flush();
    browser.win.scrollY = 800;
    browser.win.dispatchEvent(new Event('pagehide'));
    browser.history.pushState(null, '', '/instruments/tiling-workbench?book=periodic');
    browser.flush();
    browser.history.go(-1);
    browser.flush();
    expect(browser.win.scrollY).toBe(800);
  });
});
