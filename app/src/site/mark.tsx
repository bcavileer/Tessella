/** Lean-generated figure for a series or book; see `npm run build:marks`. */
export function markPath(kind: 'series' | 'book', slug: string, theme: 'light' | 'dark'): string {
  return `marks/${kind}-${slug}${theme === 'dark' ? '-dark' : ''}.svg`;
}

/** Decorative: the series or book title always sits beside it. */
export function Mark({ kind, slug, className }: { kind: 'series' | 'book'; slug: string; className: string }) {
  const base = import.meta.env.BASE_URL;
  return (
    <>
      <img src={base + markPath(kind, slug, 'light')} alt="" className={`${className} shrink-0 object-contain dark:hidden`} />
      <img src={base + markPath(kind, slug, 'dark')} alt="" className={`${className} hidden shrink-0 object-contain dark:block`} />
    </>
  );
}
