import { Monitor, Moon, Sun } from 'lucide-react';
import { Link } from 'wouter';
import { useTheme } from './use-theme';
import { BookSwitcher } from './book-switcher';

const themeIcons = { system: Monitor, light: Sun, dark: Moon } as const;
const themeNames = { system: 'System', light: 'Light', dark: 'Dark' } as const;

const pickerTrigger = 'h-9 cursor-pointer rounded-md border border-border bg-background text-sm font-medium text-foreground hover:bg-accent focus-visible:outline focus-visible:outline-2 focus-visible:outline-ring';

export function PublicationHeader({
  book,
  children,
}: {
  book?: string;
  children?: React.ReactNode;
}) {
  const { preference, changePreference } = useTheme();
  const ThemeIcon = themeIcons[preference];

  return (
    <header className="sticky top-0 z-30 shrink-0 border-b border-border bg-card/95 backdrop-blur">
      <div className="mx-auto flex max-w-6xl items-center gap-x-3 px-5 py-1.5 sm:px-8">
        <Link href="/" aria-label="Tessella" className="flex shrink-0 items-center gap-2 text-foreground">
          <img
            src={`${import.meta.env.BASE_URL}tessella-mark.svg`}
            alt=""
            className="h-6 w-6 object-contain dark:hidden"
          />
          <img
            src={`${import.meta.env.BASE_URL}tessella-mark-dark.svg`}
            alt=""
            className="hidden h-6 w-6 object-contain dark:block"
          />
          <span className="hidden font-display text-lg leading-tight sm:inline sm:translate-y-0.5">Tessella</span>
        </Link>
        <BookSwitcher book={book} />
        <div className="ml-auto flex items-center gap-2">
          {children}
          <div className="relative">
            <select
              aria-label="Theme"
              title={`Theme: ${themeNames[preference]}`}
              value={preference}
              onChange={(event) => {
                const value = event.target.value;
                if (value === 'system' || value === 'light' || value === 'dark') changePreference(value);
              }}
              className="peer absolute inset-0 z-10 h-full w-full cursor-pointer opacity-0"
            >
              <option value="system">System</option>
              <option value="light">Light</option>
              <option value="dark">Dark</option>
            </select>
            <span
              aria-hidden="true"
              className={`${pickerTrigger} flex w-9 items-center justify-center peer-hover:bg-accent peer-focus-visible:outline peer-focus-visible:outline-2 peer-focus-visible:outline-ring`}
            >
              <ThemeIcon className="h-4 w-4" />
            </span>
          </div>
        </div>
      </div>
    </header>
  );
}

export const titleBarClass = 'shrink-0 border-b border-border bg-card';
export const titleBarInnerClass = 'mx-auto flex min-h-16 max-w-6xl items-center gap-3 px-5 py-2 sm:px-8';
export const titleClass = 'font-display text-xl leading-tight text-foreground sm:text-2xl';
export const subtitleClass = 'text-xs text-muted-foreground sm:text-sm';

export function PageTitleBar({ title, subtitle, mark }: { title: string; subtitle?: string; mark?: React.ReactNode }) {
  return (
    <div className={titleBarClass}>
      <div className={titleBarInnerClass}>
        {mark}
        <div className="min-w-0 flex-1">
          <h1 className={titleClass}>{title}</h1>
          {subtitle && <p className={`max-w-prose ${subtitleClass}`}>{subtitle}</p>}
        </div>
      </div>
    </div>
  );
}
