import type { Locator, Page } from '@playwright/test';

export class ChapterPage {
  readonly page: Page;

  constructor(page: Page) {
    this.page = page;
  }

  get figure(): Locator {
    return this.page.locator('article > figure');
  }

  get proofBoundary(): Locator {
    return this.page.getByRole('region', { name: 'Proof boundary' });
  }

  get leanSources(): Locator {
    return this.page.getByRole('list', { name: 'Lean sources' });
  }

  get resetButton(): Locator {
    return this.page.getByRole('button', { name: 'Reset to figure' });
  }

  get openInWorkbenchLink(): Locator {
    return this.page.getByRole('link', { name: 'Open in Workbench' });
  }

  async goto(book: string, chapter: string, search = ''): Promise<void> {
    await this.page.goto(`/books/${book}/chapters/${chapter}${search}`);
  }

  async openFirstLeanSource(): Promise<void> {
    await this.leanSources.getByRole('link').first().click();
  }

  async scrollY(): Promise<number> {
    return this.page.evaluate(() => window.scrollY);
  }
}
