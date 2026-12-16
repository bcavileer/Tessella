import type { Locator, Page } from '@playwright/test';

export class PublicationPage {
  readonly page: Page;

  constructor(page: Page) {
    this.page = page;
  }

  get themeSelect(): Locator {
    return this.page.getByRole('combobox', { name: 'Theme', exact: true });
  }

  async gotoIndex(): Promise<void> {
    await this.page.goto('/');
  }

  async gotoBook(book: string): Promise<void> {
    await this.page.goto(`/books/${book}`);
  }

  async gotoPart(book: string, part: string): Promise<void> {
    await this.page.goto(`/books/${book}/parts/${part}`);
  }

  async openBookFromIndex(name: RegExp): Promise<void> {
    await this.page.getByRole('link', { name }).click();
  }

  async openBookFromPicker(name: RegExp): Promise<void> {
    const picker = this.page.getByRole('navigation', { name: 'Books' });
    await picker.locator('summary').click();
    await picker.getByRole('link', { name }).click();
  }
}
