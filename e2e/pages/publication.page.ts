import type { Locator, Page } from '@playwright/test';

export class PublicationPage {
  readonly page: Page;

  constructor(page: Page) {
    this.page = page;
  }

  get lenses(): Locator {
    return this.page.getByRole('navigation', { name: 'Lenses' });
  }

  get themeSelect(): Locator {
    return this.page.getByRole('combobox', { name: 'Theme', exact: true });
  }

  async gotoIndex(): Promise<void> {
    await this.page.goto('/');
  }

  async gotoBook1(): Promise<void> {
    await this.page.goto('/book-1');
  }

  async gotoPart(partNumber: number): Promise<void> {
    await this.page.goto(`/book-1/part/${partNumber}`);
  }

  async openBookFromIndex(name: RegExp): Promise<void> {
    await this.page.getByRole('link', { name }).click();
  }

  async openBookFromPicker(name: RegExp): Promise<void> {
    const picker = this.page.getByRole('navigation', { name: 'Books' });
    await picker.locator('summary').click();
    await picker.getByRole('link', { name }).click();
  }

  async selectLens(name: 'Chapters' | 'Explore' | 'Proof Scope'): Promise<void> {
    await this.lenses.getByRole('link', { name, exact: true }).click();
  }
}
