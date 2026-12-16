import { expect, test as base } from '@playwright/test';
import { ChapterPage } from '../pages/chapter.page';
import { WorkbenchPage } from '../pages/workbench.page';
import { PublicationPage } from '../pages/publication.page';

type RendererPreference = 'canvas' | 'webgl2' | 'auto' | null;

type TestOptions = {
  rendererPreference: RendererPreference;
  failOnConsoleError: boolean;
};

type AppFixtures = {
  publication: PublicationPage;
  chapter: ChapterPage;
  workbench: WorkbenchPage;
  rendererSetup: void;
  errorGuard: void;
};

export const test = base.extend<AppFixtures & TestOptions>({
  rendererPreference: ['canvas', { option: true }],
  failOnConsoleError: [true, { option: true }],

  rendererSetup: [
    async ({ context, rendererPreference }, use) => {
      if (rendererPreference !== null) {
        await context.addInitScript((selection) => {
          localStorage.setItem('tessella.renderer.v1', selection);
        }, rendererPreference);
      }
      await use();
    },
    { auto: true },
  ],

  errorGuard: [
    async ({ page, failOnConsoleError }, use) => {
      const errors: string[] = [];
      const onPageError = (error: Error) => errors.push(`pageerror: ${error.message}`);
      const onConsole = (message: { type: () => string; text: () => string }) => {
        if (message.type() === 'error') errors.push(`console.error: ${message.text()}`);
      };
      page.on('pageerror', onPageError);
      page.on('console', onConsole);
      await use();
      page.off('pageerror', onPageError);
      page.off('console', onConsole);
      if (failOnConsoleError) {
        expect(errors, 'Unexpected browser runtime errors').toEqual([]);
      }
    },
    { auto: true },
  ],

  publication: async ({ page }, use) => {
    await use(new PublicationPage(page));
  },
  chapter: async ({ page }, use) => {
    await use(new ChapterPage(page));
  },
  workbench: async ({ page }, use) => {
    await use(new WorkbenchPage(page));
  },
});

export { expect };
