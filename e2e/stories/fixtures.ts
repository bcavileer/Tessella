import { test as base } from '@playwright/test';
import { ExplorerPage } from './pages/explorer-page';
import { PublicationPage } from './pages/publication-page';

type StoryFixtures = {
  explorer: ExplorerPage;
  publication: PublicationPage;
  rendererPreference: void;
};

export const test = base.extend<StoryFixtures>({
  rendererPreference: [async ({ context }, use) => {
    await context.addInitScript(() => {
      localStorage.setItem('tessella.renderer.v1', 'canvas');
    });
    await use();
  }, { auto: true }],
  explorer: async ({ page }, use) => {
    await use(new ExplorerPage(page));
  },
  publication: async ({ page }, use) => {
    await use(new PublicationPage(page));
  },
});

export { expect } from '@playwright/test';
