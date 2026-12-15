import { getChapter } from './book-1';

const STORAGE_KEY = 'tessella-book-1-last-chapter';

export function readLastChapter(): string | null {
  let id: string | null;
  try {
    id = localStorage.getItem(STORAGE_KEY);
  } catch (error) {
    console.warn('Could not read Book 1 reading progress:', error);
    return null;
  }
  return id !== null && getChapter(id) ? id : null;
}

export function saveLastChapter(chapterId: string): void {
  try {
    localStorage.setItem(STORAGE_KEY, chapterId);
  } catch (error) {
    console.warn('Could not save Book 1 reading progress:', error);
  }
}
