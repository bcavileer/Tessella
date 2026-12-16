import { render, screen } from '@testing-library/react';
import { describe, expect, it } from 'vitest';
import { BEENKER_1982 } from '@/content/references';
import { COMPILED_MATH } from 'virtual:tessella-katex';
import { parseProse } from '@/content/prose-syntax';
import { ChapterProse } from '../chapter-prose';

describe('ChapterProse', () => {
  it('renders precompiled accessible math and a link to its cited source', () => {
    expect(COMPILED_MATH).toHaveProperty('\\sqrt{2}');
    const math = parseProse('The length is $\\sqrt{2}$ [@BEENKER_1982].').find((token) => token.kind === 'math');
    expect(math && COMPILED_MATH[math.tex]).toBeTruthy();
    const { container } = render(
      <p><ChapterProse text={'The length is $\\sqrt{2}$ [@BEENKER_1982].'} sources={[BEENKER_1982]} /></p>,
    );

    expect(container.querySelector('.katex math')).not.toBeNull();
    expect(screen.getByRole('link', { name: 'Source 1' })).toHaveAttribute('href', '#source-BEENKER_1982');
  });
});
