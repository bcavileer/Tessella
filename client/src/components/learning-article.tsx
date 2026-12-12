import ReactMarkdown from 'react-markdown';
import remarkGfm from 'remark-gfm';
import learningGuide from '../../../docs/LEARNING.md?raw';

export default function LearningArticle() {
  return (
    <article className="learning-article">
      <ReactMarkdown
        remarkPlugins={[remarkGfm]}
        components={{
          a: ({ href, children }) => {
            const url = href?.startsWith('../')
              ? new URL(href, 'https://github.com/bcavileer/Tessella/blob/main/docs/').href
              : href;
            return <a href={url} target="_blank" rel="noopener noreferrer">{children}<span className="sr-only"> (opens in a new tab)</span></a>;
          },
        }}
      >
        {learningGuide}
      </ReactMarkdown>
    </article>
  );
}
