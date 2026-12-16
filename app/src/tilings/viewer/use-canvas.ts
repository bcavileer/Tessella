import { useEffect, useRef, useState } from 'react';

export function useCanvas() {
  const canvasRef = useRef<HTMLCanvasElement>(null);
  const containerRef = useRef<HTMLDivElement>(null);
  const [size, setSize] = useState({ width: 0, height: 0, ratio: 1 });

  useEffect(() => {
    const canvas = canvasRef.current;
    const container = containerRef.current;
    if (!canvas || !container) return;

    const resizeCanvas = () => {
      const rect = container.getBoundingClientRect();
      const ratio = window.devicePixelRatio || 1;
      const width = Math.round(rect.width * ratio);
      const height = Math.round(rect.height * ratio);
      if (canvas.width !== width || canvas.height !== height) {
        const previous = canvas.dataset.compositeRenderer ? document.createElement('canvas') : null;
        if (previous) {
          previous.width = canvas.width;
          previous.height = canvas.height;
          if (previous.width && previous.height) previous.getContext('2d')?.drawImage(canvas, 0, 0);
        }
        canvas.width = width;
        canvas.height = height;
        if (previous?.width && previous.height) {
          canvas.getContext('2d')?.drawImage(previous, 0, 0, width, height);
        }
      }
      setSize((prev) =>
        prev.width === rect.width && prev.height === rect.height && prev.ratio === ratio
          ? prev
          : { width: rect.width, height: rect.height, ratio }
      );
    };
    const observer = new ResizeObserver(resizeCanvas);
    observer.observe(container);
    resizeCanvas();
    window.addEventListener('resize', resizeCanvas);
    return () => {
      observer.disconnect();
      window.removeEventListener('resize', resizeCanvas);
    };
  }, []);

  return { canvasRef, containerRef, size };
}
