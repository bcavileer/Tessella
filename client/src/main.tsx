import { createRoot } from "react-dom/client";
import App from "./App";
import "./index.css";
import { startStartupCapture } from "./lib/performance-capture";

startStartupCapture();

// Register Service Worker for PWA functionality
if ('serviceWorker' in navigator) {
  window.addEventListener('load', async () => {
    try {
      // BASE_URL makes this work at the root and under a sub-path deploy.
      const registration = await navigator.serviceWorker.register(
        `${import.meta.env.BASE_URL}sw.js`
      );
      console.log('Tessella: Service Worker registered successfully');
      await registration.update();
    } catch (error) {
      console.log('Tessella: Service Worker registration failed:', error);
    }
  });
}

createRoot(document.getElementById("root")!).render(<App />);
