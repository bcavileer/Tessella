import { createRoot } from "react-dom/client";
import App from "@/App";
import "./index.css";
import { startStartupCapture } from "@/tilings/draw/performance-capture";
import "@/lean/browser";
import { initializeTheme } from "@/site/use-theme";
import "@fontsource-variable/instrument-sans";
import "@fontsource-variable/newsreader";
import "@fontsource/ibm-plex-mono/400.css";
import "@fontsource/ibm-plex-mono/500.css";
import "katex/dist/katex.min.css";

initializeTheme();
startStartupCapture();

createRoot(document.getElementById("root")!).render(<App />);
