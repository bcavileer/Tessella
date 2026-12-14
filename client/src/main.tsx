import { createRoot } from "react-dom/client";
import App from "./App";
import "./index.css";
import { startStartupCapture } from "./lib/performance-capture";
import "./lib/native/lean-native-browser";
import { initializeTheme } from "./hooks/use-theme";
import "@fontsource-variable/instrument-sans";
import "@fontsource-variable/newsreader";
import "@fontsource/ibm-plex-mono/400.css";
import "@fontsource/ibm-plex-mono/500.css";

initializeTheme();
startStartupCapture();

createRoot(document.getElementById("root")!).render(<App />);
