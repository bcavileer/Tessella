import { createRoot } from "react-dom/client";
import App from "./App";
import "./index.css";
import { startStartupCapture } from "./lib/performance-capture";
import "./lib/lean-native-browser";

startStartupCapture();

createRoot(document.getElementById("root")!).render(<App />);
