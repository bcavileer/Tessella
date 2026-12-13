import { Switch, Route, Router } from "wouter";
import { Toaster } from "@/components/ui/toaster";
import { TooltipProvider } from "@/components/ui/tooltip";
import Home from "@/pages/home";
import NotFound from "@/pages/not-found";
import { PwaUpdate } from "@/components/pwa-update";
import { lazy, Suspense } from "react";

const E8Explorer = lazy(() => import("@/pages/e8"));

// Support sub-path deploys (e.g. GitHub Pages at /Tessella/).
const routerBase = import.meta.env.BASE_URL.replace(/\/$/, "");

function AppRouter() {
  return (
    <Router base={routerBase}>
      <Switch>
        <Route path="/" component={Home} />
        <Route path="/e8">
          <Suspense fallback={<p role="status">Loading E8 explorer...</p>}>
            <E8Explorer />
          </Suspense>
        </Route>
        <Route component={NotFound} />
      </Switch>
    </Router>
  );
}

function App() {
  return (
    <TooltipProvider>
      <Toaster />
      <PwaUpdate />
      <AppRouter />
    </TooltipProvider>
  );
}

export default App;
